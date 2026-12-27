import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s24326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981879282807144492) (lf 57349) (lf 57349)) (node (lf 3288703013) (lf 8855419045659984740416) (lf 3288703013) (lf 3288703013)) (node (lf 15101272225) (lf 2007114) (lf 15101272225) (lf 15101272225)) (lf 3490125)) (node (node (lf 9961448981879765155846) (lf 1026919677798449204) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 135802505322647) (lf 8486529206778466173004) (lf 135802505322647) (lf 135802505322647)) (node (lf 16175145189) (lf 7231889365801174908940) (lf 16175145189) (lf 16175145189)) (lf 1026904284635267079)) (node (node (lf 119307817394327) (lf 8043645207327418089526) (lf 119307817394327) (lf 119307817394327)) (node (lf 1026932878448541828) (lf 16845438984) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114800375) (lf 13153910852) (lf 17114800375) (lf 17114800375)) (lf 1035953265466703883)) (node (node (lf 8338730055520019054755) (lf 1035940071326974010) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510330671253) (lf 1103472079396962336) (lf 121510330671253) (lf 121510330671253)) (lf 3244303) (lf 1026904284635660312))) (node (node (node (lf 872488965) (lf 1026915280154820652) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 1080969471202246720) (lf 3288719399) (lf 3288719399)) (node (lf 1603338648727339076) (lf 134703328313412) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3440993)) (node (node (lf 14161191059) (lf 8412670159695316156468) (lf 14161191059) (lf 14161191059)) (node (lf 434221) (lf 1035944469642133588) (lf 434221) (lf 434221)) (node (lf 1080994217999302828) (lf 87970996813846) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 98959939239947)) (node (node (lf 10805797013) (lf 1144014369366540342) (lf 10805797013) (lf 10805797013)) (node (lf 57730333745161) (lf 1103472078054785036) (lf 57730333745161) (lf 57730333745161)) (node (lf 1121531563521933528) (lf 901214) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 8043555118842196099096)) (node (node (lf 15369281669) (lf 1026943867054456890) (lf 15369281669) (lf 15369281669)) (node (lf 66526963769429) (lf 1130496975964553252) (lf 66526963769429) (lf 66526963769429)) (lf 3244315) (lf 9371954879332323426328))) (node (node (node (lf 13221601413) (lf 8486322028001467220020) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 1144030862041055304) (lf 16174686381) (lf 16174686381)) (node (lf 57731273252903) (lf 138004279443560) (lf 57731273252903) (lf 57731273252903)) (lf 3391851)) (node (node (lf 99516071190661) (lf 9150593965840568942644) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362477601) (lf 9371981940512506298464) (lf 4362477601) (lf 4362477601)) (node (lf 132506990739632) (lf 91270471270436) (lf 132506990739632) (lf 132506990739632)) (lf 105557411708939)) (node (node (lf 4228128799) (lf 1026920777712959542) (lf 4228128799) (lf 4228128799)) (node (lf 14832738501) (lf 1130500273425743892) (lf 14832738501) (lf 14832738501)) (lf 1720444884563640382) (lf 9150395792063801491480)) (node (node (lf 15637733541) (lf 136347495776314) (lf 15637733541) (lf 15637733541)) (node (lf 136904298930389) (lf 16845684774) (lf 136904298930389) (lf 136904298930389)) (lf 3244331) (lf 8855247897879028072492))) (node (node (node (lf 352267) (lf 1144013269854797876) (lf 352267) (lf 352267)) (node (lf 1387137825643986964) (lf 1144039658134208584) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 57731273498697) (lf 9127575560) (lf 57731273498697) (lf 57731273498697)) (lf 3408249)) (node (node (lf 100065759912082) (lf 9372062981116543303732) (lf 100065759912082) (lf 100065759912082)) (node (lf 55531042021443) (lf 9372063008604333998182) (lf 55531042021443) (lf 55531042021443)) (node (lf 2056403) (lf 96768432144426) (lf 2056403) (lf 2056403)) (lf 105560230330375)) (node (node (lf 15101075617) (lf 1080969471201902650) (lf 15101075617) (lf 15101075617)) (node (lf 14698586323) (lf 137998776188950) (lf 14698586323) (lf 14698586323)) (lf 3514795) (lf 1080947480969297944)) (node (node (lf 58827831877675) (lf 8412634137495366893632) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101305045) (lf 138000118693930) (lf 15101305045) (lf 15101305045)) (lf 3195205) (lf 94565114003500)))) (node (node (node (node (lf 548871) (lf 94565114118188) (lf 548871) (lf 548871)) (node (lf 97318390292621) (lf 1008911876761583680) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181475939) (lf 2056286) (lf 7181475939) (lf 7181475939)) (lf 3473749)) (node (node (lf 2214731785) (lf 1116991671688036404) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 1035940071595622476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61030076604459) (lf 127552744914956) (lf 61030076604459) (lf 61030076604459)) (lf 864785690750451723)) (node (node (lf 119307280490633) (lf 864791191127326774) (lf 119307280490633) (lf 119307280490633)) (node (lf 1468213065706651654) (lf 1130511267736879112) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 17114783975) (lf 127556503011396) (lf 17114783975) (lf 17114783975)) (lf 1144039658134208523)) (node (node (lf 10773348923200854310916) (lf 1008922871206674490) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9003002017000365523092) (lf 1130500274231050272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773) (lf 1143997876692123672))) (node (node (node (lf 1409392645) (lf 8855473077860397006892) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 981896874993221704) (lf 4228243499) (lf 4228243499)) (node (lf 128108474425541) (lf 16845094982) (lf 128108474425541) (lf 128108474425541)) (lf 3375461)) (node (node (lf 7748434236364146507923) (lf 9150539922645040398388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 1144030862041235540) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826572574823) (lf 882787995303313430) (lf 69826572574823) (lf 69826572574823)) (lf 954862082686615563)) (node (node (lf 14832328845) (lf 8486457137089800208438) (lf 14832328845) (lf 14832328845)) (node (lf 58829979623499) (lf 16845471756) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905574121688) (lf 1044939574134521918) (lf 136905574121688) (lf 136905574121688)) (lf 6715425574329711493144)) (node (node (lf 125906229436549) (lf 1117015860944044090) (lf 125906229436549) (lf 125906229436549)) (node (lf 66526426865689) (lf 16845668388) (lf 66526426865689) (lf 66526426865689)) (lf 3244321) (lf 9371981900930087698456))) (node (node (node (lf 73735) (lf 9371765743541136310324) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 119853881704520) (lf 3691421747) (lf 3691421747)) (node (lf 108203214782563847118798918) (lf 82472499068936) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3285391)) (node (node (lf 14295670933) (lf 8855464075059188760628) (lf 14295670933) (lf 14295670933)) (node (lf 12953567392) (lf 1035953265735155812) (lf 12953567392) (lf 12953567392)) (node (lf 811059) (lf 127554355527716) (lf 811059) (lf 811059)) (lf 125351036928007)) (node (node (lf 6375596059) (lf 9371981917422762115126) (lf 6375596059) (lf 6375596059)) (node (lf 1062970472097415308) (lf 1103509461987557396) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17114808510) (lf 7822239225953552613400)) (node (node (lf 11879620745) (lf 918839882200711232) (lf 11879620745) (lf 11879620745)) (node (lf 1117015867454554264) (lf 137999849930790) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3211569) (lf 7084369473998944649260))) (node (node (node (lf 9887797105876965343236) (lf 8043645206227906461748) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098977826827436180) (lf 1144040757645852744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66528037642341) (lf 882780298453483528) (lf 66528037642341) (lf 66528037642341)) (lf 3506553)) (node (node (lf 48929945346069) (lf 954863182198292534) (lf 48929945346069) (lf 48929945346069)) (node (lf 55531042086981) (lf 9372063014101892137072) (lf 55531042086981) (lf 55531042086981)) (node (lf 1728691) (lf 11409276970) (lf 1728691) (lf 1728691)) (lf 126450682888203)) (node (node (lf 2617548835) (lf 116553870278714) (lf 2617548835) (lf 2617548835)) (node (lf 1728707) (lf 137998776516630) (lf 1728707) (lf 1728707)) (lf 3211529) (lf 7527136356769936703512)) (node (node (lf 90068884532267569981440010) (lf 9371864829330008408128) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1810645) (lf 1103489672657010736) (lf 1810645) (lf 1810645)) (lf 3227975) (lf 864785691287486508)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371864818334892130348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 8486529200181396406336) (lf 130304007577741) (lf 130304007577741)) (node (lf 15504023779) (lf 1103489673596534846) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 1543675923) (lf 8265060178308352278580) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1008922871877861460) (lf 34638576050203) (lf 34638576050203)) (node (lf 1630361895557480490) (lf 882782500161093644) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981879282806915083)) (node (node (lf 972865490711134344) (lf 918834384642572342) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 57729259987013) (lf 1103500665089097736) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781943) (lf 770118) (lf 16577781943) (lf 16577781943)) (lf 1144040757645852683)) (node (node (lf 99517413499043) (lf 1117009263874179130) (lf 99517413499043) (lf 99517413499043)) (node (lf 16510550226) (lf 134700912394272) (lf 16510550226) (lf 16510550226)) (lf 3211543) (lf 8265096191712208519192))) (node (node (node (lf 4630683653) (lf 9372062976718496792620) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 1144026463994478664) (lf 7449600047) (lf 7449600047)) (node (lf 9003074085041039229124) (lf 16845094986) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506533)) (node (node (lf 10182981044251920580612) (lf 981883681927544884) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12886466742) (lf 8855473103149164445786) (lf 12886466742) (lf 12886466742)) (node (lf 1974385) (lf 10335338522) (lf 1974385) (lf 1974385)) (lf 98963160465419)) (node (node (lf 14832279693) (lf 9371900852629469298742) (lf 14832279693) (lf 14832279693)) (node (lf 12175328519691862294538) (lf 137998105133068) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056413) (lf 8560262135479863541828) (lf 2056413) (lf 2056413)) (lf 7527082313574408159256)) (node (node (lf 10847144907794593103878) (lf 1080989262411497530) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 66526426767385) (lf 134701180829732) (lf 66526426767385) (lf 66526426767385)) (lf 3227941) (lf 810742495758942252))) (node (node (node (lf 1122313) (lf 954862082686664756) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 123152416637000) (lf 12148170899) (lf 12148170899)) (node (lf 1108013067185963174) (lf 720650712136286216) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3457393)) (node (node (lf 30238650343447) (lf 8855473082258443518004) (lf 30238650343447) (lf 30238650343447)) (node (lf 4765294659) (lf 1080989262411546724) (lf 4765294659) (lf 4765294659)) (node (lf 2056437) (lf 96768163708966) (lf 2056437) (lf 2056437)) (lf 131948912001035)) (node (node (lf 1318945) (lf 105557948629050) (lf 1318945) (lf 1318945)) (node (lf 16175079629) (lf 1130491477466808342) (lf 16175079629) (lf 16175079629)) (lf 3219847) (lf 83567716024344)) (node (node (lf 96768164659336) (lf 1026926274868215872) (lf 96768164659336) (lf 96768164659336)) (node (lf 1558297154224275530) (lf 137999850258470) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359031) (lf 864785690750566444))) (node (node (node (lf 13758472325) (lf 864790091615698996) (lf 13758472325) (lf 13758472325)) (node (lf 34638307581975) (lf 1117024657037197384) (lf 34638307581975) (lf 34638307581975)) (node (lf 13282196222757368004680) (lf 1044909887320539144) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3416479)) (node (node (lf 18143619751945) (lf 1035927976698921014) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840311491) (lf 1130485978969063432) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007253) (lf 11811733552) (lf 2007253) (lf 2007253)) (lf 1035944469373550603)) (node (node (lf 11476967587) (lf 126450682888250) (lf 11476967587) (lf 11476967587)) (node (lf 1744981) (lf 1130500273828397082) (lf 1744981) (lf 1744981)) (lf 3178765) (lf 8486367048604578218008)) (node (node (lf 1400994) (lf 954868681233039424) (lf 1400994) (lf 1400994)) (node (lf 1576329145188302878) (lf 1130522265537675312) (lf 1576329145188302878) (lf 1576329145188302878)) (lf 3408201) (lf 8265006130714777223212)))) (node (node (node (node (lf 1335443) (lf 8486484153190006341676) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907596) (lf 9371972915721065496640) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15504007331) (lf 138001460740158) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 5570224147) (lf 8855355988668131672116) (lf 5570224147) (lf 5570224147)) (node (lf 483381) (lf 1026937270387376212) (lf 483381) (lf 483381)) (node (lf 16175177901) (lf 87970862596116) (lf 16175177901) (lf 16175177901)) (lf 94565113888779)) (node (node (lf 10404224882845061103626) (lf 1026920777310076982) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 57729259986953) (lf 1103509461182251016) (lf 57729259986953) (lf 57729259986953)) (node (lf 206716307161192) (lf 770122) (lf 206716307161192) (lf 206716307161192)) (lf 774702702684110872)) (node (node (lf 11611185285) (lf 119853881704506) (lf 11611185285) (lf 11611185285)) (node (lf 16510550166) (lf 137999447474208) (lf 16510550166) (lf 16510550166)) (lf 3326231) (lf 9150539907251877609496))) (node (node (node (lf 11074084997) (lf 7527091336166825705524) (lf 11074084997) (lf 11074084997)) (node (lf 11216124826914795126800) (lf 1035944469373550664) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003074085041038983332) (lf 1130531064315183192) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457383)) (node (node (lf 14295408787) (lf 8412724202890844700724) (lf 14295408787) (lf 14295408787)) (node (lf 17047216310) (lf 9372026973210245202010) (lf 17047216310) (lf 17047216310)) (node (lf 202317723664432) (lf 118757993938976) (lf 202317723664432) (lf 202317723664432)) (lf 1144013269854748683)) (node (node (lf 120956615032972) (lf 8855446061760190873654) (lf 120956615032972) (lf 120956615032972)) (node (lf 1495237412451287052) (lf 1103472078591655956) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 137455329968348) (lf 8412526029114077249560)) (node (node (lf 15503646887) (lf 1080990361923141690) (lf 15503646887) (lf 15503646887)) (node (lf 14564368537) (lf 137999716040740) (lf 14564368537) (lf 14564368537)) (lf 3260711) (lf 8264952087519248678956))) (node (node (node (lf 9740205143286557491204) (lf 1035926877187293236) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482805) (lf 1035953265466703944) (lf 1482805) (lf 1482805)) (node (lf 135255434215590) (lf 107761266884616) (lf 135255434215590) (lf 135255434215590)) (lf 3391859)) (node (node (lf 10256632915856606773254) (lf 1116991671688314932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 9372026978707803340900) (lf 15235326147) (lf 15235326147)) (node (lf 2023651) (lf 118758396592166) (lf 2023651) (lf 2023651)) (lf 105557948628999)) (node (node (lf 10625612834976808763408) (lf 1008911876090232890) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5704933443) (lf 1130496975025029142) (lf 5704933443) (lf 5704933443)) (lf 3293443) (lf 1008889885857628184)) (node (node (lf 127555161342088) (lf 1116998268757803072) (lf 127555161342088) (lf 127555161342088)) (node (lf 15101305051) (lf 138000118366250) (lf 15101305051) (lf 15101305051)) (lf 3211583) (lf 981879282807029804))) (node (node (node (lf 139275) (lf 918833285130944564) (lf 139275) (lf 139275)) (node (lf 105015642841255) (lf 954875278302806092) (lf 105015642841255) (lf 105015642841255)) (node (lf 136905372803303) (lf 738667309669056524) (lf 136905372803303) (lf 136905372803303)) (lf 3441023)) (node (node (lf 88520954929301) (lf 1144014369366425654) (lf 88520954929301) (lf 88520954929301)) (node (lf 125907840311429) (lf 1130496974085505032) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121147447) (lf 11812061232) (lf 8121147447) (lf 8121147447)) (lf 1035947767908483083)) (node (node (lf 12013854883) (lf 139646433034298) (lf 12013854883) (lf 12013854883)) (node (lf 1531272257522515988) (lf 137999044657178) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293453) (lf 9371810764144247308312)) (node (node (lf 26941055131661) (lf 8265123235300205346880) (lf 26941055131661) (lf 26941055131661)) (node (lf 1585320401457315872) (lf 16845881406) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244363) (lf 8855301941074556616748))))) (node (node (node (node (node (lf 155653) (lf 1008900880974020652) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 9371927879724791709760) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709823844512) (lf 2056266) (lf 123709823844512) (lf 123709823844512)) (lf 3375445)) (node (node (lf 1140957193) (lf 1035926877187407924) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161190) (lf 8855464088253328293964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16712016101) (lf 9395814412) (lf 16712016101) (lf 16712016101)) (lf 1035911484024225803)) (node (node (lf 119307280507017) (lf 8265006136212335362102) (lf 119307280507017) (lf 119307280507017)) (node (lf 1026937276495052932) (lf 1103486371437723656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712130791) (lf 13153943620) (lf 16712130791) (lf 16712130791)) (lf 125351439925259)) (node (node (lf 1351717) (lf 112157300195386) (lf 1351717) (lf 1351717)) (node (lf 9003002018649834406084) (lf 1130493677161185312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260687) (lf 83569997840408))) (node (node (node (lf 1409359877) (lf 8855464070661142249516) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 1144019866924957760) (lf 4228259887) (lf 4228259887)) (node (lf 1603338648727339044) (lf 1103509465208782916) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490145)) (node (node (lf 10403111059) (lf 8486457135990288580660) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 8855473099850629562452) (lf 1564735) (lf 1564735)) (node (lf 62129856929895) (lf 91269531746326) (lf 62129856929895) (lf 62129856929895)) (lf 864790088797028363)) (node (node (lf 10805797005) (lf 918834386655871030) (lf 10805797005) (lf 10805797005)) (node (lf 12101532535098123534404) (lf 1130494775330652172) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905708437736) (lf 15570157672) (lf 136905708437736) (lf 136905708437736)) (lf 8264916047727113371672)) (node (node (lf 99517413499013) (lf 1035951066443415610) (lf 99517413499013) (lf 99517413499013)) (node (lf 53332287332377) (lf 1103478676735262756) (lf 53332287332377) (lf 53332287332377)) (lf 3277083) (lf 1026904285038542872))) (node (node (node (lf 11074183301) (lf 819754095341912116) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607917) (lf 1008926169741606984) (lf 132504104607917) (lf 132504104607917)) (node (lf 61029808365607) (lf 630578719588712456) (lf 61029808365607) (lf 61029808365607)) (lf 3441003)) (node (node (lf 117110136316053) (lf 9371954894725486215220) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115691323553) (lf 9150666047623862812768) (lf 106115691323553) (lf 106115691323553)) (node (lf 974947) (lf 93469494558756) (lf 974947) (lf 974947)) (lf 112155286781963)) (node (node (lf 6375612447) (lf 8855464076158700388406) (lf 6375612447) (lf 6375612447)) (node (lf 15906480325) (lf 16845537300) (lf 15906480325) (lf 15906480325)) (lf 1720444884563509310) (lf 9371756720948718764056)) (node (node (lf 11879637129) (lf 139646433312826) (lf 11879637129) (lf 11879637129)) (node (lf 123709622493337) (lf 1130507971215212582) (lf 123709622493337) (lf 123709622493337)) (lf 3260715) (lf 9150395803058917769260))) (node (node (node (lf 614411) (lf 864790089333997620) (lf 614411) (lf 614411)) (node (lf 99517816152213) (lf 126450951569480) (lf 99517816152213) (lf 99517816152213)) (node (lf 66528037642343) (lf 127552476479496) (lf 66528037642343) (lf 66528037642343)) (lf 3424633)) (node (node (lf 1253401) (lf 864791188308705334) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1117024657037197418) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056371) (lf 11409080362) (lf 2056371) (lf 2056371)) (lf 105560230330379)) (node (node (lf 123708011454617) (lf 1116998268757737530) (lf 123708011454617) (lf 123708011454617)) (node (lf 14295916739) (lf 137998776221718) (lf 14295916739) (lf 14295916739)) (lf 3547567) (lf 1116976278525132824)) (node (node (lf 58827831861283) (lf 8486421113790339317824) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101305037) (lf 16443113520) (lf 15101305037) (lf 15101305037)) (lf 3342661) (lf 1080958476085575724)))) (node (node (node (node (lf 286739) (lf 1080958476085690412) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 8855446067257749012544) (lf 95119232770189) (lf 95119232770189)) (node (lf 6778806339) (lf 16443572328) (lf 6778806339) (lf 6778806339)) (lf 3490133)) (node (node (lf 3288473609) (lf 1144013269854912564) (lf 3288473609) (lf 3288473609)) (node (lf 4228341803) (lf 1080976068272013388) (lf 4228341803) (lf 4228341803)) (node (lf 1630363545429098570) (lf 9396142092) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94562832187403)) (node (node (lf 119307817394313) (lf 8855301946572114755638) (lf 119307817394313) (lf 119307817394313)) (node (lf 12027736542807803314182) (lf 134699301781512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2089207) (lf 13154238532) (lf 2089207) (lf 2089207)) (lf 126450951569419)) (node (node (lf 11611185315) (lf 1026937269984591930) (lf 11611185315) (lf 11611185315)) (node (lf 9003002018649834291348) (lf 16845635616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195157) (lf 7822338305145354944536))) (node (node (node (lf 2483134469) (lf 9150620983040286703660) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 112157300195400) (lf 7449468971) (lf 7449468971)) (node (lf 125909316706469) (lf 134705744511046) (lf 125909316706469) (lf 125909316706469)) (lf 3391845)) (node (node (lf 1220629) (lf 9371900851529957670964) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 9372026969911710318676) (lf 69823216705591) (lf 69823216705591)) (node (lf 69826572574767) (lf 1044917583901966358) (lf 69826572574767) (lf 69826572574767)) (lf 981883680853491723)) (node (node (lf 10805747853) (lf 954863183674900534) (lf 10805747853) (lf 10805747853)) (node (lf 58829979607107) (lf 1130507969470382092) (lf 58829979607107) (lf 58829979607107)) (node (lf 2089211) (lf 1044939574537420862) (lf 2089211) (lf 2089211)) (lf 810731499703140376)) (node (node (lf 8412526040113556504708) (lf 1144037459110920250) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 66526963769417) (lf 1103486373316771876) (lf 66526963769417) (lf 66526963769417)) (lf 3277089) (lf 6715425585324827770924))) (node (node (node (lf 188423) (lf 864790088797077556) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 1117012562409111624) (lf 3959873587) (lf 3959873587)) (node (lf 108203214782563847118798886) (lf 675614715862499336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375473)) (node (node (lf 117110136283269) (lf 9150611980239078457396) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115624206496) (lf 8855473108646722584676) (lf 106115624206496) (lf 106115624206496)) (node (lf 679987) (lf 855774094120435748) (lf 679987) (lf 679987)) (lf 125351036928011)) (node (node (lf 4228112407) (lf 1080963973644107830) (lf 4228112407) (lf 4228112407)) (node (lf 1843405) (lf 1130531059751780372) (lf 1843405) (lf 1843405)) (lf 3162371) (lf 8412535036313332006936)) (node (node (lf 15637815461) (lf 954868679756546112) (lf 15637815461) (lf 15637815461)) (node (lf 1794139) (lf 137999849963558) (lf 1794139) (lf 1794139)) (lf 3244337) (lf 819749695013699628))) (node (node (node (lf 81000834017446539126980612) (lf 8265006135112823734324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134152566636692) (lf 131948912394312) (lf 134152566636692) (lf 134152566636692)) (node (lf 62129454227529) (lf 7969876220142187741192) (lf 62129454227529) (lf 62129454227529)) (lf 3539321)) (node (node (lf 18143619768329) (lf 981884780365168694) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926090784102505085681668) (lf 1103458883646619656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224480056518695862450) (lf 127554758180906) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026932871938015243)) (node (node (lf 2885984291) (lf 119852807815226) (lf 2885984291) (lf 2885984291)) (node (lf 1728659) (lf 1130491477735243802) (lf 1728659) (lf 1728659)) (lf 3227913) (lf 7822284261949826400280)) (node (node (lf 11544125602) (lf 8265096213702441074752) (lf 11544125602) (lf 11544125602)) (node (lf 1810637) (lf 134701986136112) (lf 1810637) (lf 1810637)) (lf 3260743) (lf 7527136367765052981292)))) (node (node (node (node (lf 1204357) (lf 8265096202707324796972) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 1026926275271098432) (lf 130303739076749) (lf 130303739076749)) (node (lf 15369789635) (lf 134702925660222) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 1812111379) (lf 8412634130898297126964) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 8855446078252865290324) (lf 32439015923739) (lf 32439015923739)) (node (lf 13355938164155175485482) (lf 76970780573708) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1008900880973791243)) (node (node (lf 972865490711117960) (lf 954863182198407222) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 40136939708425) (lf 1130522262853320712) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023607) (lf 15570108486) (lf 2023607) (lf 2023607)) (lf 139646433312779)) (node (node (lf 125905692565667) (lf 1144030862041055290) (lf 125905692565667) (lf 125905692565667)) (node (lf 14497235094) (lf 137999447277600) (lf 14497235094) (lf 14497235094)) (lf 3227927) (lf 8412670144302153367576))) (node (node (node (lf 4630814725) (lf 819754092120686644) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 981901273039798344) (lf 1450033) (lf 1450033)) (node (lf 9003074085041039229092) (lf 138004279394378) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359079)) (node (node (lf 10268876947) (lf 8855419039062914973748) (lf 10268876947) (lf 10268876947)) (node (lf 139650863194294) (lf 9371981937213971415130) (lf 139650863194294) (lf 139650863194294)) (node (lf 62129856913457) (lf 10335371290) (lf 62129856913457) (lf 62129856913457)) (lf 1080962874132037643)) (node (node (lf 87971266199692) (lf 9371927874227233570870) (lf 87971266199692) (lf 87971266199692)) (node (lf 1679437) (lf 1103509461450686476) (lf 1679437) (lf 1679437)) (node (lf 2007277) (lf 1044953867785797702) (lf 2007277) (lf 2007277)) (lf 7822230218754297856024)) (node (node (lf 10847144912193109417990) (lf 1117018059967332410) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12691792317210304249880) (lf 1103500666968145956) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162407) (lf 7527082324569524437036))) (node (node (node (lf 9739988966106397196292) (lf 981883680853540916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 1080987063388209224) (lf 12282388643) (lf 12282388643)) (node (lf 127558852821158) (lf 91268592222216) (lf 127558852821158) (lf 127558852821158)) (lf 3482023)) (node (node (lf 84022336846697872777953286) (lf 9150620987438333214772) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 1117018059967381604) (lf 5033730115) (lf 5033730115)) (node (lf 2007267) (lf 107763280150566) (lf 2007267) (lf 2007267)) (lf 136347495383051)) (node (node (lf 53328528793625) (lf 918839882200645690) (lf 53328528793625) (lf 53328528793625)) (node (lf 16107962572) (lf 1103472078725873686) (lf 16107962572) (lf 16107962572)) (lf 3227907) (lf 918817891968040984)) (node (node (lf 127555161342116) (lf 1035933474257174592) (lf 127555161342116) (lf 127555161342116)) (node (lf 1558297154224209946) (lf 1130500274902138922) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424567) (lf 94562832302124))) (node (node (node (lf 112711552835717) (lf 8855301945472603127860) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578662) (lf 1144046255204073544) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132506789404901) (lf 8560262102494514708488) (lf 132506789404901) (lf 132506789404901)) (lf 3359103)) (node (node (lf 48929945329673) (lf 100062672142390) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182403) (lf 1130488177992351752) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007221) (lf 11811766320) (lf 2007221) (lf 2007221)) (lf 1144030862041055239)) (node (node (lf 12013838499) (lf 7114129466) (lf 12013838499) (lf 12013838499)) (node (lf 48933972369477) (lf 16845586458) (lf 48933972369477) (lf 48933972369477)) (lf 3195149) (lf 864774698452910104)) (node (node (lf 1417261) (lf 8855392024062220468288) (lf 1417261) (lf 1417261)) (node (lf 1843297) (lf 138000521216048) (lf 1843297) (lf 1843297)) (lf 3457353) (lf 8412580083304722071596)))) (node (node (node (node (lf 1597587) (lf 9150593961442522431532) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 1035933474525855808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1035953273856082082) (lf 1103509464806129726) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3318163)) (node (node (lf 10134659219) (lf 9150503893848021368884) (lf 10134659219) (lf 10134659219)) (node (lf 483373) (lf 8855464092651374805076) (lf 483373) (lf 483373)) (node (lf 15906676941) (lf 91269397528596) (lf 15906676941) (lf 15906676941)) (lf 1080958476085461003)) (node (node (lf 10404368998033136959498) (lf 1035927976699035702) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57730333745221) (lf 1130531058946473992) (lf 57730333745221) (lf 57730333745221)) (node (lf 206716307161176) (lf 15570108490) (lf 206716307161176) (lf 206716307161176)) (lf 7084324427007554584600)) (node (node (lf 15369347237) (lf 1080983764853276730) (lf 15369347237) (lf 15369347237)) (node (lf 16510501014) (lf 1103509462792863776) (lf 16510501014) (lf 16510501014)) (lf 3522841) (lf 9371900836136794882072))) (node (node (node (lf 13221568645) (lf 8043600170231632674868) (lf 13221568645) (lf 13221568645)) (node (lf 91882494649641645491191824) (lf 116555346772040) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1892455) (lf 134705744511070) (lf 1892455) (lf 1892455)) (lf 3228009)) (node (node (lf 117110136283283) (lf 8486511179185817124916) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581121) (lf 9150612004428334268512) (lf 1581121) (lf 1581121)) (node (lf 16175177961) (lf 127554087092256) (lf 16175177961) (lf 16175177961)) (lf 100059450884103)) (node (node (lf 120957017686156) (lf 9150593966940080570422) (lf 120957017686156) (lf 120957017686156)) (node (lf 182524098199564) (lf 1130493676355878932) (lf 182524098199564) (lf 182524098199564)) (lf 2089087) (lf 8486313005409049673752)) (node (node (lf 126456052375714) (lf 1117019159478976570) (lf 126456052375714) (lf 126456052375714)) (node (lf 16711950553) (lf 1130496976098770982) (lf 16711950553) (lf 16711950553)) (lf 3309863) (lf 8412526040109193527340))) (node (node (node (lf 10201669764) (lf 98963160514612) (lf 10201669764) (lf 10201669764)) (node (lf 3557187621) (lf 125351439925320) (lf 3557187621) (lf 3557187621)) (node (lf 1908841) (lf 9127378952) (lf 1908841) (lf 1908841)) (lf 3424627)) (node (node (lf 100615582834835) (lf 1144013269855191092) (lf 100615582834835) (lf 100615582834835)) (node (lf 124258908405955) (lf 1117019159479009382) (lf 124258908405955) (lf 124258908405955)) (node (lf 2023635) (lf 11140841510) (lf 2023635) (lf 2023635)) (lf 105557948629003)) (node (node (lf 10625756950164884619280) (lf 1026926274868150330) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6107586627) (lf 1130500273559961622) (lf 6107586627) (lf 6107586627)) (lf 3318163) (lf 1026904284635545624)) (node (node (lf 127555161325704) (lf 1144019866924679232) (lf 127555161325704) (lf 127555161325704)) (node (lf 14832853205) (lf 138000118399018) (lf 14832853205) (lf 14832853205)) (lf 3350935) (lf 1008900880973905964))) (node (node (node (lf 253969) (lf 954862082686779444) (lf 253969) (lf 253969)) (node (lf 105015642841239) (lf 9150539935839179931724) (lf 105015642841239) (lf 105015642841239)) (node (lf 16175145191) (lf 91268860657676) (lf 16175145191) (lf 16175145191)) (lf 3506559)) (node (node (lf 84122774184073) (lf 864791188845625398) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377182341) (lf 1103478674856214536) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523800679) (lf 107764890763326) (lf 8523800679) (lf 8523800679)) (lf 119853881704455)) (node (node (lf 15235080355) (lf 954875276826345530) (lf 15235080355) (lf 15235080355)) (node (lf 1531270608053633044) (lf 137999044821018) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326221) (lf 954846689523990552)) (node (node (lf 3020251173) (lf 8412697187890150195264) (lf 3020251173) (lf 3020251173)) (node (lf 193520556769312) (lf 16443277380) (lf 193520556769312) (lf 193520556769312)) (lf 3375437) (lf 9150449846254446313516))))) (node (node (node (node (node (lf 286725) (lf 1026915279751938092) (lf 286725) (lf 286725)) (node (lf 3288702989) (lf 8412724209487914467392) (lf 3288702989) (lf 3288702989)) (node (lf 1859683) (lf 16443441240) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 2214731789) (lf 98963160629300) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161174) (lf 9150611993433217990732) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16712081641) (lf 9395847180) (lf 16712081641) (lf 16712081641)) (lf 810742494416699403)) (node (node (lf 88520954912905) (lf 8412580088802280210486) (lf 88520954912905) (lf 88520954912905)) (node (lf 1026937276964839556) (lf 1130507969201946632) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2040055) (lf 118760409858116) (lf 2040055) (lf 2040055)) (lf 1080989262411497483)) (node (node (lf 55528894341157) (lf 1080976068271767610) (lf 55528894341157) (lf 55528894341157)) (node (lf 9003002018649834406036) (lf 1130494776672829472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293455) (lf 1080947480969412632))) (node (node (node (lf 2483101701) (lf 9150611975841031946284) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 9372026958916594040896) (lf 7449485359) (lf 7449485359)) (node (lf 1603336999258325028) (lf 134703328641092) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795)) (node (node (lf 12013723795) (lf 954862084163272756) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 9371981933915436531796) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826572574827) (lf 10066935830) (lf 69826572574827) (lf 69826572574827)) (lf 98960878764043)) (node (node (lf 10403094669) (lf 9371864823832450269238) (lf 10403094669) (lf 10403094669)) (node (lf 12101532535098123534344) (lf 1130500272888872972) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905708437720) (lf 882809985535868990) (lf 136905708437720) (lf 136905708437720)) (lf 8412490000317058220056)) (node (node (lf 125906229502117) (lf 123152416636986) (lf 125906229502117) (lf 125906229502117)) (node (lf 66526426865737) (lf 1130500274499485732) (lf 66526426865737) (lf 66526426865737)) (lf 3178785) (lf 8855464059666025971736))) (node (node (node (lf 13221666949) (lf 8855256909476329340980) (lf 13221666949) (lf 13221666949)) (node (lf 16174817457) (lf 1026940568519524424) (lf 16174817457) (lf 16174817457)) (node (lf 65428391780391) (lf 81372987424776) (lf 65428391780391) (lf 65428391780391)) (lf 3457387)) (node (node (lf 12147925125) (lf 8486529193584326639668) (lf 12147925125) (lf 12147925125)) (node (lf 106115624206496) (lf 9372026976508780085344) (lf 106115624206496) (lf 106115624206496)) (node (lf 974931) (lf 11006459940) (lf 974931) (lf 974931)) (lf 116553870163979)) (node (node (lf 2080595991) (lf 9371972910223507357750) (lf 2080595991) (lf 2080595991)) (node (lf 13758931085) (lf 1130507970007253012) (lf 13758931085) (lf 13758931085)) (lf 17114808566) (lf 7084369463003828371480)) (node (node (lf 15637815463) (lf 1144046255204073530) (lf 15637815463) (lf 15637815463)) (node (lf 136903762026649) (lf 1103489671985922086) (lf 136903762026649) (lf 136903762026649)) (lf 3309867) (lf 9371756731943835041836))) (node (node (node (lf 1155085) (lf 7527136372163099492404) (lf 1155085) (lf 1155085)) (node (lf 134152566751396) (lf 1080990361923141704) (lf 134152566751396) (lf 134152566751396)) (node (lf 62129454243913) (lf 9127706632) (lf 62129454243913) (lf 62129454243913)) (lf 3449251)) (node (node (lf 18143619768341) (lf 100060390441014) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530505183301) (lf 1144046255204073578) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859795) (lf 11409113130) (lf 1859795) (lf 1859795)) (lf 112155286896651)) (node (node (lf 123158188531864) (lf 1144019866924613690) (lf 123158188531864) (lf 123158188531864)) (node (lf 14295916691) (lf 137998776385558) (lf 14295916691) (lf 14295916691)) (lf 3383707) (lf 1143997876692008984)) (node (node (lf 90067113590792198824411146) (lf 918839884214009920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843421) (lf 16845766704) (lf 1843421) (lf 1843421)) (lf 3162439) (lf 1116987273641410604)))) (node (node (node (node (lf 548883) (lf 1116987273641525292) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 9150593972437638709312) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181492323) (lf 2007150) (lf 7181492323) (lf 7181492323)) (lf 3178841)) (node (node (lf 3288604689) (lf 7822338320538517733428) (lf 3288604689) (lf 3288604689)) (node (lf 4228341787) (lf 1144026463994724428) (lf 4228341787) (lf 4228341787)) (node (lf 1630363545429098538) (lf 855760899980902412) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 918828887084204043)) (node (node (lf 720660063086346376) (lf 9150449851752004452406) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1468229558381068294) (lf 137997836664840) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 17114783927) (lf 606278) (lf 17114783927) (lf 17114783927)) (lf 1080990361923141643)) (node (node (lf 12148056227) (lf 116555346772026) (lf 12148056227) (lf 12148056227)) (node (lf 14564352151) (lf 1130507970812559392) (lf 14564352151) (lf 14564352151)) (lf 3227925) (lf 8412634115505134338072))) (node (node (node (lf 4630618117) (lf 1080958476085968940) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 1080976068271767624) (lf 4228243495) (lf 4228243495)) (node (lf 130307766132933) (lf 16845226054) (lf 130307766132933) (lf 130307766132933)) (lf 3424613)) (node (node (lf 46732801155093) (lf 8265123228703135580212) (lf 46732801155093) (lf 46732801155093)) (node (lf 96111964126363120197550110) (lf 9372062998708729348180) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69826438324327) (lf 91269800181786) (lf 69826438324327) (lf 69826438324327)) (lf 1026919677798285323)) (node (node (lf 14832378005) (lf 8855392018564662329398) (lf 14832378005) (lf 14832378005)) (node (lf 12175256454401242972170) (lf 1103489670241091596) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2056411) (lf 972885277557702724) (lf 2056411) (lf 2056411)) (lf 7084360455804573614104)) (node (node (lf 1368103) (lf 1035953265466703930) (lf 1368103) (lf 1368103)) (node (lf 53332287234073) (lf 1130507971080994852) (lf 53332287234073) (lf 53332287234073)) (lf 3178789) (lf 810742494819418156))) (node (node (node (lf 319495) (lf 98960878813236) (lf 319495) (lf 319495)) (node (lf 12282405043) (lf 1026943867054456904) (lf 12282405043) (lf 12282405043)) (node (lf 128108608643239) (lf 84671522357256) (lf 128108608643239) (lf 128108608643239)) (lf 3408241)) (node (node (lf 7822230218758660702340) (lf 9371972909123995729972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953452704) (lf 9150621013826612281444) (lf 12953452704) (lf 12953452704)) (node (lf 1666396739890462770) (lf 90166262317092) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126450682773515)) (node (node (lf 6375596055) (lf 1144014369366818870) (lf 6375596055) (lf 6375596055)) (node (lf 1974477) (lf 137998642298900) (lf 1974477) (lf 1974477)) (lf 3187075) (lf 8855256894083166552088)) (node (node (lf 15637717129) (lf 981890277923422272) (lf 15637717129) (lf 15637717129)) (node (lf 52232909840411) (lf 1130522264866586662) (lf 52232909840411) (lf 52232909840411)) (lf 3309873) (lf 819749697295401004))) (node (node (node (lf 9887797121270128132100) (lf 8412580087702768582708) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 136347495776328) (lf 1499191) (lf 1499191)) (node (lf 66527500738633) (lf 8560172030501967134728) (lf 66527500738633) (lf 66527500738633)) (lf 3187075)) (node (node (lf 48930482233367) (lf 1008906378532044854) (lf 48930482233367) (lf 48930482233367)) (node (lf 97926681079912863791333380) (lf 1130480481410842632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040053) (lf 7231979454286396899370) (lf 2040053) (lf 2040053)) (lf 1035940071326973963)) (node (node (lf 2886000675) (lf 123151745351738) (lf 2886000675) (lf 2886000675)) (node (lf 14698569923) (lf 1130494776270176282) (lf 14698569923) (lf 14698569923)) (lf 3260681) (lf 8043645190834743672856)) (node (node (lf 1409195) (lf 8412670166292385923136) (lf 1409195) (lf 1409195)) (node (lf 69825498701915) (lf 138000521019440) (lf 69825498701915) (lf 69825498701915)) (lf 3293511) (lf 7822284272944942678060)))) (node (node (node (node (lf 1335429) (lf 9150539918246993887276) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 8855464081656258527296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15369789603) (lf 138001460543550) (lf 15369789603) (lf 15369789603)) (lf 3473755)) (node (node (lf 1812127763) (lf 8486421107193269551156) (lf 1812127763) (lf 1812127763)) (node (lf 11584834533905444192282) (lf 9150593983432754987092) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16175177957) (lf 76972122750988) (lf 16175177957) (lf 16175177957)) (lf 1026915279751708683)) (node (node (lf 1269787) (lf 981884780365283382) (lf 1269787) (lf 1269787)) (node (lf 57730333745223) (lf 134699301978120) (lf 57730333745223) (lf 57730333745223)) (node (lf 2039929) (lf 901190) (lf 2039929) (lf 2039929)) (lf 1144046255204073483)) (node (node (lf 125906229436579) (lf 1026940568519524410) (lf 125906229436579) (lf 125906229436579)) (node (lf 135254427451542) (lf 134700912427040) (lf 135254427451542) (lf 135254427451542)) (lf 3277079) (lf 954846691000483864))) (node (node (node (lf 9463472261) (lf 7084369478396991160372) (lf 9463472261) (lf 9463472261)) (node (lf 11215908654132681342992) (lf 1008922871206674504) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003056068993060733092) (lf 16845226058) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408231)) (node (node (lf 99516071190675) (lf 9150566944242804670516) (lf 99516071190675) (lf 99516071190675)) (node (lf 17047224511) (lf 1080983764853407834) (lf 17047224511) (lf 17047224511)) (node (lf 202317723713640) (lf 91270202834976) (lf 202317723713640) (lf 202317723713640)) (lf 1116991671687872523)) (node (node (lf 120957017735316) (lf 8412724203990356328502) (lf 120957017735316) (lf 120957017735316)) (node (lf 42336231399437) (lf 137998105427980) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007261) (lf 1044953868188581976) (lf 2007261) (lf 2007261)) (lf 8043591147639215128600)) (node (node (lf 88859811120685952352403462) (lf 1144039658134208570) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101272277) (lf 134701181026340) (lf 15101272277) (lf 15101272277)) (lf 3211559) (lf 7822230229749414133804))) (node (node (node (lf 79791760533807327459983364) (lf 1008905279020417076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 1117015860944044104) (lf 12282388627) (lf 12282388627)) (node (lf 1108013067185963174) (lf 93467615510536) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3506545)) (node (node (lf 10256524826167014998022) (lf 9371981916323250487348) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 1144039658134257764) (lf 5033746499) (lf 5033746499)) (node (lf 2007251) (lf 11140644902) (lf 2007251) (lf 2007251)) (lf 139646432919559)) (node (node (lf 53328528744465) (lf 954868679756480570) (lf 53328528744465) (lf 53328528744465)) (node (lf 1728595) (lf 1130493676490096662) (lf 1728595) (lf 1728595)) (lf 3252619) (lf 954846689523875864)) (node (node (lf 1044931881714614408) (lf 105560230395968) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1558295504352788506) (lf 16845717546) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522871) (lf 918828887084318764))) (node (node (node (lf 13758734477) (lf 9150449850652492824628) (lf 13758734477) (lf 13758734477)) (node (lf 11437512784544503578646) (lf 1144050653250650184) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904835916005) (lf 675616914885754892) (lf 136904835916005) (lf 136904835916005)) (lf 3383707)) (node (node (lf 48930482233353) (lf 1080963973643714614) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377247941) (lf 1103472077786349576) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523817079) (lf 118759067680816) (lf 8523817079) (lf 8523817079)) (lf 1144030862041055243)) (node (node (lf 15235063971) (lf 131948912115770) (lf 15235063971) (lf 15235063971)) (node (lf 48933972254741) (lf 1130507970409906202) (lf 48933972254741) (lf 48933972254741)) (lf 3244301) (lf 8855301930079440338968)) (node (node (lf 26941055131685) (lf 9150539929242110165056) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332690018337) (lf 1103509463866605616) (lf 53332690018337) (lf 53332690018337)) (lf 3162443) (lf 8486367059599694495788)))) (node (node (node (node (lf 1597603) (lf 9371954890327439704108) (lf 1597603) (lf 1597603)) (node (lf 1062946280693858444) (lf 8855473088855513284672) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1876069) (lf 1130531062570352702) (lf 1876069) (lf 1876069)) (lf 3375457)) (node (node (lf 10403094675) (lf 9371864822732938641460) (lf 10403094675) (lf 10403094675)) (node (lf 532533) (lf 9150611997831264501844) (lf 532533) (lf 532533)) (node (lf 15906676909) (lf 9932718100) (lf 15906676909) (lf 15906676909)) (lf 1116987273641295883)) (node (node (lf 10404369013426501148682) (lf 1080963973643829302) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 48933166948361) (lf 137997836992520) (lf 48933166948361) (lf 48933166948361)) (node (lf 206716307046488) (lf 901194) (lf 206716307046488) (lf 206716307046488)) (lf 774702703623634968)) (node (node (lf 12148056197) (lf 1117012562409111610) (lf 12148056197) (lf 12148056197)) (node (lf 1777753) (lf 137999447605280) (lf 1777753) (lf 1777753)) (lf 3162395) (lf 8412724187497681911832))) (node (node (node (lf 10000375941) (lf 8264961099116549947444) (lf 10000375941) (lf 10000375941)) (node (lf 11216124835161333678096) (lf 1080980466318344264) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 61029942616135) (lf 138004279394398) (lf 61029942616135) (lf 61029942616135)) (lf 3309929)) (node (node (lf 12147957909) (lf 1008905279691817012) (lf 12147957909) (lf 12147957909)) (node (lf 4362592305) (lf 9371972933313251541088) (lf 4362592305) (lf 4362592305)) (node (lf 16175177905) (lf 855771895097180192) (lf 16175177905) (lf 16175177905)) (lf 100059450884107)) (node (node (lf 2214846491) (lf 9371954895824997842998) (lf 2214846491) (lf 2214846491)) (node (lf 1495237412451287052) (lf 1130494775867523092) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 69826438225983) (lf 810731502924365848)) (node (node (lf 11879637157) (lf 1144040757645852730) (lf 11879637157) (lf 11879637157)) (node (lf 15101272217) (lf 1130500274633703462) (lf 15101272217) (lf 15101272217)) (lf 3162411) (lf 8486313016404165951532))) (node (node (node (lf 106507) (lf 1080962874132086836) (lf 106507) (lf 106507)) (node (lf 29140480991253) (lf 1080989262411497544) (lf 29140480991253) (lf 29140480991253)) (node (lf 62129454243941) (lf 9127411720) (lf 62129454243941) (lf 62129454243941)) (lf 3252619)) (node (node (lf 12282175639) (lf 9150666023434607001652) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 1144040757645885542) (lf 1613893) (lf 1613893)) (node (lf 2023603) (lf 127554489745446) (lf 2023603) (lf 2023603)) (lf 1026926274868150279)) (node (node (lf 12953329817) (lf 1035933474257109050) (lf 12953329817) (lf 12953329817)) (node (lf 6107586579) (lf 16845553686) (lf 6107586579) (lf 6107586579)) (lf 3449251) (lf 1035911484024504344)) (node (node (lf 1400875) (lf 7822338327135587500096) (lf 1400875) (lf 1400875)) (node (lf 14832853197) (lf 138000118562858) (lf 14832853197) (lf 14832853197)) (lf 3547567) (lf 1026915279751823404))) (node (node (node (lf 385041) (lf 981883680853655604) (lf 385041) (lf 385041)) (node (lf 105015642742935) (lf 1008918473831350348) (lf 105015642742935) (lf 105015642742935)) (node (lf 16712016103) (lf 747674508923813900) (lf 16712016103) (lf 16712016103)) (lf 83566776221707)) (node (node (lf 119307280507029) (lf 7527136373262611120182) (lf 119307280507029) (lf 119307280507029)) (node (lf 1026937276964839618) (lf 1130500272620437512) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8523800631) (lf 12751290430) (lf 8523800631) (lf 8523800631)) (lf 1035951066443415563)) (node (node (lf 12013887651) (lf 981896874993221690) (lf 12013887651) (lf 12013887651)) (node (lf 1531272257522401300) (lf 1130531060154433562) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162383) (lf 981868287690866712)) (node (node (lf 24741897609229) (lf 8486484164185122619456) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101305049) (lf 2007110) (lf 15101305049) (lf 15101305049)) (lf 3391821) (lf 9371810775139363586092))))) (node (node (node (node (node (lf 548869) (lf 1035922479140896812) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 8486511185782886891584) (lf 97318390292645) (lf 97318390292645)) (node (lf 6913040483) (lf 16846094424) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 3288473613) (lf 1080962874132201524) (lf 3288473613) (lf 3288473613)) (node (lf 1107986125593821334) (lf 9371972922318135263308) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117024664621465828) (lf 118756651761676) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 94561892663307)) (node (node (lf 119307817394325) (lf 8486367065097252634678) (lf 119307817394325) (lf 119307817394325)) (node (lf 56629748359235) (lf 1103489669972656136) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712130743) (lf 13154107460) (lf 16712130743) (lf 16712130743)) (lf 1144039658134208519)) (node (node (lf 10773132750418740527108) (lf 1144026463994478650) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9002984002601856041108) (lf 1130496975696117792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223) (lf 1116976278525247512))) (node (node (node (lf 4630585349) (lf 1035922479409578028) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 9372062987713613070400) (lf 3154468903) (lf 3154468903)) (node (lf 1603338648727093284) (lf 16844931142) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539297)) (node (node (lf 12013756563) (lf 8855392017465150701620) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 1080980466318524500) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129856929839) (lf 118757322850326) (lf 62129856929839) (lf 62129856929839)) (lf 918833285130780683)) (node (node (lf 14832328853) (lf 8265096208204882935862) (lf 14832328853) (lf 14832328853)) (node (lf 12101532535098123517960) (lf 16442818572) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1121531563521933528) (lf 882809987951788094) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 9150359763266782461976)) (node (node (lf 125905692565637) (lf 1080987063388209210) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933972287513) (lf 16443015204) (lf 48933972287513) (lf 48933972287513)) (lf 3211553) (lf 9371972893730832941080))) (node (node (node (lf 13221798021) (lf 9150404814656219037748) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 1035947767908483144) (lf 131954281685164) (lf 131954281685164)) (node (lf 61029808136231) (lf 666607516607741960) (lf 61029808136231) (lf 61029808136231)) (lf 3506539)) (node (node (lf 14295408773) (lf 1026919678201331764) (lf 14295408773) (lf 14295408773)) (node (lf 12953567408) (lf 9372063005305799114848) (lf 12953567408) (lf 12953567408)) (node (lf 811091) (lf 118758262374436) (lf 811091) (lf 811091)) (lf 119852807700491)) (node (node (lf 4228112411) (lf 1035927976967716918) (lf 4228112411) (lf 4228112411)) (node (lf 15906480269) (lf 137998642003988) (lf 15906480269) (lf 15906480269)) (lf 140204511772862) (lf 819738699897421848)) (node (node (lf 15637733513) (lf 1144050653250650170) (lf 15637733513) (lf 15637733513)) (node (lf 136904298930329) (lf 1130511269750145062) (lf 136904298930329) (lf 136904298930329)) (lf 3178801) (lf 819749694074175532))) (node (node (node (lf 9887652990688889487364) (lf 7822284277342989189172) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134152566751380) (lf 1117019159478976584) (lf 134152566751380) (lf 134152566751380)) (node (lf 66527500755017) (lf 855758700957646856) (lf 66527500755017) (lf 66527500755017)) (lf 3473785)) (node (node (lf 13745439023113) (lf 918834384642457654) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042054213) (lf 1144050653250650218) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859763) (lf 118758665027626) (lf 1859763) (lf 1859763)) (lf 119852807815179)) (node (node (lf 1335331) (lf 112155286896698) (lf 1335331) (lf 1335331)) (node (lf 1794259) (lf 1103509462121775126) (lf 1794259) (lf 1794259)) (lf 3178761) (lf 864774696171208728)) (node (node (lf 90068884478223274941366282) (lf 8855355995265201438784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832804045) (lf 1130507971886301232) (lf 14832804045) (lf 14832804045)) (lf 3211591) (lf 1144008871808286764)))) (node (node (node (node (lf 548899) (lf 1144008871808401452) (lf 548899) (lf 548899)) (node (lf 130304007577765) (lf 9371954901322555981888) (lf 130304007577765) (lf 130304007577765)) (node (lf 6913024067) (lf 2056302) (lf 6913024067) (lf 6913024067)) (lf 3359067)) (node (node (lf 1204243) (lf 8043699249423435006004) (lf 1204243) (lf 1204243)) (node (lf 3959775259) (lf 8412724220483030745172) (lf 3959775259) (lf 3959775259)) (node (lf 1630363545428901930) (lf 882782497745174540) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 954857684640038923)) (node (node (lf 972865490711134356) (lf 9371810780636921724982) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 48933166964805) (lf 137997836697608) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023655) (lf 14496235590) (lf 2023655) (lf 2023655)) (lf 1117019159478976523)) (node (node (lf 15369281699) (lf 1080980466318344250) (lf 15369281699) (lf 15369281699)) (node (lf 16577667223) (lf 1103489671583268896) (lf 16577667223) (lf 16577667223)) (lf 3162391) (lf 9150503878454858579992))) (node (node (node (lf 2483200005) (lf 1144008871808679980) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 1117004865827602504) (lf 7449468967) (lf 7449468967)) (node (lf 128108474179749) (lf 16442441802) (lf 128108474179749) (lf 128108474179749)) (lf 3457381)) (node (node (lf 10182836929063844724740) (lf 8412697181293080428596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200686117047) (lf 1035947768177016922) (lf 140200686117047) (lf 140200686117047)) (node (lf 61030076833839) (lf 107762474844186) (lf 61030076833839) (lf 61030076833839)) (lf 1035926877187244043)) (node (node (lf 14832377997) (lf 9150539923744552026166) (lf 14832377997) (lf 14832377997)) (node (lf 12175328511995280900106) (lf 134699570216972) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2056429) (lf 1044942872669372484) (lf 2056429) (lf 2056429)) (lf 810731500642664472)) (node (node (lf 10846928735012479320070) (lf 125351439925306) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 66526963769369) (lf 1103489671851704356) (lf 66526963769369) (lf 66526963769369)) (lf 3195173) (lf 7084360466799689891884))) (node (node (node (lf 581639) (lf 918833285130829876) (lf 581639) (lf 581639)) (node (lf 12148170915) (lf 1035951066443415624) (lf 12148170915) (lf 12148170915)) (node (lf 135255501365474) (lf 87970057289736) (lf 135255501365474) (lf 135255501365474)) (lf 3441009)) (node (node (lf 1237015) (lf 1035926877456089140) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 9371981942711529554020) (lf 1597507) (lf 1597507)) (node (lf 2023669) (lf 93469628776486) (lf 2023669) (lf 2023669)) (lf 7114014731)) (node (node (lf 6375858207) (lf 9372062982216054931510) (lf 6375858207) (lf 6375858207)) (node (lf 1974497) (lf 1130488178931875862) (lf 1974497) (lf 1974497)) (lf 3195139) (lf 864774695634288664)) (node (node (lf 15637815433) (lf 1008911876090298432) (lf 15637815433) (lf 15637815433)) (node (lf 50033349713947) (lf 137999850127398) (lf 50033349713947) (lf 50033349713947)) (lf 3391797) (lf 9371765739143089799212))) (node (node (node (lf 11610988677) (lf 8486367063997741006900) (lf 11610988677) (lf 11610988677)) (node (lf 34638307680295) (lf 139646433312840) (lf 34638307680295) (lf 34638307680295)) (node (lf 66528037642313) (lf 972852292208869384) (lf 66528037642313) (lf 66528037642313)) (lf 3219847)) (node (node (lf 48929945346057) (lf 1026920777309962294) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289283) (lf 1130484879457419272) (lf 117111747289283) (lf 117111747289283)) (node (lf 2007269) (lf 107763951239216) (lf 2007269) (lf 2007269)) (lf 1080976068271767563)) (node (node (lf 11208532131) (lf 125351037042746) (lf 11208532131) (lf 11208532131)) (node (lf 14698569875) (lf 1130496975293464602) (lf 14698569875) (lf 14698569875)) (lf 3326217) (lf 8412580072309605793816)) (node (node (lf 11544125602) (lf 8486457142587358347328) (lf 11544125602) (lf 11544125602)) (node (lf 69825498701855) (lf 138000521052208) (lf 69825498701855) (lf 69825498701855)) (lf 3342663) (lf 8043645201829859950636)))) (node (node (node (node (lf 1597573) (lf 9371900847131911159852) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 9150611986836148224064) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15504007363) (lf 138001460576318) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 3422740499) (lf 918833287144243252) (lf 3422740499) (lf 3422740499)) (node (lf 532539) (lf 9371954912317672259668) (lf 532539) (lf 532539)) (node (lf 16175177933) (lf 82473304375316) (lf 16175177933) (lf 16175177933)) (lf 1035922479140667403)) (node (node (lf 50031738740763) (lf 1008906378532159542) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166964745) (lf 137997836861448) (lf 48933166964745) (lf 48933166964745)) (node (lf 1693419988264484952) (lf 14496235594) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 6641602569237720039448)) (node (node (lf 12148121765) (lf 1035947767908483130) (lf 12148121765) (lf 12148121765)) (node (lf 135254427451542) (lf 137999447310368) (lf 135254427451542) (lf 135254427451542)) (lf 3293463) (lf 8855392002071987912728))) (node (node (node (lf 10000343173) (lf 819754093060210740) (lf 10000343173) (lf 10000343173)) (node (lf 11216124835161333678124) (lf 1026937269984591944) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9003074083391570215076) (lf 1103509466550960216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424615)) (node (node (lf 12147925139) (lf 9371927873127721943092) (lf 12147925139) (lf 12147925139)) (node (lf 139650863194294) (lf 1144034160576118874) (lf 139650863194294) (lf 139650863194294)) (node (lf 1657386792662138928) (lf 10738024480) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1144013269854748679)) (node (node (lf 120957017735308) (lf 1008906379203444790) (lf 120957017735308) (lf 120957017735308)) (node (lf 182524098199620) (lf 1130491477332590612) (lf 182524098199620) (lf 182524098199620)) (lf 1941725) (lf 8264952076524132401176)) (node (node (lf 12282290339) (lf 126450951569466) (lf 12282290339) (lf 12282290339)) (node (lf 16711885013) (lf 1103509463061299236) (lf 16711885013) (lf 16711885013)) (lf 3227943) (lf 8043591158634331406380))) (node (node (node (lf 9740205138888510980100) (lf 1026919677798334516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 819754100241744018) (lf 1144037459110920264) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 135255501365414) (lf 96766150443016) (lf 135255501365414) (lf 135255501365414)) (lf 3359091)) (node (node (lf 10256632915856673923078) (lf 1080962874132480052) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14161584323) (lf 9150666049822886068324) (lf 14161584323) (lf 14161584323)) (node (lf 2056439) (lf 11140677670) (lf 2056439) (lf 2056439)) (lf 139646432919563)) (node (node (lf 53330676293657) (lf 981890277923356730) (lf 53330676293657) (lf 53330676293657)) (node (lf 6107603027) (lf 1130494776001740822) (lf 6107603027) (lf 6107603027)) (lf 3260675) (lf 981868287690752024)) (node (node (lf 127554490237064) (lf 1080969471201968192) (lf 127554490237064) (lf 127554490237064)) (node (lf 137453719216338) (lf 1130507971483648042) (lf 137453719216338) (lf 137453719216338)) (lf 3391803) (lf 954857684640153644))) (node (node (node (lf 112161729912964) (lf 9371810779537410097204) (lf 112161729912964) (lf 112161729912964)) (node (lf 11437512780695877238806) (lf 8265096220299510841420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15638257893) (lf 693631313126834188) (lf 15638257893) (lf 15638257893)) (lf 3408255)) (node (node (lf 10330573015638421454868) (lf 1116992771199549494) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 117111747289221) (lf 1130494775062216712) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121147495) (lf 127555160834096) (lf 8121147495) (lf 8121147495)) (lf 1008926169741606923)) (node (node (lf 11476983971) (lf 136347495497786) (lf 11476983971) (lf 11476983971)) (node (lf 1531272257522516036) (lf 137999044624410) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260685) (lf 9150449835259330035736)) (node (node (lf 3288703019) (lf 9371900858127027437632) (lf 3288703019) (lf 3288703019)) (node (lf 193520556818520) (lf 138000521347120) (lf 193520556818520) (lf 193520556818520)) (lf 3195211) (lf 864785693569187884)))) (node (node (node (node (lf 106663500726404) (lf 8486529189186280128556) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719403) (lf 9371981922920320254016) (lf 3288719403) (lf 3288719403)) (node (lf 57731139018789) (lf 138001460871230) (lf 57731139018789) (lf 57731139018789)) (lf 3408225)) (node (node (lf 12013707411) (lf 8265096207105371308084) (lf 12013707411) (lf 12013707411)) (node (lf 532525) (lf 9371972926716181774420) (lf 532525) (lf 532525)) (node (lf 15906480301) (lf 118757188632596) (lf 15906480301) (lf 15906480301)) (lf 819754091852234763)) (node (node (lf 14631002258) (lf 1116992771199664182) (lf 14631002258) (lf 14631002258)) (node (lf 57729259970569) (lf 1130488178260787212) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775456473) (lf 127557845188696) (lf 136905775456473) (lf 136905775456473)) (lf 7822194189957278826520)) (node (node (lf 15369412773) (lf 1144034160575987770) (lf 15369412773) (lf 15369412773)) (node (lf 53332287332425) (lf 1130494776941264932) (lf 53332287332425) (lf 53332287332425)) (lf 3195163) (lf 9150593950447406153752))) (node (node (node (lf 11074117765) (lf 8412535051706494795828) (lf 11074117765) (lf 11074117765)) (node (lf 12953460909) (lf 1117009263874179144) (lf 12953460909) (lf 12953460909)) (node (lf 61029942616103) (lf 16845226078) (lf 61029942616103) (lf 61029942616103)) (lf 3359083)) (node (node (lf 14295441557) (lf 8855446060660679245876) (lf 14295441557) (lf 14295441557)) (node (lf 35738356162593) (lf 8855473106447699329120) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175145137) (lf 87967239061536) (lf 16175145137) (lf 16175145137)) (lf 1026920777309929483)) (node (node (lf 2214846487) (lf 8486529194683838267446) (lf 2214846487) (lf 2214846487)) (node (lf 182524098150412) (lf 1130496974890811412) (lf 182524098150412) (lf 182524098150412)) (lf 1720444884563640414) (lf 8855247886883911794712)) (node (node (lf 11208532105) (lf 131948912394298) (lf 11208532105) (lf 11208532105)) (node (lf 16711884953) (lf 16443031590) (lf 16711884953) (lf 16711884953)) (lf 3195179) (lf 810742498040643628))) (node (node (node (lf 221195) (lf 1116991671687921716) (lf 221195) (lf 221195)) (node (lf 3557072917) (lf 1117018059967332424) (lf 3557072917) (lf 3557072917)) (node (lf 66527500755045) (lf 118756383326216) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)) (node (node (lf 12282159251) (lf 9372026952319524274228) (lf 12282159251) (lf 12282159251)) (node (lf 55530236715075) (lf 9150666050922397696102) (lf 55530236715075) (lf 55530236715075)) (node (lf 2056419) (lf 11140972582) (lf 2056419) (lf 2056419)) (lf 1026926274868150283)) (node (node (lf 15100813465) (lf 105560230330426) (lf 15100813465) (lf 15100813465)) (node (lf 1745107) (lf 1130507970141470742) (lf 1745107) (lf 1745107)) (lf 3482023) (lf 83569997725720)) (node (node (lf 58826892337187) (lf 8043699256020504772672) (lf 58826892337187) (lf 58826892337187)) (node (lf 1810651) (lf 1130531061228175402) (lf 1810651) (lf 1810651)) (lf 3178821) (lf 1035922479140782124))) (node (node (node (lf 385031) (lf 1008905279020531764) (lf 385031) (lf 385031)) (node (lf 135802505322663) (lf 9150593979034708475980) (lf 135802505322663) (lf 135802505322663)) (node (lf 136905372803301) (lf 93467883945996) (lf 136905372803301) (lf 136905372803301)) (lf 1008889885857349643)) (node (node (lf 88520954929289) (lf 7822284278442500816950) (lf 88520954929289) (lf 88520954929289)) (node (lf 954875284410613892) (lf 16442785800) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7986798647) (lf 12751585342) (lf 7986798647) (lf 7986798647)) (lf 1117015860944044043)) (node (node (lf 15235113123) (lf 1008918473160097850) (lf 15235113123) (lf 15235113123)) (node (lf 119311307415701) (lf 137999044952090) (lf 119311307415701) (lf 119311307415701)) (lf 3211535) (lf 1008889885857742872)) (node (node (lf 3020251149) (lf 981890278997311552) (lf 3020251149) (lf 3020251149)) (node (lf 15101304993) (lf 2056262) (lf 15101304993) (lf 15101304993)) (lf 3457357) (lf 954857684640268332))))))
set_option maxRecDepth 524288 in
private def p24326 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8de11b8b4f027a2d422dfc0811b8616fa6f9c66d0b7937860408c331b45374632e85b69b3b2d6459f8af91b2f039c0694bc98116021c57646fb8b5215ae32e856a888b013422245c781d605622b9c40102c915462958a1b1bc212a45114237827e05145b541178b9a045c11b454d9aba0e52222c02300a508de29584e309ae0a1c15c41178b9a365c08b8236888719bc2b943cf9b3a08e211bc5cd1781045e08b8237181e111c61342379b4a045c2e68c0f046e2db42238b76846f303c6e88be50b9a08dc6d28dd909122f3c1128149079a2f2429686fb05aa0cc42fb85510afe0204045855b15ed08de6078dd11b4a376408b8be503ee08da149cd3d0c5108de21f8443088a05b40268489044a14bc296852b03ce16f42df854d0aa2171c2da8da304da0acc15d8237095220bc55b8d59042e066c1e7829303062b542118daf899a36bc3144ded851e26626e8c117181e17345dd844717b1365e0f68df31b8e14ac01a805b01fe365a6e7c061009a05b46f181e70b6a35ae33785be986737442db481982c20b322aac04d1bc5045e5f2855503ee155403085cd1bda36946078be5044a045c5b6816d1bc616d42a885bf03ce07962448b78822f14bc2aa81dd1032085c03085cd1bda135c26f84591b4a303c5f282251bee2f2c0b68de30b6a15442df81e703ca045c2ad8d6a822f14b429584b3094a30cc55981cd022e2c3c0458dce9bef122414789b69ad72f2c5878de3011635aa40cc55500c2173426b84df08b236945f28c0f0a5a20643ef882703c612245e58b79022e373c045855b1aa915562e68ded181e2f941128df71be615526fec57d0cda15c26fdc3451bf3010403b4df383da37cc6e34df79b4a156a2d9c087040608e22adc5310ab6016c07f80fb0269156e2988035006e04e2003c5b30b7615342ad85670bda001a2aacbbb15f2022c6d28b6f1bb214ac15c826d03662f742db81490aaa37d62c080809be707b410581d0800f001c02b4df18cba17a26f7c5bb0c3617b26f6c04d009e2f226f5c16703e1378e0b681b09bbf0b541864d63803207c25c4c12317112ca601b8d628b9b303c29585cd1bd6377c15a82b904fa2f9416682bb00f608ac0308b2903f208d42e385c90a9a15442de85731bc6048403380050052079c2448b469bbf303c6f585cd0a560ad415c827d17ca2ca415d806103f2021c6ef4deb8b9a371c0f68bd4847708ec0404de980ce08d46f3c5730cde17226f2c65d0b2537862958a25144212b450e4dd78b26374632e85808b9b37440bb8c0f0a560ad415c82bb059a09f40918dd703e6378211dc5850476156c2e64de19bc2378e6f18b7b029a2d3a6f1c14502922d926f0cde117c9001e003830a9bc337646ef808b0a5e14b40df81c103722bcc58684c116363554259843d1561377e1128d9f009637760278b609bb3017c0308b6e9baf05bc01f852f09c6138426f84d100ee04ac13380a90356007c0e082f1086137460bb8c0f0a5e14ac27184e1042e374415a82b9057609f41668123025602a46eb8bd516ba2f945b9822b028a37626edc4ad0f79376602f84e109be012c6cf808b160200d403b801f068a0b6a6ebcbe51bab2ea40fa8bd49ba719b42c74d9b80a602046cd85669ba314ac0db82b882ef05dc0f84dcf8442013429580811b3e160415d8555056616dc13681ae9b9b05140694dcb8cda16ca6e4c66f0b3d371e2978219043a37160b881f08bcb19b42f24dc38cde15fa6e0c52b05860ad26dfc5a502b536ee0468dba9b7b0aec6ddc1590102366c2d24db9810216046dbc5550b2603526dac09b01c136ce0d78db18b2a19242dc458b8cde162a6d7c6750cad36b60468d9e9b5700d407f805a9b5319dc320c6710c81369e2dd80810ab616126d2c52d1b41368e0b681ae9b43028c08f4d9f846a367604085c71b3719b42be465186fe03322afc55f0ca1366627d864b8c9615026cbc2cd05691576331855d0c9e12d26cac4f50a8234fc28b4d9387da0fda6b9c19f04c9350e296811e8bab13d46a14563875611bc6b945258ac617520bdc4f1076e14920bcc17902f613aa6c8c3790ac3182c28d85610cd115966bc85650ce5363e6b8851a9b1b03741434d8b89ee119c28b4d8989ea150a2e7c6710b9d361e2798d868acb159432f851a9b0f09341334d858fe60a5c3ee4d838a0e183a6c0c4ed090a148a30ec6730aca18741fb447989da11e26bfc4f50a3535f60b9801e9af7180c1bc4d7989fa150a2e8c6750ba135de1fb86050ce2187a32dc4f106be0ee41f480bf0709183e27685248c0f196c26646038cca181a2efc6030a4319d4307447988f214822a5c0190036106a1aec35706ba0bac00885df0cda152a6bac53f0c9712d433986750c9535ce28b8d7187ee35be33186650c4135b6009801b05fd099627982649ad708e46b4c5b31acf19b42e34d658a5614e26b1c10500b505d6324859482e705cc0ba84ea9ac3136427283949abf140c2934d5d8216016a083c1070791356e24f85388a5313b42944d598a56270a1ccc39909b60e4a6abc3ff0a71355658783cd162d354e0d48195003d354627c83af0a35353e24f8d4d89c213546a5c3eb0a71352628c84231a8f1984315c6710c55351627484db03720a1a6a1c5191a83150469fc65f1a7b19d43394d3b89f2146a69cc36306ca007a69bc1770375) (q (ReplayFast.packedGroup 6 0x2e4e26b84df08b22ffc02f8049046202042bf866f0bee2d845c98ab983e22ae40f64b9397c22e4c2238dec97cf02042bf866f0b3e392c5e64ab982ce07cc55c4b61846e2f9255cc05f009202042c0865d0b6e392c6cf81af04da24ca31ac6590c692ad626b84df08b214b42958be7177a2fdc5f98ab18a7a111c55945e98a5a14ac55c8ab5095a2ac2146cbe7183e2fda11bc5e9051a051c11b8dc117fd0a362f481770a560a346198dc1057209b413e805f00922f64616822b0102160432e859316c130ce14685e902ee392c618cbd9185330b460a8c29183f14b429582910a7a267a146c28d0bd214ac15c827d1c750a362f4817700be01241468c1f010215fc33785f70bd205dc5c9428d8bd205dc725805f0092307c040857f0cde17dc1468bd71773303c6198c16851b017c02480810afe19bc2cf8e4b179a392c296852b051a2ee25c9ce4b00be30fc5ee8c3318612d865b08e15172530ce16a8e3c9407280c60b4bff828e052460c45e98bd2370471a8c3317fd39566e08b8a9867303c5e0852b0bd20ae4136805f009208bc2238c33010138d60a4813d17312f3e1138da28bd32f3c60c8149179e2f0c725805f009214b426f84d70a56305c60a84590462303c16a844701022abc5598581094a197455885e9097e0c2c18c8c1c9bd703d40ad4bcf84622adc0a3805f009202042c186490c32392c26f84d708b237ac1f8cbcf07e22f426f5c14700be012404085810cba16dc725852d0a5638d4223899715660a44155853d17ba37ac0da4e35828e017c02480810afe19bc2cf8e4b17722f36148811c978f179c5c6c66f0bed0a3629e828c956f392c29684df09ae14ac6148c2d08b214f44cf8ab715660a442518bd91c6a2ae2591cbbb1c3e2c8a595cb2b1c3e2f5a11bc1150a5604f411b8b8d04fa0ae25cfcbe11c3e2cd259ec5930cba168408c4651830e0a7411a45ad8afe19bc2a7857d0cda16b42b3805f009207b40f881f3002a00640b38171173e00940088053030e015c04980e304b20c5c1898b3d179a19445e34e51809239425dcc5810cba16dc2be866d0ace2f840bb8bd1054608c40248bb902d238c40f881af01c60064136827101c22da2729c223045a2ef2728c4471b4d30f625f8c3c9c97392c6044e4f838a113a726c02100d52fbe044808b17de2e5a725c3cd180535a62b585c0847b08f46b48da2964b022c0418b2497df37045f74e4982ee2f522c3c5870101307e7148bd70456307a1f8c53d07e1391e040857d0cda159c02b4e4586fe03f41e44e4381ce0352720c04901d6035271fc55103ca2dfa71ec489066138a61148e289c77135c270839a9c1303ac7044e1581d6385271cc57d010138de716822317ad38d612081ec846338d41178231178538d65e8822d183d38ce12282ca851b0a344cf4ded8a5a14ac5eb8bdb0a7a0f345594de3888e378a6d3cda70361280e2448dec8cb319c432c84cc8b2f16ec30d859701b124ce296852b12660a94154899e920314b4295890114060aac4ab4e31809200940294bb997c2081c5dc4e2f8092366a716c229043e2f9a715c489186138a61188be0986730cc0d949338a5a14ac49982a711d5389e02480eb01ad38965f3827116b5388e04a814500c20a4413881191c2a37942d04e218c361712103c171040d17be2ed85ee9c3f08240f64dfd9bfa020270ec57f0101081e10381ee9c371bec0ac4e198092020c70c4b4381ce2d0a70cc06700aa385e2b585749c2b02540694e13853a384614b885a9c1f350c04e813a9c1b0a64705c29d12bd175e33885d69c130124044813f02b2034c701cde50b51170e32485c29c03019c6c8c5c50c3615e26b3c4f507da158a5b8cdc116e1356630d855896fb00d409d4b6f86ae0ea46c84ae589ea1462308c6710c21198e33286628b0b1614040482f96ea36945af482d96ba20866d28b728c0b19c430245518aa220845b98bf91b4a20bc41684e309ae0a12417c4e309ae0a1415d8e0d1c123562416c2c7105916f62de8d67046920b6706895e9043045c2a8ce0109c6135c295855110422dcc6d28df7056a0a1c11f8245037220b45b7882690431544295882f047e0ad22a8ce0309a2138c26f84d70a5614bc7058b751042090411f8e0d0aa20a9c5728283037a07140dc8b7d08662b7422e8ad48aa3380c7058b75104208fc706824109c6135c2a881b9050515462a88b7e9043382c5ba8e0309a2138c26f84d70a5614bc41782a705561fdc3e68245105a0a0c0de81c503722df4219882708ba2082706c52b1c1a0a941558a229c1b14ac4a682a71211382e6d28e0309c6135c29582851c1608fc4178e0d0f99382e27184d7050a380c2958e0b1212288c706c2ab17f1382e27184d7050a380c2958bf9054e0a944a64e0389c6135c6ac87e1047e257c7028b731b4a0a147014e058a560ad2700c4e309ae14ac14d8d591c0a38045b98da51bee0ad41438245037226fc5b789b69c030a6c7008b729c130aa44794e07837a0a0a700cd5909c6135c6d2828511e6381c700895e9c0f14b44cc8d59059205844d283ed1811381614d811716e636946ac84e309ae0b1c142895f1c0723cc700c2a917f137fe0b082ca9bef14ac15c4d5588be35225b7c4a9181d19ce33a86731b1107960f28b6e95e735545794dc38466045a5a7c09d1a852cee59d80e516a9) (ReplayFast.packedGroup 6 0x163e03181210246369408e8afd15e22f245768aef0446012c0a580290b1e37f4033458f823a07cc0fc81ed15f1034e04880e501a508c608e823103862c02118c0d9046214b408f80131b4a135c270854d01b515fe00d8013060508c65fc80d90b1e08c2103c207046d08c606c8593039208c42e680e3180636942cb81150aa224040a585ad1782035c2ca86490b72368c2bf45cd80b616de01b853116f9081e1948b5d040e16b61388bc0840f081c47e4597809601345ab4593822a154408e8b0f163a122457c858f83e200646a140d996e62fe406c81770a5e163c2c980db037e085c60182910a5a2f9460483cd0fb207d45d445939c9203622c7c0d90386036e08e8b008153036c05445838b7e07a206cc0d916e5160601d805a81b303645fc42078a56081c153892481b3036460143cf81c6016a0d8c04d036107962c1808081b303640f283ce851b0ef402d422d809a388a103c52d11e623ac19488e681b32dcc06c81dd051a2cac1038bad00562f0c0268c0f182e017c0f88167182a0b54223822d16be0254008854f0cde179c6ef422d823a2c1406c822d03e10a3671d80d903e208b426b84df08b20474296852b15ee2c745868af315622c5a116c01909c6135c270828301c2040c1c841b59bfa01aa06cc0d917fe38fa06ccdd9051a38fc2c08bf909c6135c144822d0a560a4406c8bcb16c630d4026816d012a09c447c88f3095a165c0da40d989c6135c14480d9178209c45ae40d985221aec4798901012a2cf406c45819c7e0a34116811d15f22f5c5dd8b59009a025413880d90b2a19242dc81c90aff2e840b481ae851b2f5471f855b023a14b45828b0f163a0a442448af3133108b61168229044e2f0a116c22d17ad07961e68c08823b0a340f285cd0bee079429582b904da0ad415d8dc10a5a047c0478da5023a15fc704814d173115fe5a8814316c904760f2811d0aa214b4295828d02ee0ad415c82bb04da09f42bf8bef0c32047c2d6808f1b82163c2f4457f83ca0a3429582b904fa05dc2bf85cd0a5a16dc08f808f03ca14ac15c826d056a0aec6e085e90456303a2bfc0490a5a17dc08f8b4f011e1604040806100c615fa2c0c1e50a560ae413680490b0219742c9882d1686034a416c11d105920866d282871bed1866045808903ca04745b88b6a851b079408e84e309ae14ac15c8821050d07961468c17023a0a342a881e5178605dc5eb858f8912303a0f2c11d051a20bc0f2814d183107960f2828d023a20bc5ba852d023e02745a280e70b5a11142b3866d0b1e023c02480d4851b079408e8551051a05dc2db8da50b5a24cc71485b70a5a047c04e808f1b4a04742a880490c32018c04085810cba164c48089970912390c5a649978092390c59f490192022da230cc04917b62d8c5a3806101ce36e2146c11d051a079411885f70a5a047c04e808f003236942d681f10c3117de08e8b728b5b02240458b8916490fc67168e3717a5079608e855103ca303c1f88489182d0fc61f881e583ca05dc2db8da50a5a047c00c85ad09be135c72745e996b238245c345b7823a38fa0f2c11d0aa214b40f28c2d16ee047c00c81f117b2122461341e5823a0a3411885510a5a138c26b81e51b4a047c1448019011e02740f886190112020c2db85f709122e5c0918b308b6f135c26f845917ba17a42db41e5823a15445bf8b6d16f207940318e1f03e22c7c0b380831ca1186608e85510092265c03080810b0219742c98a0309122f2c5b18619168d280e0248b69169a18645e84997809201442bf8bbb16b2018c13880811bae3672499c14b16d22d8c480c48916b118661388d968bef2e740918b348bd32f842238bba8b6f14ac5f08bbb16b214f413889488b5b138c26b8285037508b61168bba8b3f17942b343f1823a14b45ba83f117ad15fe08e852d16f22f6c1f8cd63023d0a360a5814f16ca36945bd411d851a045c146811d01123952146c11d0116392c1f8857f051a2fca2bfc3f11c9614b426f84d70afe167c6078c17182a12240e28c1d089e10f4557459f9c960fc429682911332167c60f8e2a8b3f392c2bf852d09a2137c26b852f037a07142198c41089e148c4ca899708be26722bfc3f11c9614b42bf8a03181d15fe72583f1052214ac296899f1332137c26b8459132e12b460743f19c96047404583f117a605dc55a8bec87e3392c08e808309be135c5cf8b2b07e205dc5ee8c31038a2f7c227843d1bd90fc608e808316462e7c725852d09be135c2958459156e111c5578ab307e2129429e8319187a17a21f8c52d148d08f6024823c879f0f3c1638236879f138c26b8282846f24cc480411d846e045c5b082371c96017c0248bff023a05dc71b80810afe19bc2cf83cf07e230545ff805f17990fc61e78bff00be01245b08237023a05dc71b80810afe19bc2fb8e4b17720f3c5ff805f00922d8411b811d02ee38dc5f343cf9c92047608e83cf1c9630a21e7c11d182a2ffc02f8049046202042c186490c32392c1f88bff04620f3c08e8bd8879f2ae45b0411d97fe017c02482310102160432e85b70afe19bc2cf83cf023a0a445e18de3181d0476725805f02390f3e26b84df08b208c45ff8b611c96017c024852d0a5616b45e18bd7181e111c5578da71566059c25281ef03e60f3a2d6cbff00be0124118808117262eec2d682d51795))) (q (ReplayFast.packedGroup 6 0xfe161803f041a04bc03b8247088b125c29c41198522051c08c418982d6079c3368188879f0b441844011802233ca195c26d0c310a2622185a680230044672425d8cea0c0a109c28104f613aa008ccb319ae05b4110821303f2079c710808700c20134008813d0b09084e6598c85002204f4046806119ae088402682890b7a317410980e301e203ac64e8ca5013603841368de084270cac2a68cc5007a04c4109825d00ed084e60082128657111464e4289806a0f3c144882f19ae00440fb832a905f0fc407d8ca4865704f4110816d0656079a35dc1fd0d75155e06a81750aad20b625d853890430074180465389da14e231dc3f502b6380c06a45b18bea36fa2cec0b7031a007a144c0350022054466b8359051116561ba80b08513023409e816d009a087c03082888ab7014c0108c84835f05b46e5802f835e09b41584011805e004466b816d190a022c10f806103f200842ad402f805e32da109c2130a7115e61f38538805f004466b85790256038c045811d02da32740798c011a2e00bc6628573007e04bc03082bb0b3a14e40f985a28af304ac0b6821f193a024c2ca80230ace15a46f9858b0ca607a22a6c08b043e07d44104011802216c42bc8c5d01c6153401cc03900b5153610f854d190a1aec66245b18022134462e42e19a361104686402f82da087c0fa802f03ce17042d8882c802300441708579810e3212170c011196e317459482e10af2335a2d1c34700ed16366018c010a7115e60b6821f03ce17046f2807b07e203fc64e8ca501260352008ccd7002232dc0b6821f0b1a310c0fc81e70b8238846f28dd10af206bc13685a301f2312c2fbc145012a03522d1cc43081e311a2c6cb29190a07e40b6821f0b1a079a2c7c16507ca04e22c6ce210af23274642840f8052019a008c011025632da008c011196d0d660f9858f00ed004662e801105c307cc01a8077025e09766008c030b45061e30c8db10bed004666b816d009a087c030863b03ce17046b58e210b1a16c46e885c9035e08e427f8c9d012620bc68d8011039a3312008c02f0022061c0c480b1081e0974170842106b236ba417c4b31a3920b612f81868a4314841e8482182d600940f38d6900a51aee015816b00ce36440f3467585b20b5c2754671829217d2337c50b0a8919b62d885c08ccb088432ec0870056080c1ae46579ba21862329c299015d17660f48d6b0bb1167610f859c8afb08a42be435d80ba37a20dac05d03690d6e1ad835c8c9300dc02d423d844208f2003c04f000d09c611482708c8b017470c463f827e390231ec05d1c9918ee1138dce80af012402b40538092014a02cc04900b1015602480548233017c08c41af809a06ba035c05d00d501b602e806c83cf01840f3411b80be046a185c04f0615019e02e8066865f018c1974309809e0c22186c04f061906ce02681b281ab012c06a40d78096035a196c063065901a602e806883d301840f4433180c60cc2303c6650c0d18de33286368ba719942e9462d8cca18b22fec6710bf9154e32e85528c4b197431d45b18cba16c22c6c65d0b1917d63368e388bbb19b42fa459b8bba166a311c6250c45185e31286168c17189430546018c4a180231cc6530c8918ce32986388bff194c2ff45f38ca617ca317c6530c5d133633a84cc8c3719d431f45e38cea18ca2edc5db0bc5178630d863c8b5719242d5454f8cde153a2d7c66f0bc1156633785ae899b195c26640118ab200422abc5570021154e2a980108a9f153c0084597811201242cb42ad8522051c11482ac8c3301345e745f7812a012c6e6417b8a0a05ea2f4c4ed1abd10ce277843284d313cc13445498a5615222a2c52b0a89151e2958546870b13c41c243d78a5a0f5a218c4ef086110e62778438886b13bc21a443789de10da1c5c4f107150e1e2788386870713c41c1438989e20e22133c4f304cd09ae279826a8a4713b4291452789da149a23cc50308f1173601d8d5c8b8b047458b45c3823a2c4a2dec11d161d16ee08e8b088b73047457e45b7823a2c122d6c11d1635168e1a385388b3b16f40f34445827a0b0422245979c36014a07cc0f91b69111604580f11c3611122cac08b0889164e07f80e08b1f0fac09a457d80c20a440f485c50c3615e4138800300cd156e70081e68a9b07e40fa8c7884e301840a3829104e20462195c09500960caa268c0e307e300d402d432b9b6e1702144c5bf03cd09c60f485c30b4508de66b823184e23292103c08109c6135c41080810a560ae406d84d709c6156c14340d98cda1672040cc0317f2036426b8da5046202042c7852d023e004c270854c81032fe406c823101b6018c0408177037e0fc410383f117ca2e2c0a5804b011a0afc6ea8d9e840f018c6d28ddd0b25020606c84e309ae36941428231058e036c04081cd1b4a04542a882070b6e14c4268852d09c6137c297811f0032027409d826700ea06ac1a2843081a7017404382030056019a040c2cb1b4a138c26b828900c604542a88237065636942cb8e530b2614b408f808f013a02045c28b83166e09c40b4802f035e00446ac85ba810314b408f809d0296394c6d2859701a6023415f80811b3e15f40f9866d03da16940ac80e5167607d459f40d38b2e2ef45a08ba51c4a05a46d980d28b2736945a88b5b16aa050404682bf1b3e07cc0fa81ed16b1) (q (ReplayFast.packedGroup 6 0x1984308832b0dfa16142fe84ef0522018c02e833d05ba14e42c1c05f00c6138429683890b050cae2be86610c2217f414885a30de2249419586ed05c61ba2195c0630afa1984308805f052217f42d186f104e21be41d086690c460f74195869700ea1762492c0630afa198430882910bfa168c37883a10c821814030892506ed168e14a871100be018c02e85a307a61be41ed838905ba0bd419c86ec8afb1ba414a871109ea15f437e83ab0a35265e06e851307350a1628982848d9b0914260438786be0e1a357c19f04d515f614a871109ea1ba42be851a8d0713942198431008e0b5c17f457d85220e741d286f107c2154e1af8384852315f414886f90156032405e86f10d060ea4499429180c6017435785530e1a1254148849709321c0432386ed0d2e180455a46af932e1bf436683d90a5a0a64357870b89e614e22a9c2950e22018c030870b094a123c320864d096a11a42a94ab5867a0a8417486af01921bc2559c70b091f129424749978156265c37883a100c6018455986610c0a19041bc8925898e2492559c2950e22265c37883a11afd2ac630d85fa9407187c1fb4997819215f21e9c3ed07a5168e02f806306aa0d842d1493380be018c13883571af6184a492c4910e15240612282cc905f055c1fd46bb818e0e22336c4150826007a31ac3a106f202ac2ecc13b0b8305441fd45bf86c20f5a2d1c3d50df10d661ac85388b270324134458f817e0e122c6c6470c020cea2c2c05f00c60f641f085838df2155613886f0852b155414a852b0a7213cc2bec6af05321b322aac05f00c601741f483df07d61bc437c86ed04e218542ff833a86b312641ac4295852a15522adc06300ba0cea2aac3ff0aa71c0424e835887ff1c2c147c06300c20a3a14ac06300ba191c300829507fb127c1acc69706570a6c36643078cc6190a170c23f058d0a5619d86ec8523018c03084950e021c2c147c40909210a2606483848503092c155829484f7099c021826484e30d5c1ea42318c6a112a116c1590512019a114c4430bcd07fe16a8319035f0c2c02bc59f00ad03661f2813a81630d9c1eb408f893e0d2203cc0670512056a017c38d07ad00461b383d907ad002e672800b0022335c01780790112020c65b8cb3011e04ac642408f823a038c642866d058605941a782b5048e151410884cf1aad01e606c802f00163174071805b006a07fa017c02f011e335c113804d00c2002c07180790162026c0708d19196e09b40a18de082db0ff429c40b1816232da0a3c02100d102c60758ca480f332740788cb6805f32cc0088cd7005e02c403c81af056901e666b8cfd02da01340a380788163089c0b682c3016107a620d84ea835f0b0c158850d0a8902c60588cfc830f0f9c2788538805f19b4161832b005d023e0478c5c82930fa429c408f8022002c66b81c9044e134404740d999ae002c00880d91652317206ccc5d1966038c33682c302ca0ffc1f8813881630a442ec80d8811f321435d8cc480f30184114827080173394659800b011e020c6428079007a002c0478089023a00440958b950262079c29c40798016023c66b801100f2022465b8c9d00fa0b0c0d78567004601640498589023a061c0588ca5180234341b882b106260a0413d8d0300820d1433a82fe80f3002c047807900fa335c64e8093004633f40b6804d052207a42e0856b1ba2154c02c8555060e3432082c12f0a71023e659800b19ae00440478149045a31740ff8037058604140e48165039e04b40c3823101360ac413d828d04ca03342c0823786be0e0a118c07d190a3314655802b03fa06242c0841f195108b60a4803d026216340f3c2110b4505260a48c5d03ce07fe6428085196d079e16181ff01fe163a0a4cc5d029201f40e7803502da08b42e0835903cd08b66e882e10aa905260c382c3056a329415882810a89023e0058cd7011e08b411b81490462310c0428c50846300dc1184237811e335c0058c5d007a33f4118c16d00fa0a440f485c11ba218642c28230845b023c0088cd7001604ac62e807d020a07240e7822d191a332c694802b03fa062420f85811a4908b60b6829103d217046e8822d0c3209b407c4149991a021465e408f8cda335a01fc24d04c9002e6728cd70022023c0058cb3046e052409e8cbf007e089c161855a807f08dc0a4811d051e160c6668c2f007d0a3e09e82271c62159c0d782c3196d08de0b68227046e0a3c0f4455b835e159c2ad400b801632ca2a6ce1700d108de1138061009a16fa005c08f001633f2047ccd70022023c6598c5d046e15342be8583827a052465f457d996e089c030804d1b7a00ba2a6c1ff1b563212017c22702da01840268df51ba200ba195c1491a3107fe652818785860ac41368186811f32cc66b816d0022023c11b8c6703fe15f211bc2270d760724662422d846e1862047ccd7044e05b4030804d011e15341168c6704e30a442c1422d990a335c67e803502da09c41168093194a161464e408f99ae05b40478c67188609c4049812b188d023e66b822702da20bc646829104e208b40f4808f18ea17042c98dd1065520be66b812b0cdb33f40b68271012632722c2c0fb00b515360a3813d19790ab625e85388233020c010805281b30aec156826d01f208da005c00b0ace014c001800504e1002e148822901b237cc08c800b03d1) (ReplayFast.packedGroup 6 0x18c02e806107aa163424845fb847e37fa1eac4090d950cf619e849d093617ea19ec33d0dd6127c1508694867b0cf41ea8601092e185e150869a8c030f542fdc2a10d190f5624c849f0ddd0cf619e82a107aa127c37243d58d160cf6150846b0a6e0cf424f8699051e102432186470c82198c31686170c4619345ce8421053a1a3c16e868907aa1a742fd839d07821a4c1fd84b902a208cc16645fb8a6e1ba21eac05f00c6146428e84c5073a0f541c183670d210cf614c86c28673180419e86b30d4a0ce434285fb0d4e126c35686b108d633122fdc06300ba0cec2fd861b197e1ac219cc6a500c6017424e849f0d5a1ac419c86a6998b0a3c2048643040218b42114cbf867a1acc031806116fa123c14885090d712e0e5c180f8867b018c02e833c8c03018c02e8cbf0d660cf624b84950d621a9c356828f0c8e1804662833c997f332c65f86a7093e3392665cccb0d5a1274672c685199b0a6c3504ccb88d61a92662c2e50d4932fe2ad86010caa12e265ec3070a35001e2738454800b00140034cb785320a5c3964cab88d2118c4d64ca985d22c32652c3e107092b36235846508de2b32534cca114d2128c5374ca1895212945314a6788ba11ac2348a669637297c58d8a5895e300845784c9d82060fc264cc4eb0cea323620c801e95e3020c578805298070f946014c7f8a1e113a63ec16f0375178e203870d0952178a5d4c4f7080e2ea428c4c7987d604ea63ac3e7071131c624d84ef07c70f8c6b24c6d86ae0dda26ac4d5099e0e6a628c13f18a108b6042822c98d301740318c7c98cf08942fa4c51811a2bba625cd211a3212246744c47827e310e04880d49883053406a4c3d87d22fca61ac31f184130ce0428068888b0f8c2224c3189ca0e22035c20300d530be2088430985b199c28e444989521122614c4a905522c7a613c0db0a71307e2748c1d89ba0e6a18dc315063631a260ccb0115c90c8660c8d2d064234ba60cc31d063e34ca60bc31306320c5c6984b318a262cc260ac3430a713026638830f18d9300e24c8538980313bc5ffc49b1a952fe61f3823697ef0f9c5f9c35f07112fbe208843297db13cc6a54457825a20b2229c45709b2114a5f3c0211b352f9641682ad03b12f865d4851c865b13d429f41af85aa0cb2007c3db0a7100160078005035d2f7e280852285db009c02a82ed0b5e15a25eec40708412f6e12182cc97b30f743854bd7815a0df25eac0e518912f4e5e980eb01e2325a5e9cc9901ce32825e8c5050a452f3e28385228af3125c2bc4bcd87be14e25e5c49d034a168e2d1826494072e4c5014007800e06c25e4c4e509d206025e1c3df02752ef6168830f06112eee1f4838281630f740584bb9826e03645d6c09d023d2ea6330862b084114262848544974b13dc28b4ba186be2e7e28984ea899313241304b9d85ce2e662048420972f143415785468cf70b94236842087a30fb41e884c7098a122c6d4853e87a30fb433d83d0972b13d428b4b93873e11ac5c5c2e706552e2632684b8970f14dc5c2c137026a00f403b4b838a260e4234bc4090d2e122a5bfc251017609a21e8c3ed07a12df6251840d09152dee24f807504312de6055826a96ef0b1c5bac233096d2dce6858c65062634525b8cc5319a60c4c66a4b6d999e335c2448cde96d718b43274b69832e09aa5b2cceb191207e467b4b63840631fa5b0c0ab06f12d7e2828d8096bb140c2914b5b877615f25acc16305992d5e305837696ab125429c4b5187c20ed42a94b4d855617525a3c40908452d16273826896870e8c5a0c35706f12cfe29b81368cd713e433545258a4a09d2335c2750a361496292866a967b07241664b3b8c160de259bc15d05912cd630386788c1f14141df860e966303741af839482fb05f40bf84ea96570b541868bc706612c9616a844706192c8e1048076963f13ec2a04b1d88da11a45324b1b88c6119c22f8a5c8ce719cc32f4b1788d2109c589cd470a312c3e1f283b505130d7c1444b0d88121092584c30709192c1625b8b018abe199a57ec843053a2422394c29d0e512be61e6832c95ef010c0664af389120cba578ce1700cd1656018859495df012c6dc4aed882e14442754ab9887a0c2a11ccde7047119ee30b867b0c2a18e4252848b098614fa55bc21100ed15961558564956b0fac03a813a95670a744304ab190c20a843f3492585421f6a388c16307c2100a387c15107f11c3620384228bc7112c2f186288e030fe437ec6230cf51be61f284028de308fc16646ed832e09922c2c0bd04cd030e061826687fb0f8429c435987c20e0a14ac4a50a810a462c283590df20a4437e82950e220fb41ce806300be0f4c3088a0285230a441dd870e86b30f7c29682910e1e13b41fe83590e190ff61ef852d05221c3c27685390de2156c1fe86ec8de30a54388806300c217ec30d8ab28dd30e0c26d860e86730b9419c4697884217663168642860b14b429c42fd85fa005c182433986722ac414745a389ce10da2c2c2910e1e15f6282860e8aab0fb41fc43ff87b60d841c24291852219842be429185221c0432083fe865718143158421098e0dda148c2910afa1984308832b0dfa16142d186ed0aaa19042ec858389de14e22aac05f00c614b42c186f905ea15522d1c57d0cc219042d185d9852a1c440318061092a2acc38645a38afa)))) (q (q (ReplayFast.packedGroup 6 0x143c228467b881219ea75cc46910153ade1018af09d433a8446e4eb583b200e40e94eb388c22b7a758c2a11011393e72f85168c4f393c3134eaf9d360992756c4a5160a2e52517c2e9145d34863158d209d5705844804b618c0a2d82517c2e7145d28a617482e7145107ee22e84a303f53aa62538dac9d4f0ebc3974ea582ba2402751c4a508d635d2750c46b11113a7e28784eb191b105c6464e3d85ba38f2616c4a5185919ce27a8672840308042114e9d873a154a74dc18d033a007a6c6c5131b1932a61748dd719513a661b48aec9d2f0a7441f4c2d88d207ea562c5dd0ae108063178c2c83f70804326862b0c822d1c0fd8e2c957f2afc28e4ac18a2e2afe6a38b468f9b0a7c3e6462985ca21fa290c5210c5101c60388c7894072afc5608ac48c5b0e7c50146218c5a188274ac3b70aa51c0638085428dcb03241334201881212dc0fb82010dca38b2727c29d1c9d109616e84248c4f189c4394e2d88121232313c2a10ff1166e1fd859b0c4d37ce2358b931a4137b66f68e2c88f30edc23c4deb9be60a746f54df39be621b2716ce2d10c537b614e8dec9d2704d409b8e91807a03326a0cd410a353a3e1d68a3e9d1b0e9c43f4e8b86d2354a744c19f08693a1e5808b949d0b0da42754e83894a38ea2f3c58b0bcd3a0614f88029cff03140d482689cfb0b8c1cf8e7b9aee31b232ac6230ca939e602081389cef12946af4e7589ba148a739c4830a452b062518ac09ce338dc5808ba4968702b45a14e6f882210d2304c4951ba917fe24a843886ef0d5c194839f05c60ddc19b85ff0c1139b61718c6c9cd7129425a4e69802a007417f4e6785e210da70fce670f0d386e1d083a507521dfa584cb090a31377e70f8e1a9bbb37746ef88669ccf0e8c1d38a549ccb2a5c1d58a40927724ec1cf891e9cc712942ea4e6181f20e4a3cfc79f13d5249e27b88d48d271a4c44488c1073e22a2349c9270d260eac43d492790fe0e9444f479f8756272a3ccc927074a245a3c3c79f0f0e0e7c3cc4e5f89ea13e427b89489cbb10540c784369cb70eac3974e599bf204e272bc40d0946123272ac29f0f55394e237846511a539461f48e389c9f1f0414f88729c9b11bc4414e4b91ae11bc4424e49882a06025aac4ef16a90f4619483d09c8711bc28e4e418aba2e52712c0bf1c4938fe28881b9082211dc2284e3d86aa0e0a71dcb0515c938e61af83b7070538de254846309692d7623e8b5c8bd311f42f44da386ae368a71ac1c308a5386e70d88748833144420c84ea9c5b0a843f44237873a08da715cd470a2d11ce24a841108e610c2714c04700860e226b8cd7117292c4e5898b989bbf0a7c3da4da99bbe36a47114b9d85ce2e745abcb570c6138960ae813a94570ba41738a2a9c3f0a7470f4e23895a13ec29f4e2185d20caa70fc2a10ff5386e14f87c29c33386414e82a10ff938663e2829f10ed385628284ea9c13133c269844e9baf375c3184d55880e13dc6aa4e03849213fc2664e01848a0b1a6fec511050d37de1df85289be70a843f94ded853e1ec26f5c29f0f7537a628980dd0729378e2368b9c8a0f141c6c04ddb9bb61f126f0c5010a89373e27b8dce9bbf1034256848a9bbb0a7415087ec9bb30bfc21b4dd78c160df26eac41108e610ca6e7c45f0a3137360cd82169b9738346194b8397060e626dfc52b0a1613aa6dec50f08b136e6234846d110d359e4588d67110936de6db8a4d07621e726dbc3ab075e1e026d9cdb30d211aee1f382f70d7536ce14e829912a136c614c89728d1f05843474daf8532269265fc299197d36ae00d80170199369e14b88529b4b0d5c03a8da3874218d428e4d9d852e21625dcc855052e21aa5d4cba905322ee26cbc29d1b2b0a644ab499f8532267a50bc29d142d364612482609af7060c58e4d6f853a27b26b5c0ad16dd35a6120821c9ac70fac3294d5f89fa0aa42a04d5989f2146231ac3eb0cc219a430286230c6905fe0bf8171086532f627b8cbd16f934ce1d083a514a12e962318ba494a70e841d28a529a63139426c83909a5f11bc28b4d2d8952118c6ca44cb89960de2694c6610a3130be330851c88eb11d46174d258c82348632684b49a3313ec254853e99fb33f45534d1785ce221267ec4a91541299625284ad14c92afe25284ad157d33ce25284ad154533a625284ad11a133961b584ea8bbf0d5c13885df06ed332e173832b0cc1331602383028ac315841be4cbf853a258a650c3a106f930ce7088870982f02b43af4bb9853a25525d4c851052e219a5d0c3fb1ade1472598c4a3154919ce339851a892710342568492963b08fc10e4a6b994229aa381c47708651bbe2528d948dd70be40d3c1a7086d1ba62548b1e8dcb176421146b1873e0e8452f469d89ea352234dc6610a2d1a662528b4c8d2b13d427c88488d270e7c1d088888d23218c14b884c8d1f0f945dc456589fa159203cc08500f116760ce859c8c77050c31d435d810e0d722f1c45d0bc51a3622f8ba8889313ec224468b811237aa344c3b9166108f6045823c80d700ac0354321982e0c821e8c4a507a1198e2788ba08c8f117c58e464580421912321c029186518f622e870c8c37020c31e4601817a361a2c6c29d05321b0219ec339067a0a6436743d587aa1a62248c2a10d150f5624e8702867b0a64150833d093a1a1a19ec299067a) (q (ReplayFast.packedGroup 6 0xbd41c1465d8d06007a0f2c0490116087c0f242bf857e088c32e400f89e214b4007432d87da0cb277fc3e91dfd3cc601a80768a430d5c20482e908420ca429046519bc60e9471545b596a20f841da8045070515662da8dd10ab2172c3284f2f87d20e22796ca1f12ba0aac4834f2b8372074a794c2e508413c9e242852896032c0425c4f25804a0152791c04f0be937be09f80eb1bdd3c860fc821f04690c2e16a830a9e3f008402a4f1980263c6278ec7c11e370a643f14f1980360c022bdc5db0af53c5e01b80cc8e07104438142778096013413b4f1587e20742789c499042d3c4611984b8822303740884f0f85321f52786c04703553c2e22d8bd09ceb067c73a82649e133b4400f80b504cd115620b8454966b03246c3453f89ee12b429f4543966a150a783c52d07be194a782c4e909ba0e5238fcf050e460e8438f481b902a206c1d187269e0b0ebc1d488129e070b945b5c4b516d610826eccdd905293c0624d835296ef12a45bb4eff9a720e0a77ec2a3035a0a0a77dc19f007d37661518dd896ef117431e86e90c560a8c3268b768dd31ba4149863c9ddf2d742418bcf1bbf34dc0e9462f881218bc31c8ddf084538ee2528eef059608cc71d4d2584860b2a5ecc52d17b1122e692848a9df30a743494ef78c561814213825f06f5391e0248e468237008c04980890236089c02a4ec185aa0c22742c093027a046a73ec3f502861a2a6fcc19b03a1163e1f4858e9bdf02240ac86fb00a90b0e16181d896eb157c5ba4b019602146262dcc53088e316a386c62b0c821c346efce2d0306077410b44c18932090c2604dd984660b1a618c49d186210da6eac17d03e1178e27d85e2988f03946234cc78a0a331a047c075011d37062958b548dd7127c375406b810e01aa207c085081d064e24e81929af3111c5928def036534ce07e8eea998f0eec293484391e60a644214ca7980a14e2643c04505fd2a466998a3b07562a42639cc9f18be039c6534c6f87da35e2332ccf5198e321c3328cd8800b12542408005033e3b62635c32118d631bc6394ce581be0e5a670c0df050d1b361e681ae8d07387c672428587920e62002c34d0009081e24084950d99001624a8481000a06f612084c0834310e4219841305fd063e02d80db1d79001624a8481098212540028dd50392036c10383e90b0506066e08080800b12542408245000a060421c8431037a37620c0c00503da081c17d82f3048a387c15a818105e60bec70f801f01be0a120c0c415031e06dc0c04005892a13bc34181c901b63af4341818f0342081c1f48481092a001421884e508260e2405c801e800b1a0c12281bd0392063c0d081ed040e12041798ce1000a0e74732400580ee0fa46ef837f0009377e03b8dc982ca04ea670c65b040d1a0e1038481092a10e421982fb1bf2139420a81bb0d06218e02d81d68d070fa405f8385027617340eb42279b9215a2103c481092a081c26040d982c20362103c683092a13bc11381bd040e3af2113c68309021254277843309be3af2002cd1f1a1e339c6438c5f19b20c642208083044e0012341c4950d0612042604683892a12043418245125e3b0470c8ddf10c60a7c670492f8d260a744fa47998f3224ba54ac2fb1529064e20a8193086505fe0bf81f09bb3139c26c8ece9b8704ec09b809d15ed289e02280cc929f253c5134cc3882a330a4abc36905b5218e431829912b2255c1f68e7c9b13144c7424c4f83e2086a5eac15f0786100a53bc3af14ed1eb614b87ac97a72f4c6278bd5188916e66e185b899c335fc32f8d3d19c20a9c14c8d890f720fb43db4ce1853a1eb2661c4951bb12d8e6708b6319853bd615482a70f8d3bce2dc8dc301013bc670785389ddf0a8c2ea4eed852e1f9a0b8c17103dd3bae05180e09c1f383c09b4edd9dba25b41d289889dbb0e8476e4ee985420a643ed4ee785360a643e24dd9802a00746ec4ee584860872745c2ab12d11e663cc83ab12c92e7e2778b9f09de33947454edb9db620c24a7c9c7054a253a771c39d07313b8608f8134973f09345cf4c6f862231ba4b2c913122e0e8448f452589ea14946bf490d85360a7c4b248f791ee243276fc2a711c93b761d589689db72b9c0f089c699cb144c6724ed98866139c1324ed78866139c209841504d23b5605b801e9da7200c1d087fe9da3093c128801e952b0bcc54a4e1f84a6387a1c7c80d10360e7c40a438d871e0e342754e8f86ce3b0270fc255003d35066a0877b075e28d26a0c3a907421dfa5bfc4f51a812a560648b7e921b258c155890c8f0f387c3c38e8f15293b3e15a82829c0b38140404ecd92ca0a6443b4b7f96fe09a4127801e9d97048c051810c9d9303241354ec78a260dac12a84ea9ccb0fa469c801f01720e12556caad158f3b1c7324997817a09aa49dc997079124be49d892e941b0e8447449f58f3e27644fa839f14191e7e3cf83a50742273a556ca75155a0e7c5634ec7874a0e8452b4ec5808a0bfc066824d0ce923de15482a711ed3b0e1f28652813f027c05084ea811f0fac0474ec187be0f5a73ec95112ae254c73e895490d70a9c374486390d6218c434886510ce3afe1f68e7c924f146457289269d7b0f9429c4d75894a35d23cac733076221ea38ec795074a0ea438e47958ffe0ec438f47838f2a0e941d487828f2b28ec1d887949d77) (ReplayFast.packedGroup 6 0x2f1c7604d8b89d20d8c1b28e9b0b2535f61748dd718e916ce23084071e510eb62d983ad1d1a227a2d9c72f0e6e0e7c39943ad875a0e8c43d406b80d6379c2d94d799dbe25e26b3c3a11681062e0c58199003d0d661af83589ab736e47504a77875229da6a5ca15052e26c2696ca15053a232268bcef51ed530fe1d588369867139c26e817708a122d614c88b48af313c42bc4bd9890a06f208dc13d02352e8609f8e269727021c79045c7827e171a0f2c06103c9236e24f8bd8889f143c22748d983e63cb246bc0831e3d233e1218f1288ab143c22a48c789323b922dfc3db0b7d16d61af85b4917b120c73a48b19ada3b12388c499189d0f0e1e18710914b08bc6bc4897813a3b2a0ffc08b03fd10661298418910b010c6be463b8bde15bc0294239807616041a28dfb03360c0417e82d70b1d03b6076863a80cf021c11c806690b70c447b347bf818e02e4646473d85d20e8479945f185822e822e2c52d1799047608e8c3288cb12640a4411d823a1cf4442411d8b8a235c42d88bd023a236472584650a5614b46b388da88cb047446c8d1708ca22c43df885b117a127c03a81491b462292232c0b11a2d0c161558d2c823b11942768d1707d6171446b885b117a22140bd88a5023a0b7444b88c7093614e423a852b0a5a233c46d88b109520fb461f411d8b8a235c27683eb060a17c4193811d1ab50c1642d88bd0c0a2e4c63688c71162126c1824d1790b617141a944658b8a235c23288848a0314046c0489785ba0b9c72888a490e314ac0a445c590b61efc24c8243117a221443888a509e22b5c45883e90cb605246b288db1b8e0fb41f885c490e321c45af88d890e31cf443888c708da2e2c61748718e7a1efc44b86611b1621c244bc5150e7a384444b8d4b1ce2345c46d4e118c0a0b8c6368e8f1161352e3df84990e7a38444528b8b118e13bc73888db0a56352a738c53b000938463df84f11e9d1cf642d88bd07560eb439e88d89ab7356c3df4d1788ce1424467400f892e003a39ec60f0e7931fe24f8148960b2c1428c4ae981c636aa438c703119d216e43883b5114a216c463866f11b62ba4438839d1c2223645ca8d170cc1216e33788db10b6235c70888d910e20e7473888cf082211dc63f4ae990b638445744d179a2e0caa708c3bb10e111962328b5d119d21c670888711cdb0f9479f4d99895236626e6c3e5077a3cea574ce4b11b12b9e1d28e6c90b7216c14b8eab10e12b8e2428cc68f7f1efc14d885a95bf127411f8dcc95b72b6c56f84ad15c52b6e25284a915b52b865708ae909462b9a5f3c05d0092020c5f3455982d2080c043802b0ab134862528d21173139862548b6a9b570dfc6d544039cc2100a3d8c2990f613e76022837f1ada03327cdc47f1f2d3e662418bce9f2f12542194f95996a328c0758c529f2706ec0e84f91830635527c7c2af18e52e7e1268b9e8fcb0a643f24f8d849619622bdc02d05d615ec0344df79bee1d427c5c3af1afd095e0bc82569f1311ac2348a749f0f04fc0ad411b81e2046a6d5c0451b560c0a43cc87905d221ea149c293173118362528e2c87670fd4184860d07653e1615885469f070a9415589da9f030c4c759c0571d812b5e24c800e959b19b40d28f76941f283c14e88c28c8f191c5668ad708da119c5654ad7959a2b5c20e8acd1d653dfe0848648970f12645c344c98c56173c26484229ad312640cc8d689efb3b441344b45968a10d263ac2e908410bde17b8c749ef700fc0218d86889f105c2274379898a0de24cfc99f116d381e0cb803e992f127c10e4c73849a00fc70382c6989325ac14b89cc988b31cc6228c9701e63122622c0ef01d231125b5c45d080e2daa1c1c35f07053de6251846509693dde24e84369eeb0b740474f738536215258dc29913552bce1778f2e8e0712740cd870294cf0b4c57946479636191c5338a7095730c6455c4f71811203d402a4e35839e38d2766c1030b0135061068dfa970f125c5c347878f0e1e466a08e1b07620eac3c84ab39d9a0a5c5594f6f85322552547c3a9075e2a3a3fdc7fb052e1f927b6c49904823d2a796ccb705360a7c42549bd9e5a26f415289489ed7251450c82a513693bd677a89050556256a77ac2a9054e23ba4a7cf2d05520a9c47847cf8f9e1f243e882ab0ff91f3e77a87cf054a1f9a47bc8f7129d171e04485c69ed30a5c3eb481b8e3e206a65bc29d05420a643e8474f996e1d3c14e872a9ecf0b4455c4f6588020f223bdc375061e1dea76fc2a91dbd149e28285269ec7274c14b89709ec314540024f5f837207627aec4f505293d6e1f28d648a4f0edc2934f59893e352a7abc2af058d001e26e8006884b0d5426384251e5d10c624d84309eab065c4cb4f538932194a715ce2b17313d4623686509e9f01d424f82431b8e352a7a6c15d017e2ad22c1c49d0b05069e24e82fb034d3d2e0cb82169e0711ac7814e1785d22e6230dce170c353d2627784ed0372121a7a3c459090d3d1631584268c1b17943064f4380b2167e2cf8ec09e830e941d4872e9e7f05842014abb844206c2358c4f309da13c434984ef071e061454e86b115753cf61d283b108da1e4a79dc15f08052c2620684a308c62c2279cc4a309693cde119862e829313c40a44f35855e0b82799c32b0d35208600a88209c63022c718468383361274219438387ce))) (q (q (ReplayFast.packedGroup 6 0xd9246dcb950cd2188c5878d9312d9202606483e914ba25bc1558553073a2dfc2528a5a8347058c06483e90ffe13e4337897914c229cc14d880f03460b7433c8b168fff058c472829b05320fa43e5883701923a741f480c903460b74337892112323e8c5ca86610c561e662138679830609aa0b1c1631faa058c3378db30cf20a644458881110e20dc6ad82ab0f321f4e377811c8f330e7473686928cf3058c3d88db30cde25bc4b488e512f23ea427e8ae50cc23f9c34d832b1eea259a13ac4a51e6d058e0b1827512ee0a5c14d89d9101a1e647cf86788f333eec7aa87868cf30a6c406866f14ea247c15584fd14e2297c51f88db145e29b41958677052909d613a845b1f5235e414d8f8b1d72201213ac16304ea0a5c14d8679073a1e6473687871eaa2b0c3ff4799802227d233cc29b0cf21e643e98913147a0aac3778a3a8fa713d414d852d09e61a6c3e9880910163d64516480985562e54330832b053614b427986ef14563d6440447d38a5a3e9c488479994ba246415586ef14b519e63378a6114e629044078f6b11b628c213ac66f12de25a413a80111db909d647284f912f225d45ca869b0cc2259c3158973185a3f4c3e941639892058c3238fa91d963ccc15582750cf228fc5388a4b06ae0a6c4068e2116d22d8433b46798556092c14d84fd08b6146c32f8d3d0ba23e0c1398469035a202c00386ec8ba7244c1d4874684eb0e74736878702ba02f44cb8b3d0225058e624866f02c629d4538891f12ee13f4155829b0496203471086770cf21e642e982749c4313f414a8a6c8f3328fc52f832b05ba023c59b4163989219bc76f86610cbe34f47c18f05054638843cc816307523a2c520416385463fa41558edd02c61d423ccc9130f320ea40b187469c433e247f182ab05362904407832b1c420b740478a309fc725a44ba89790656388416e8967011e1f4c61689729e0b19bc76f865f0ba231247f18fe509f23f9c125827584ea033c1ce8e6d0f0e3c142c24fe9873a1e2455680bd1e593f9e1ce8e6d1db93f961ce8e6d0f313f8e624866f1dbe197c69e8f830cc23e2427c8fe305363f945198801065608fc0cb8c9714513f967f28a410ffe31bc11f881914693f96302835716823e34055840916d220227f1c97512f23e8614a89729f13244c472891106560a6c16e808f0f953e0e3378a6114ba25bc48c84f505560a5452d4c499af23122799cfa312313b2e3378a611f1229ca624cecb18913cb61f2815f026a36840874ecb9e7e3d547654edf8a322b9427c89209d973ccc76583a91f8d3b2e765876698933cfc7998b6901563f1c28e86610c0a2d046244911922624747b589109af33ea47d08f2c854b0a9447d82a51f062542152cd79054a3b7c49047b18f623eba7f0c29b10193c662328f3e9d970a5c3a84e5989e214ac1f480c91cf214e424b8e8f06be0e2478c811f1cb10d9616e8b1683470e24765836506c6068c0c8801e84f309e40e843ff87d20ffc1c283651fb13f7e14c872e9fb3047c09c438b87d20ffc1c2838b06ca0d8c08f8fd89fbb36d41cd4fbf85323efa0a9c22502a605546cf4fdb876e360a7ecce7106013ebe7d787d29f8f3f1c4bb4863890e218a7ebc58103ad3ea67d489769fab3ed44bb4bd587d22f527e9cf7517310f8e24f83e29fa3276414e88889f9f39e47b34fcd899e15127e5c183168d3f2624f8d649f8f0a5c4ec4b7b83ba08cc5bd4fc583063eaa7b5c4691ed53f0e05e8ab49f83131c63a4fbf85421f4a7dec49f0ca52d5e174873d098613145ab842096eb199c5ba82ca9f770e74736469b9c421a6a7dccea50f0d3ede76e89769f6b0a644444fb3853a22023d8c29b0f613ec64ab801e9f5f0a844264fad8532221a7d5c23f192d3ea64b7846912e93e3e2868f8e9f4f3d643e54fa5893e01d410d4f378abe3cdc25b4fa1852e3e827d1c91d08d2247a7d0c9d708d227625ecc49917b11a5e19486969f3f116c7c5c197047e09ac0ed8b290599122e19484a3081a122a7b5ce21185d3d9e14c88809e9f25d414d880a9e7f3cfc14d82970fd13cfe3e9829f12a13cce79989689e5b3cb44b74f3b92d20a6c3ff4f33852e272a796c29713a13c8614c887c966f28fc5178a5e8cab195425a42af855e2cda76ac0c51da91576697846f0ab90bae16882ea9db3069424e8ed882c7058c1644f1f82ba0b32387c3af1f1619cc33482a30c461c3c1644ecb9d9609a2789c0c90b2613a47974ef58192164c27483849dcb00a411640d181a2053c3354b0588c62c12765c4e907113b1624e81489d43065c2c94b0589ee128c5824c9780ea325a03dc07b00a93a360648f2f09d2099a73cc4990e1539d6203845d084139c60228e7881870ee40618e4b89d213741c84e2783823d1a708c177042d1f5e14c87d69587347c1c74a939586294c549430386060bfc6f3c49b17dd371e2a282b89b470a644dc4d618a260e5c6b084e109d219726c4c3e1071519766c4865c86df14b4275836d86de0db400f43798c0a0de20fac5190cc2190458281f509192c2627b8b089b37121c0ed42279d0a089c0294d5f81ce2f9a338c05f0ce134fe0458049044a366a5d2cd3b1a7e357a183cba5060e395a68fc3a50742200a0ddc27d03752f0e32384871a3d2b86570813280a7008c04480f100a52b865e18da095b72b6c5704bc7835e) (ReplayFast.packedGroup 6 0xa5c4364965837e0a1a46dc9b908ce25d2218c06f034105fe0bf821a850b19bc14242f585ea10c2142c8db12ca0a1477d8e3f13b327642318e4c886b067c21a4a2985321d4246dca2908de118c1428e3f11b528a6514846712ca0a644ba4a2992ca368c71f828486db0db41eb49d991a2119c44349cd847e20623dec7bd053621624b9c2a105321f7a265c4cb12df1f0414d885c89970a8478d42618a36198430285cf0996098221ac45b086a2d142098415017525ae1d58a9292cb14540028284923f144c672491798be327c0788cb8922b354c2098b9e92270ee41c149118a96027a47dc88311b70a644b848d5853a274a440c56509c121f6437829912b91fd63fa829b12b9202e2a58ec6900b0a6c4ad453f852e26d21ecc79d07421e4a142c3d9050a0a7414b88571c0e0a7c3ee4285850a256c14c886d1c0e14fa2dac297053e1f7a212c29d11a90f662da846d08be0a147b1434f87b214e2142c425069e0a12401c01300ed0a16212880308b609144028eb504fa09fc142880986be0e6a142c515050920167528424900738042124801852e2142065c29f0fb502ee06580ba870b0fa427287bf070916d622d81b908a5155627a855486b316d41da830106b11ffe426846d10ad1fce445846d119911a6520846d153d11563d3846d0f11109628a86470a261094236851508b606e422a84691f520a646ad47d3853a275a373c6e70f330a7414b885c8e1f0a644d346e792c20a64439467991020a644b740bb8176007a339c8cd0b830a644da459d853a23122c9cd6f114110962c984251362381c14d8822884b164c21288c88b27164c2318d871c0e00fc2ce85c1103e0a6c65545c188b606e422a459388de14547b38fa88acb0a7414b88568a87215c14d87ba89c313844ad453f85361fca292ca13052a2862270c29910d911a61268d8708d2026c14344699d3600fa212c2991361100e47d829d106d0f861b48e9e871708cc580436180de0c020b1c1630186297c48f89770cde29d41b08a551f6a0e2c51f83e114962b5c7f043e1871628fc53684090192092c15584fd18de0fb414d86770a86203431584990292109427181830b250e2e12582ab0716292c29683df1cf23f821c5c4fd07da0d5c2a1840914d90d860b18eab06ab030c7e3428985ba08be1da835883470f841af8b51076a100a061c1a302c611a411780c3073a0a241d7835506c202fc2c7838b09c215e21b0c3e9075e0e742a980c91fbd0d5632d8750851325b41b0823b87d20a22061c5251afe197c69e856501860aac11d853f18de0d547908ad70f610d561558d7f0cbe34f4637824b0ba213d413981ad16fe19842df862b09ea292420484ad1f1a0d54523453f849635fc32f85d109ea0aac13981ad16fe19843158a51081212b47c68a4f06aa0d8614c887e86ab0d541f480c9084a0e240c182dd0b2638ac22d8006818714946bf865f1a7a25bc4b689730a7e030c1b087508a7f3ebc56b896b07da14fc260847b12e10d861f489731afe198431580c90b8225ac1b0838905ba19e458645c187da1c3a2b2c8e50aca2b5c14d87ca8acb245c27a89150aab0fb46c745258cde25e4530892114de13e4204851b0cc218ac7c687d3019219e4212422f88d2058c0d18fb902c6068c23486730b821554752822e84770aac6bf865f1a7a29346378a450a5a0f7c14d8fcf100908be1558b7f049614940678d7f0cd2188c32f8d3d0cc218141e48799045e0f7c1f587ff18de0fec519877d145203941be422f879215941558b7f1afe197c2e884f9049609cc1178525029a09dc69e82bb0962200c747880918de1df4373829b05320554400887d047612641218bf10e15202651a877f148603945b7480387920aac5bf824b0a4a033c6bf86690c4619841fd87ff89f2294420484ad1f1a293c1aa850f07291e661558a4d18de3a3c522455582c6068c23486730b82155471982a312da35fc32f8d3d18de1e622aac96d1afe19a431181510aaa1e622e0c4f90cde2ab452b851b0cd2188c2e089008ce711a40d181630cde2484472867305460a6c3e58d2502a225946bf86690c46245c2aa87fe8ce719bc4908965122e19cc1f687ff9d1e24523e9c299111511a60d18eab02c5068e0b18469034517ee0648d8b194911a679f8db31e32138c75041a3834611a43e985fb052e27d44e7856507da3a3c4e645fb82c619bc15985fa8fa7058c33782b3054a11a42fd8fb712da19cc1f687999d1e25aa2fdcdb307ca3cfc24c80810e1511a63378979052e276a0d1c8fb052e23920b1c163034625dc14d8299101a22241ffc0c916d10d9611f8f151639068e3ff81630cde068c6d987b106ca0a644458881110e356c234839d1cda0ffc43f80bf1d4d11a615587d286cb068c3d88db30ffe058c337897512f23ea41b282a308d20e741ff80bf0ea20ebc2fd896c87ff0e2c03a83fe88d30a8c57286690c46199c2af8975047e37fc4b683f70a7a12d21b2cae50cbe34f427c8fa08347058c1f487ff09f203240d1880906ca0a6c234839d1dea0e1c1c583ff03060b7403a8b17101511a6064846916d2202a234c2ab019211a45ca865f1a7a1e642df8b6910011e660648c6f161e2da4401436582c61ffc0d18809019213e44ba8fa906ca0e745ca88db0cc225ac31583611e5e0b743cc436581920fa477a83870306)) (q (ReplayFast.packedGroup 6 0x284c36e86df03e6001c28a80c30ce628542b184b509720fec0a18ea88d3314fc1ff8e070e06001c28a80c3185e001c3158b8b156e19ec7e989dc8a7f14943818007052e147433486230a7e001c70382970a3a19a431186610c560ffc2928acb000e2e64381851501863f4c3f54545852e2b2c5cc853f934220bc3ad45259c0e065c381850f0a2a19cc59f85250a7e297c14b8007156e263c47f85450d3227da29fc5150a7e297e1d280c28a7f14543aa83b10185149659f81970ce6381c381853f14be241450a84f91a76197c69e85090a49297e0038e07168a1c0c2878a5e968b198428b8b9509f21424487453f967e065c3398e070e06001c14b851d0cc2197c69e8b45135e23bc4d884f90a1214fa5a2ce070e06143c0038a5f94be2c3628a8b0c94bf001c55b898f1f0a297a59fc50f162f0d7c1da8390961b2e2c0614acb852e2694417875e8fef2b0c3fb829b12bd2b0e14f82970fc1292e23b8a4a956f263414b89f093d327a44c7869b130a0a5c4f3498f931e0a5c4f949e994be1a6c4f4829711ce29344c34a5f956e27dc52f88fe956f0a5c4c98a4d11d12ac628b86610c5638ac5c5867b0fd60a5c4ee453f9a2e149414a853e8ce711ec33949e993d2297c47e4a93832e1bb41278a8f83e23e92541cae504ea199a339c499048219ca3c5c0070f061e4c1d283b108123ca43c5497b874a0ec43cd47eb85ce0b944bd4435886a1faa4b5c51512d5037e126851103720a1c27980df1d323a6a53acfcb132d29c60ce804504d502ee12780bb05ee3b4252fc4f914bb145c52dc6670abe39aa33bc4a50c9a19dc6ec84b68a4b345c2924a439da2290a428c8a70532263a3ebc29b054221723dac7d70f6a0a6c42847d785421f5a52ac29d1089293e1f48134949b12945d24a439e12006475741a980ca0cfa0cac0c91e263cbc0d48194947f2b445658ad9145f12b45d24077841a01da516cd9d10dd2766516885692bb0a6414e895c844f0f3411349bd80de35a24a7c29d1145075670881d48feb253c4de45b58b6a1fd24d6ca9f07521e9a3d4caa507521ea21ecca8f07b1255612281db18fa076246ac29b12b11eae7738ab088d311a414d82990f55207e46a819d031a207a46dc4e907212356132826b018a3b42414ced504d1207e76a8ed104cd1ff64868eed0ff91fb63ee85428f8f1fb414f82970f8d1fb6471829b0f911eb665b88d90f5a1eba233c7ed0536255221ac29b12a5058e17489e8800f145422d800702c610d43238ed9000e10d4233881f08c63d3a40fc807053628ba233c007086a1454323816308b63b6421a800708de119c414829b11b510d621a8163050a145422d881f018510d60b1845b086a207e24a87d3833e3b5c7cb84e71cfd10d6236800708ce058c21a881f053626b221ac28508b606f67b681970482377a0b1c2850a2a116c0de8a3f02c610d434184df1d8910c61f48454837b001c142851508b610d451f81bd02c627640cd8431047e235423187d291ab001c46a4431893a10c251fc00708de119c0de88d10532236a0dec1bd086910c664b8431043910d621a87b0945f236c231897088ab37040024435800e119c181c9730f79001e003870308a906560ca8d38800f001c18182850a2a058c21a83030f6111561818a2e85eb104417a430388aa1c0c18148e5833e265a181c455000e0c0c21ac43510471abc6b982f3049e02ea181c46f0606132a3f9c845053223d222ac30308de11b43f98d4b060611bc23689b1060611bc236845b08a91fce181846d10450c0e0de83028ce719cc10e47bb87e20752339c3f103b50c0e339830314851d46482829711dd0c0e00387bb050a39645234007800e1c0c18187f31e750c0e3f98f3f147e001c0cf8a3f0fe6001c22d8e6f17de0b7424d8d6d06060a144cb826b1c3602ac1be860b0cd21d4414d8d3b0f951d464b688e51aa21d423f9ca4d0fe611bc4b0c961052e0a7c3f149618ff20a6c4b04a4d947e001c526819f08b639bc5f7849b1ada0c0e181801702c2206455b8b3f0022047a526ca3f0fe6001c0cf845b1e022fba525c19f1bcd2926154829486070c0c643804101b128fe3d887f308de132a3f9c0070ce71454284800488d320cc15087c688ab3e2c14c88c8800f19bc51f8455000e0a1428a8a3102c6116c23783a508d22a6a003c455147e116c3f98007032e28c4530846f15b212645244007850a14540b18a3108aa28fc142846f0ce6250c0cb8d3b0cbe1744142894309ea116c4d8824b055609cc0d6800704c929261208f6d043a0fc40bb81d48fe728fc7aa84548ce728fc22a845b08d3065c7b68c3304c911565258a4908d21fcc22a8673050a11b449084f9015a0ea428d82610cc2107c3028bd69493292c52484f5149628fc1428515146235fc3308605037a058c23787a511922a6c056829d04c228540c1823f192e2f5c1718a82949728fc14285151462292c526816308de34b2526ca3f037b116c24c81bc949708fc78f4a499e7a28ba523c2b91c0120164028d8490470a1428a80c308de208a51fc285057228fc14285150186290e2368d85050a1454061846d100b0a7c4024a3f850a1454061846f08da3804411c823053626c2519cdeb14630a1428a846d02c528be14287ff8a2a030a3c9c3b1074a1e4a3ddc46d0fba1eec14d87fe8fbb0a6415087dc945b) (ReplayFast.packedGroup 6 0x10d4277819b093a1c0c7ad87c90466295472f844b1d5a25222d1c00703ee0df4100851d0cd2188c333855f086a066c24e87030f9208cc25c874d105e24e221ac00703ee0df428e86610ffe0a74411420189c2080474b437d83ee0c1641a829911c508062048201030619cc54a41f7860a07dc561830503ee0df400384f90a2e197c69e85150b46030c21a87d3052e16ea21ac5a3032e030c21a830503ee0df400384f90a2e197c69e82b10c121f4434d8767192e0a5c1198b01137d1f465688ac918522b523b3ca8b151230a45464609954e298455045bb938626fc61489b6886b0c140fb85a30186065414b84348717152c6df430583ee1fdc1be81f7144213e428a85a30186286c1c58a130fa6288c182895e8717030c50d8197000e145c330862b1cea0b7474689f10d3627941c58c968b4707dc08e81f71c190df60fb837d0fed0ffe5508a790b6628ea1bec37d0482001c27c81f709c20ffc0618197192e0a5c21a8561931a26bc34d8982886b3a3416e89af0d1a26da1ffc37d03ee384a1bec1f706fa030c6e5437d83ee13845098a1b1f222a520fbc3ff000e16ec0fb837d0186158415880c30869158627c85170cce157c28a87d3033e065427c85a3149a158479c8aa48b47067c0ca84f90ac22aac5178aa286fb1eb40fb80070b760ffc27c82970e06066c28b86670c660a743cc844b10b107de00384f90b76145c333855f0cc20ffc30480c3032a0df400384f912c2119c2da840d09460c1c25b81f71d1e1f443f783571f190df60ca819f09f2145c333855f0cc2181424e876706fa168a46dc1951097067c1e48e4b04c91f4e24e819f032a13bc2858f5b0792236c132476793e63ce44f746098f5a001c27c85bb0a2e199c31983ff03361c0c27c86e7089621f22ddc3ff092a12043e983ff0f5a13860cd870315290ffe1ff84e110091526125884a886b0a5c14f85b5145e1f9a205c435052e0a7c3ea43ff800e102c69d86670abe13843b380c307fe19bc51f8a4d1e722b3a158c2b10a9115161e48bc287ff1d9c0cb80c309c2102c1ff82410cde182424c821d07e213cc69d86690c4619843158371000e325c17e89c905c616ec75e85448c1318245178a5893932a1c5178a808ecf1384205829d13b1102e1ff84e11102030c508800709f2145c32f8d3d081628642568d17163d102e0618a11032e13cc295840b142a09043b38c03192e0f7c50289d113c20ddc4fd440b997a204c4f08e8f0815254e27c8f510ffd219634d8f51139113861ff84f9000e145c330862b1bc61ffa1ffc3ff09c2119a3b3c52b1cf1138627083ff0186001c3b3886512a60a5c4c5495389f238ac4f182970fd5219651c8a2f14bd0ffe270800709f20ffc28b86610c563a3416e8b991009164e08b808089c31eb400384e10b261d9e27c85170cc218ac4f68b9905ba023c36fc9dd0cf6272a270c4e1000e159427c85170cd2188c330862b1732278c16e829d045e1ffc33d8731105e22422e7c6490626318a270c00709f2145c330862b09c2173c3b3876f0cf61da2270c0070dbe13e428b86610c5613840038c970ce608cc4f18b011429173e00385cf000e1b7c27c85170ce61ffc4e988650532254a4e9c6670abe1984315867b142a12d4252866f14311b7e27c85170cc218ac4e986df0ece1dbc3b485b30ee1274e27c85170cc218ac55b89d310263f4c5084ab7952a13860c18b4709c1274e7e98a148dbf13e428b86610c562adc36f89d2956f13e428b86670c6619843158ab713c22d1c0c1844b152a279a55bc4f90a2e199c31986610c562adc2e7c18306be13e428b86690c46199c2f986610b9e2b044e8886d1b2202ac7978b5105ba28141fd80f1064d2ade2258a950ffe16cc50a4a95848212643e44a6198522aa248ec91b123a2c1472b823303ba3d2a48cc48103791c3648d866f12321c3425689208ac309ac5e580ab05ba158252fc66f1481164e69d86610c5613e42c7c593053a163c43d4a4b853a39524f1cf751c5517fe24085fe931f0b7474648238c5620fc5cc867b05ba023c41c4195833e0652409cb0916f62c123e4c217043a34dc78a46df942219ec4f1444b881a2c242518b0503ba112c1198215035a3c5205dc4e901751b761d08b56832b2a540ca46518a62383a304c66f14c10d8e1b18af28ab308842ac4411804e3e021c7c411071d163e5cc867b1ea20b74047888c898b0a843e4440b865227ea16fc2df08161082208ced31a3e0eac40940c38a2a030c208839d1eaa2394300858509d2163c52f84668823030c00384110fee23943008997100a1f1c0c184f9158110467aa80c38a2a030c20884c5073a08ec40d8467053e0a6c1d08958898b030c00387f70dba119c3048efb007e361c402818301562d1c5608631098a2cea304c0c30f8e13e40618411000e1fdc36e84671e7e1944402819f149618241a946dd966a03246c587c71e5e13e416e8e2b10462012208c0c308222c3c29f4699853e0a5c38c453f8e3a0a7c292c52507520e943b345258ed60ec44e544118186001c3fb84110306067c55f88048823030c5878467000e00fc3e384f90a2e19843028525100a11dc2088e8906fb0b745bc837c8a4b00fc20e8b0c88cf119c14f8f688187145429283ff0f0e149470381970e0614fc34c8a050e0624143b78d510cd2188c333855f09f2))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c1ef8c6d13fd06960fb82a507c609a40d481f7034a08b40d481f704d2244c19380b109f2001c28c8661053a197c69e860506e6057c6388ab501560a244558e77114d0a261be8e7711160a2445b437d91660a24443437389f21464330829d0c0a14541b9837d115a1a4c7ba8c6c86fb13e414e837d10260e842e9437d917e369445943738a2a229c349853e864f06a419382a584d20a944a98804854b07dc32d846704d306a400381f709f2112c7aa8880845b09a41be822c84d30a940fb822d09f2001c28c86610c5629d440241a5834a030405a8acd05e2290a0d2c1a5093e09a41b984e71ccd0dce0d282691efa139c37542a583ee3d54116c7ad03520dcc1528007045a31c427c84030a3108b60d483eb06e608b42968582845b001c0fb81a9054a0dcc26289130e0608b2262c91313e6204c38189ee88071b9c52d8ab286e707dc0d4800709f20dcc201444b9eea2c4a116c4f90a32197c116881313fa3694503437389f21464330844b1102102458989e306e61962201c5190cc218ac32d8fd313d90a963d682a503520c9e28a8306854b001c0fb81a909f2196c1a880b1054a28144fd8da513d90a9628a89f513c50a261d28b40849f13bc7ad8004835306a46e681f6845b27cc4398a01045a28720d4c24f035207dc32d80cb88ce0e8420182970195093e0fb8f55035207dc32d824f0a2a3be2127c1a903ee196c3cf41a9835207dc12788e50549093e3d681a983ee3d540d4422d881a0d5c70141a9845a06a414e84f9000e168a116c22d03ee196c2dd422d83520a740fb865b1a76198431584f9000e08b412784f90d361592127c549112508b632d858e835307dc26288e50f5a131427c81f701c6001c32d84cd034a02f413484e7049e145c7bb86610cce19a416e85f30abe188c19386050bfa07cc003822d18da277c4fc828903521c42193c1a5017a09a4271849d09de2f32116c9eb13ba272c1fb83fb064e0cfc0a180210459133627c80070a2e197c26281f709c2112c304863306ae1334206870310f918ce6ca88688c13127427785c4851318cc14444e18cb61382262c1f70c12131415246098f5a13160fb80070c12038c27c85170cd2188c33086050bfa18ac0f984c510ca28144e889e10c670fec1fb82e3067e050c7728ca08c13196c0fb45fb82be3f0a152c007054a20122f8c3e50a2a115229fc53f113d174e381853f117516ee0cd8495090226f40d045a3852e1e6429f88548a9313e43ff8f51100114fe2f88b008a4b10242108e3d0999131636f89ec894f0aac377440391aa1fc21f1c8e50f590df647281f6854b13e428b86610c5629d205dc0bb04cd0a2636c86db13ae0fec25a83f70972050c2538dba83ef0a240fb878305120df43b981f7073a0a921bec28903ee0ea41be83b114750df60fb83b105120e7411d811d053a0a244ea42a58476384a144c2a5051207dc1be8749074a1d1a1bec2a5051207dc3a2839d04761ca2152c1f707620a242e981f7073a0a241d8823b08050a2614482a50a7e07da152c2a5051207dc1be839d04760a7c14e871686fb0a24152871b03ee0e74150823b0e590a9614481f7073a0ec41d782a5052e3a0414e85fb10990a960fb83b105121fa414d8950851313e40fb839d000e145414484f304760a9428c865f1a7a131429283e506fa127422a8f5b0a920e943c28a490f110df629284c5054a13e400385190cbe34f4330862b03ee0e74144823b09e60df43ff83a50f160f8c2a4c79b14921e5a292c1f7073a149414444c5854a13e400385190cbe34f428a81f7073a0a2411d84f307620ea42a483e5098a12747ad8455147a2924520454983ee0e74292c23b0f210a960fb839d051208ec292428983ee0a942a482890b463d0439945a3853a0a922aec73307421cda144c4f9000e146432f8d3d0a2a13c42ae829d05121ce424e84311eb61cfc52487428513001c144455d853a396c39b454983ee0ec46d942a58e9e07dc1d482a509c33dbc43342a583ee0ebc1d8851509f2001c27884c5093a273c7ad84310a3213e432f8d3d13ae0a9414a89da898b07dc1d887fe889709242a4428985122c4a183c3eb08a90ac61e483908403031c05c866c83ef07dc1008307000e242428e865f1a7a145415880c3128e112c3e6894b12121f4c4a6886b11e5112e27b894b000e1474333855f0cc218ac4a0863d1cea060c16e8e8d12561a6c49187cd086b3c4464b430783ee0804484830709c21f32183c1f7040224244a087cd048207dc10080070562030c0cb837d128e325c49b84f712461cf4346898f12550ac60fb8afd040307dc3e3843504020c1c06181f7000e0ac472f8e4f0cc2199c320855f0896131424e891d052e23c447a84a30ab9131600382b11c9e199c2af844b1cbe2c3c14b88ef13c627a2225c90b1cd6243a21ac1f704020c1c3e3837d89e6300c33782b301010c1e0fb87c708960df40fb82010186001c28a819711b60c1c14b88ef11d223b447888f50dba204c47343079216241c27b8307086a07747d2444b83ee1f1c1be81f70402030c00381971232090424c866f192e397c72786610ea22ac43864435920623fc482873d11f90df60fb8201000e3a3416e81950a3a1984334862b0c462e64482874b105e24d2100c1f70402292c2628834840307dc003837d0a3a199c31982010b46) (q (ReplayFast.packedGroup 6 0x2cd40ce8285001606340c1866f0c02361c05581cb100a1ff423380cb0b6a1fdc20583a9002212b417486990d2e1db20c6c03f033902c60ce8b350016030c0ce800b033e06340d08513049a361c13280ab030606f40fd80b112c207bc2da41fb8f2626b427a8a450f022dbc51b41ef8dd23bf42f141bd8022032a0c6c19d049a09ec0ce819f049a09940c6852b073a13cc698865c834318040ce419f8016030c0ce824d04ca060c142800b185e18ac4b088050c7a16d20cec00b0349065e50688ec82df11ec229415582aa0fea086c6690c4620ba06fc343094102f605e87fa818b12040d040b793660784412407780ee02dc1a8800b00ee2d6c062819f06aa069447b8b0f05660bf40d98cfa818b01dc1f280b704ca138c5aa84f3088a099427484e71d920bf411040b780ee2d6c05b800b034a0acc06f40bd85360a7c4b140b7816e113c40f40b7817a099c05b8265033a35cc03b8b5b0016073415980c5034a23dc2db40bd903e01dc008844f00ee02f403b8b5b08ee139c274850f1c4e3f7413540bd817a0ef479640bb86d2385203bc81f02de02ec03b86ed1eda30cc0de4077801602ec0cb800506aa05bc0d288f70566113c08682511a56118403b41979b02065c26e86e4832f3c9c6c082cf019105be05d800b056613cc0b783eb04b905be00e80bb03f6002c0f78197090212141aa847b056613cc0b7853f04bb020441642518b6a1fdc256890d106105be0d282b31d1a04340b78d2719da3b6c2da84ad0fed07ee23d825c832f002c24281a511ed02ee1a9801d032e02ec0fd800b05660a1c67f41bb837633cc67e41fb80160d4c0d288f7117a00740cb80bb03f5065e0cb8a8e83f7345c3fa87cf12c207ec3fb40bb889e0d4c16d80bb05ae11f400b801b0b4609440e0899685b7105c4ab42cf89ba1612143c9610fee128c2da42838156060c1ce81ca84bb065c7aa8a9484430b6c40f41cb900a119c3fb8ca9081506ee5558b31155106ce0b78a9d05c60b9c542416f85ca0b9c53d40f78a5a0d3a06fc8f715b633fa067c777052e1d8a064cb5f079102c66aa87a880ef26ec14d882a809b375410a400b801601340ae8b3d132d013640f801700b6002e27980b1007e3dec005816107ca2064026852f1de20d2c03b404d903239b46c380b7007e13cc75e89150806083c266400b81622cd4300803f00160ac41f08bce8017002c05885131b0202c4289800b18e62cd430083c9009a02c4289824d1ef600fc279890106ae063414181bb02dd013605884f30016361c22b8900801702c470380b11df602c47bd824d0a262cd4279825d1f1e361c05b80ab007e1804136881f01be0b3c0b880c90afa2f3c1ce81cb03820b34143812b02a204b40908539019e1284199800b064e33e468a8c651a1634740458410801713845b98b710442002c501859b01ee01342fc8dd10c3206cc2238ce2809b2dcc0268c5918aa299c62e404d9896013411083e30116159c33885e519622c94659400b80160c6c45285f90cae338a1f1c11909120c4c64a8c9315f231da18dc32f001503263c383c9018a191c18d83e2816302c473683bd103e032400d83691ae6038460e40c9816239b41de8b0f103e006c1b480e107360d2c26c82fd12ad02c605884e30b0a099c06482b117a209941f0c1cb09890ac61e48564832b11fc5e840b1816222f405886af0162065405e884a84a3143c15840b1816219bc2a4410d904a0a6c4d940c589e6121c1f0881e816309142e986350162099c06280b70b0a13cc40f81cb07c22f443c385448163174c31a826304a213740e5819d0a46170c0ae810d15c201dc05883eb1dc118d61f480c91d1a099c53880bb04a201dc2fdce8f1fb1174e13284dd132e09ac2748fdc8b87137427482b086af0934480847b03720a0a161c35717390a0e161828285930ae416445bb864e348a2d1c50f191a11620b7c513050e05bc6b0458f8efa1e241f6877e8acb08ec3c385c288070f94156432182da0d4a18dcc6b06420c6c20145598e3a20541d387268177032405d453f87d214fa2a4c2b9058d0f8e69a832787c60c9a077ccd901de328a220c549087e110468a454999aa10f466f453f86820bf20feccc118f607f466744e199e233bc1898c56891332046478489192113360b6834b09410f8e53483e2898b16e4163440386423022177c4a50c9502ee17780ba82d305a42ac8aba830f0d0c0c3437d86fa34121f1ca6514e50df662f83131a1d0dce6eb8e74864f29ac537430594a625ac51e42a58cda387c33141f7893207da134c66f111507de12081b908f61eec10e41a9853204720d2c1a9034a07dc7aa87c6835306941828297053a20ca0d2c1a50fee07dc7aa81a9034a384a0d4c1a503ee09a40d485fb1b9506a60d2866f144606a451084f9000e0a9428c86670abe1c0c71b8a1a854b06940fb865b13e227945098f5505d2069427c8007023a1464330862b05133f0477b4269834a001c0d48a2103ee196c4f88a09074213e428b86670abe038c37086e30cd2188c116c4b507f60fdc25c8225028636ea0d4c1a509f207dc00385150932196c4f881a906a2093c4f28a1313aa0e9434d41a9834a07dc32d89f109f2001c50483a10a2e06a44f280750c6a0d5c05889fe835313e40d28515000e07dc32d89f114120e8428b86610c0a1a6c50989d508aa) (ReplayFast.packedGroup 6 0x376a1ffcae50cd2188c33385f30cc217f4315837d05421f8433d87d486fb215415a884e840311ec2d641a3834606867558ea50a2a0f243c3841d05fa06843ff89bd1d4a016c1be41a19d4a1054100841d0ffe14543c384f515ca11a4330865f0ba206845a6824b05560ffc139847b035a114a0d0c4f5083a06843f58b1287ff18ac5c58303095a0ffa20ac24508270ae46ff420184020cda205c93d07562482201c46d083a1ffa192c4ab07562b9427a86690c46199c2f9856307f60fbc29e808d0bea161c33585a50bde171c186832487fb2b94333855f1cd61f8a0facae50cc218ac150811d08122d1c4b784f5094a07d2060c2e701810f8e4108f0c87c311ec260437b85d20dea1c5cae506d3199c2af8e3686af3c0c43f4355844a36b219fc2b50ffd0cde46188ab0dba2272191cf410f290c16122847b1e5509467748250817713b405d4181810206042dc42ff80ee25ba17dc35f17050bce5cc8bdd15b9084629b8211026e2eb409d42db853226220fdc62b03f508061508200856b16cc15a42d7895212d215ac3ab07ee0b9433d83ed066e2cac19142898dba1a6c27c893c8403207440886dd102d07ee174828883770ba421341978a2a1a4c150838e8227080416d40a981521c0c0fd40a9837614ac0fd8ec50a2a044c17d8077125e07ec24e82fb032e145415a8f770872397427284e7189e0bcc48f83c9016602a46c681c7112d0ad60fd849d03760bec089819700ee13bc28a8e69189e01bc17f82d712760bfc16b852b0a1a37a445883f10e9e059448b41bb822606ec03b87ad1d8a0ad404041bb8226145417d8005032e01dc00383050f0e0f2428e86610cce18142af87ad093a18243738ab303760b7421b82f309ca247a182c1130a2a0bec002819700ee001c3d6849d0c120c1428e86610cce18142af86e7156606ec16e843705e6139426f84e7082a02cc19f41bb896a06ec25484a518da2aba19fc0a90b0604a462743058a2a24ba179c49d05e50bee08980770f5a0f94702858285e73ddc20a866d00de313a0fdc31b0227065c5cb8113047e07ec1ce81130a2a00147368197000e07b418283e9046e154c17d82f30172387c73282a50cda392429781c508650c1628a830515221e1c556815d1c750ac61d583b10f410a9617d82f30549044e0fd839d05620fa4089849d043a154c09582cc82270fa40fd839d032e044c11b855305f60bcc05c82a500b63bca089c0bf02ba0cfc798811285630ac40fd81970a2a3eec548838f1dba07bc0f08f3103da2d8a0fdc197172e07ea19fc3e91c49080608f88030d1d07ee0fd823f032e38fc10042cf859e0472100c515000a01dc003820085b705841f28b8484031eac743820083f7065c0fd84771e5507ee16d81fb093a085c10e817703a2196c1f842db83f60ac624e8355042d09ee0bb81d083f714540cb81fb00ee001c28e86670abe080615884ca83f73d5c00241ef873a1e1c0ae8110832f01dc00384ef0a2a08040cb83e9034a10c413d849d1aca07bc42187f303f60a6447c8221983239aa0fdc221187e20f20cbc20100ee001c16d833f04f618243f9870303f60a640cb88f0869f0774584433f834a330c13d81f1119d0b6e0d284ef07ca09ec24e82da84f70804133c07708d1080603b800709de145427c827b04ce12740d2834f06ae0fa42188d650a3219842fe870315be2c740ee806504020b741b4838b16120cfc44a829913010e2e08e833f0532260a1b4c4f90a32197c69e836907160a6446f8ce916990e2e4dc899b134e2714256832c86d3047414c89be86af0694133849d15be0d560f88e691cb9099e13d834f034a13e403b80070a32199c2af820706aa132c14c82a11dd20ac413287d90faa10ec1e882670f550d560d2820700ee001c4b782b103d214243d5434f84f614b41ef8b5506a50ac61588299054225cc79c87e0863701dc3d6427b84f60e7473681a484f70f94277827b093a069416dc539022f020411f8116859f0a8413242b38536214a13dc27b0be2001c27c85170cce157c03b84cb0a120acc14c82a11f7e1f847bc87de8567199c2af82b1823a3ce43de428780ee132a13dc1a502c2001c27c85170cce157c2f88077099609ec14c82a105071eac73587e084f7047471d87aa84030fa47bb8201186109ae14c87d884cf14244b9426585321f8212ec7b30536213a127c495049d09467b987b884431a5452e884883f7211441c8841023a122c41d41ef847e1274277859307f907a6735811c8397186c08c41bd89ce104c20a8828833f25ec52083a90f1103061d28c6c816b19d40cf401f816a030400f419f82e607a20cbc8eb11ce065c0cf88f2836729fc53d83a30f1d06860038560833f0ca465e418d8caa0fea058c041189d01de0588077179e02c4282800b00ee093401f818d03823b3a0c6cde1016101de0588de100ed02c60c68a930161067668985cf1a1106360c68077033a360c005818d00ee00fc6c38e071df62cd4141419d831a01dc70380b0831b002c0c68e070dda13747c2418d89e602c445e850109423d6c1a940cb83662cda05bc0b715a5030e1b5838a817b208433a841a8163002c05e800b0162381c0d240b181623bec0ce40b18016030c0ce8b35001602c40c6835101960674058818d092e0a1412685150c0209940648bed0562073461c418d833a))) (q (ReplayFast.packedGroup 6 0x50c633413381c604cc775805718a60a142c08cd519a60c441e785ed00721784660841f088211c2183c649193504ce02b8c5301c60c1c0a883f102650c1e02b8c5301eb038c324405780a2054407a8cd919aa03c464d8f9501360224071807707de334c5b8802700ae0f3a165c3fd19ad033603b80cc852737c476041bd837a3e6a0d0cb4b169214e20c9c077114105fe0cd80a8811f13bc03a808f0ca23d62047c08f00ea12740cd848302fd023e03a849d011e066c0d0817e811f105c0af83eb060e01d424e8193011e0b2c64b81c504f60a4c6c6419380ea12740c9819b189d0b2e16581a5082e038c03a833303e6023c64b81c50e06104c2138c650396322a213cc5b0396109a047c42f011d109e641844718f5105e1a582cb02c9105627e83ed1ae9104e4dd829900ee234a205c15f07e1100e21782fc821f160408780b3808216041a28dfb016602fc17e866d0d050ffe2bb82a1081d0ff6169833515f22b1403443ef86fe289a1dec7390e86398439f43a9917e117445c43a790de1cec0ab88ba8023206411f8010872b031c69c438b800e17521c2c4ef0a562ffa1aec35d12e90df615182e086bb01dc7d642b3847e066c15942d788be0b5a085cf27090a2404085895486ab12142604349800e1a7219fc0071d05061641b81850f950cee445829912f10cde02780631be90cc609d8137013a3c5a058c41d146204542888330808f011c0584331822a06e423d845109ca0fa43df838905ba0e141ce840517c10c9662e8c61079a3132102c20500cd098e00385188177027c57b8d5304c602ea17cc31908e10bce14285d485e3127c03a83eb1de10b7e1f68d7716810b3e29683dd1f790b2e0cd8faa84e7144c13942b3992e02a213bc277197e217a008c01102270d2c08942b187ee1bf468c429385e20be470f42899eea348213dc34906a509de14b829910e909ce12a8ce084af0fa40638e711e5d0926173888c846b0e9c5eb422d894a15042358292841b095404d820c842308443e1829b10bd084615087e4841f0fac09c420d837237f2100c043035507d6674811c81a30f9440c816101a20844385820d169e04da0d6c513077a03746a283948343073c0e68c96832f09ec10b416f80ea0fac55a816f026d063e4ae8a2c822b069407bc077000103460b084f301ee083c166400188060002038c15d07d601d46a783d707d631e409b80b3023d000600080d109e2065c7a6849f022a0584038818e822b00041f580d109e2065c7e481ad0cc2068416e862b173200041f580d109e2065c24f807503ea04e408a85510a7107d6055849f00ea04746bd84c883430004047819781a200040d0815d032e125c2bc8d4d0d7608da0cbc1a102c219bc0d686610c56065c16e8b99059d065e00080d117ee0684095800107d60d24068835f017213c429781f50a1e1efc0cb8dbc83eb068428a815d083a1ffc243819c834303442788001034207d41a183450ca23af20fac0d1045e06860688001034207d432d80710af2016c10041f58cde06b411682a30f5607d42ea82cf094a3c720d0c0d10002196c038866f046a0b740d08579046f016c06d41a18342351c0d6423581a2000432d8071046a15e402d82450b720b2a11ac66f057219bc72f800107d6034411b822d0a2d01c60638070845b0b3c3d581f51e3a12945ba41a197ba2e6417981f5104d065e12b84ea82df027451340d18cde0004068816f032e057424f8075163a060c0d681a10cc106b6572851d0a3213e420541a18c562d1c08e84c90532305c4c64197857205bc11f82c482df065c068815d059e05bc0d087ab099607d41fe84a708d10686068815d02de00041f58515092e0f246038ca6832f240416784cb032e0a8c73187aa832f03440cb890109960b3c28e8b75094a1eaa0b7c51510360a842ae83a9075e227a0a9c2b30f6d03461a5800080130d7c1c840018cde06840008009158e10743ff865b05610026000800901a22272004c16f034206b4000800902a608b428e86690c46199c2af86610bfa07cc15d823507ee0fec25c855b096a0a640a18225011a1b546cf423582de06840d6800100122c6c0a9422d853227120a9c51d0cd2188c333855f03e60aec35c86b71186237c32d83fb097212d40a98742801305bc0d08001035a07cc15d83370012034614c89868013147433486230cce157c1448aab0de61bd454b893107ee0fec25c84b5045a09240688354800310741be8273035a002415d81f315ca19842fe86670abe19a4311837d067e197c27a80010ba218ac20e87ff05be0e2c25a8b01046a092414c82770d860c9211ac29911cd002657286670abe07a419f400187ee0fec25c855b1cd612d41f683ef011a089411a8d9f0b9200040048b8d06ba0cc419d433f82de0cfc44c829913090cfe572866106fa19a431186670be617f4315841d067d0df60b781a106fa1c3c1108dae86fb06840b78ae50cce157c0f488be84e70eac3ff424b8cd2188c333855f0cc217f42ad822c835b1eac0d0841d0ffe2b9433486230cce17cc33085fd0c56094415a81ad05423c3a0d6cae50cd2188c33385f30cc217f4315837d05361eca0d0c1a1047e104a0d0ce8f022505be33781a102de11940d1c2b9010105be3d58ae50cbe174427a841d03461ffc1ff84690556092c13981ad02de2d3414c811d0536) (q (ReplayFast.packedGroup 6 0x2440148009188e16440ba858b07fe02ba01ecc47194500de00483f302b6050c66d402d8006014c64d4027977a179c2ca40198032013c66885f5003f089466f401980c6335a001c02d19a6000c63d812b196a0494656813d00320fcc004801f18a6009c044815b0b5215ac5b88054803f3dfc0018c7b007a007a016c00318f604ac65a8125195a04f401e8019005a314c04c80b3039e03e466c8cd11946023404a80ed19b500b666a83f300122efc5e0808902b616a42d5856b005a33047928e31062e334466c81e702d900b66fd8d41041633440f28cce800700dc65a800318a6020c0168cd300320fcc0048bbf1782012c66c837f02da336c1a1814305fa056c66a841d085a16a466e80070c4a110417c404b8012335418b88d70ada336c2d58e7c806f000c62980190012100466c8cd701de3352001c02d19a603e4651800900320fcc01b8b29196a3e1c2d384430b5237942d2813f0096160405f80991cda01741f28bc101aa000c03c806903e60ccc17e8b550bea091c02cccdf044a334201bc085196a057c2c0402d805a020c0428c53165232d2016c02d19b20b7400c83f30012336c7bf8c53080232d40a1815b014216a2016c0591946335418782d1012e00b400480570af6314c1b8803680b301642f58bbd19a9016600c83f3001205d42d585f71f0e32b40908cb480af235c041854c801b17946e98309001a035201bc09b006e03ec0664019813a016402b8cb50032334c7bf8c5319aa027c2b385e5079d027e00480e6813b01647bf809c80af054402b805917823dfc6298089013e32b405d81310196159c2ee80d706a6336c66b8cd506661b3206bcb870ca5032e00c8cd300b23dfc62980270012027402a40bb8032334c02c8f7f18a6009c0048c7b012e01a42ba80a18ad62dc446b409f8032334c02c8f7f18a6009c004812518f6025c03485750ad6027446b4097866a335a02bc0590032334c02b8009177e2f041e48107021203f465a8c53194602240138097013e01542b38dd30bee32b40938125055a31ec66881710c89027e02c80570792042404e40978032334c02c8057079204246298027020e32d404480fd1946002404e80550ace374c5d0863f001a025c20e82ed06660d4a04bc077012d027600c8b70812f09b43ff8889053a37ba02cc01919a6015c0048cd90afa1e1c04b8c53004e0c7404e807700b21a4c2b38dd30542027c1c786450ffe31ec03a80ca813f002408880dd024203ca04ec0570afa025c66c80770d260a7415089f5071e08fc6fc40978afa015c66c878701f63b8c66c401980ae027404c809705fa00641df83530cde001200cc057013a026404b8c8705b20bf400c8bbf1782289c1e48505017606f41a940998212160204bc09d0032335402b8bc1068602847228ca3012e041c65a409798a600241a28c7b19ae03a418c82d5010631a4199809f061a046409f85671e46374c2ee863f01ae0cbc04b809909fe1034257823081430efc5f68a26813f314c0418021001218ea04eccd9013a314c66a83170012335c0778ec118f617ac09585ab196a39f466d409d808a007e02d80fb0731006666a80570012006400d80a1013602746b68ca3195a05142fb8de502ea16a404f8cd9072e14143c3801f0d2604cc6298b29196a0d1463d8085053a0562099c56d00120c5c46b8132813f026c651809d195a00242fb85910886015c6b683330afe027c1e48107021232d46298089068a051c63d409f977e2f041df85050c92027c214842b03ad04ce1a28c7a81e703cc65140578012015c6698cd705a6336c2df81331efe2dc41dc866f0b1d04ce66d8cd506e2002466c830f07660bec65a405780ae0dfc1c08bbf17820d4c4168cdd0a52114c2208007082503e607d858081e717dc656405780ae2f040c38bf881df0c5c074c59f11ad015e199837100123dfc1bf8c5319a6009c02b8cd516e20bac2ed856f01cf235c0958c7a80af334c7bf8c53196a2dc40448027001201542b485af05d63352004c07700ae32d407380e918a603bc66c80f3193603e428980e3013600240908cdb195a04cc63d80210106289c1658cd282e307cc0fc8203199e05c466040e780ae32d40718bc101ce04840968cad0366334c0998c7b01d2314c01080830596336a0d9c07708020dfc6d58f9d020e126c32940e780ae32d420081b301d2314c64d80e7194604cc63d80210106335466b8e8f1d660c6466e820f1b4204e2107c3410a7e12041a941b380ae32d40748c531936039c651813301c603d620081ff01ea06cc1a980a3041d03a60998057196a038c2c080e91efe10046ae8013036607fe61e83c88367100407a835307d617ea07ac0c91b02136c79740e981d2038c2c08cd301ea326c6c4803900ee330466c837519aa0c3c12f887a81d3038c18380e30b02334c055838701d20fac66b8cd9026631ec071833514ee15f40d940e981c616040558cd901d2328c1c3813302723bac6c18786826704cc1a38057196a04bc5df8bc10a7104ce0998057196a04ac64d812f177e2f042688c53004633541a9882d055a335c66f8cdd19a210f40ff413380ae32d40958c9b01c6100466c80f307e2314a072c09b07dd015e071805718a604cc65180e5060d04ce0998cdd00ae314c07181cd07e2073c6608c7b19a2017404280d30ae2335466d8cdf009e) (ReplayFast.packedGroup 6 0x1c110405996b61cda006c11d0e82045402c872d0cde1d0c256800c80b31d0408a8059172e1d0a02cc7411b9e199c2af86610c820474204800709ee35240c1801d095a12340ee88cf05ae1cfa02bc72f00ab11bc02b86670abe015425a405788de19bc572874280ab11bc08e84a31cd61cec284874280a71cbc0298e430cce157c02a811d094a0e143a1405588de12d2029c39d07060c8a025c47f000900f62408cc7049d00ee24085ff0b02076a01bc3dd0a5a2d5201ac0fd01c900b61f88330804f023c0bf4001804e0004054819b12dd009e000808f12dd0006464802706ba000445383a50a3a19843158de30239009e6dc88c8800300b431380011192009c0bf402d8002232415984ca800300d40008285005a22fc01388990cb61cfc1d7851d0cc2199c334862b0bfa17cc3118887056a2e5c46f4035805a22fc439865b0e7e0ebc6dc810d0a3900c608e8007162500b637387d702c21bc43e04027805a009c46f402d89e214ac7ac896e804f001c27a811d004e232422582fe804f023c265402381c20294061401f894a390200ec71700330a6c395400d801a1caa00bc01d002e06aa006c2a705e5002603b82db113d000e00c8cb500063354006800900ce03fc2c08c9d01e900265df8bc118a600245b8809917822efc00c8cb518a600245b88cd5062e336418c8cdd0802007c63d8353097612fc0a4840300f1007e200812f068a20b41a940098006326c0118cd719aa00247a1400d801a000c64d8ca30122335c66a82d5009e006465a8063003e16445c68443035e0cbc66d83cd195a048c63d802900da153c0f9816703be07ac667401f9946000c64d80910012310466d400d8006326c6518cd719aa002400f8cd3066a31ec0068c5316e200c41e785eb0bde05d42b7807b188500360018c9b0122006465a8009006a048c6ae8cad19b205141878595001a162200fcca30666335400c8cb5003e31ec0138c530b9a0e62013ccd70012009c0778cd8804f020c0018c9b0122335c00c8cb500c60024200835319b603a40a6831915de00dc66e401f99460ccc66a8019196a000c64d8009177e2f04091812f195a051400f8cd1004e314c011808b005a33642008be506a500b618b8055001a159a013c12f0b9a08e42058353105a074a00fc12f0082079c1568d5706a5006600c8cd319ae000c64d801f18f60cd43218443007a335200fc027003e006466d814319ae000c64d8cd5005a0cdc0258de500762dc2025c01f19b6050c66b802d05260cda01ec01f19ae336c0a18063009e00b470e403b993a00f2016c0270032334c66d8003193600240428089011a31ec6298cd1193a073c6518cdd01220c4404e40278032334c0018c9b19b20dd41c38027061e3352013ccdb19b20fd40a886f91469007e03e800319360064669803119ae002400f8c5319aa2dc4032401f805a328c0018c9b003e024c6568e8f1b41007e0168ca3003e334400c8cd319ae000c64d800919be33540138cd9193a31ec0e7833519ba190c114885a805b01fc66b801919a60b4c0018c9b0062336c0a18063001202446238557005a314c0258c7b00b2059c0e48cc102d6333c10481ea805b05d42b6802c806f12fc02c40198032328c0018c9b188e37942d48009006e01f47c383f3009631ec1a28dfb06a6090402c403799b6006465180031936024466b814302a2018c0048bbf17822bbc62880850112334463d8c53039e00d41a28dfb021e079c1208320803300ec02b8cad00320f2c6d0401999aa006401d8c5300d2337404480031936008c66b8cdb0286018c00480531c5e159c2b685dd0b5606bc01b833319be0d4c11284bf19a101a618c8cd480af314c0018c9b19ae089c66d403b99aa336c2c0810319b20fd400c8cd70286018c004804f062a33740e78cd1011a007c2d840198032336401d80571d9a314a02bccd70006326c0048023011201542b385e5012d00ee0018c9b0012328c01d8c530046022402a85671ba6311a01dc057195a006466c803b0b0201a463d834502520ee414683bf05fa025622a835280af006466c8cdb19ae000c64d83cd02363a1462985a10b023794081803c8033336c0a18003193600241ce83f5013e314c01d801902b602140468c7b19a20d1411c81cf012900662d3844300ae0d140018c9b19b6050c1fa809f18a600ec1ce82390b4a02540e78cd1011a006466a409599ba074c5918b6d1c6a110453140578006326c66d814307ea027c6298c7b00ae073404a8cdc80af000c64d8057081d027e0118f710df61a2a04ecc410b3217bc1e7406799b2000c64d800901fe016c01d8cd3070e1dea032c59f00a9015e660820319a2000c64d8029001201940338cdd097e073c1a98c530666015a032ccc1040633440328003013a12fc25e835103ae3f5c5ea803b018a0bf204ec1f301b2091a033c09500ca019c0fe81f303d9019e0018c9b005202546608cdf00ce334404f8241013a08ac0f68cce813f000c64d802906a63354220833319ae0c2c114806c813b33040018c9b005209040f68ccf013a10745b68188813b2efc5e0853f0559019e10182250966019a04ac003193600a404a8c530392334466f82250966081204cc3411829025e7608cd4812b002446b85670bca337c66b8cd505aa2ae203ccc531982002475b8cd080d3328c025c0031936)))) (q (q (ReplayFast.packedGroup 6 0x1a2411b40bb8c8e0672022c4990482016c0ea40438176011412a825309ce010c7d840bb8d12011412a84e709c6144c1af84f10176126412080bf07e2065c4ab818a817f090424c8dd5043102ee0228073845e0d4a022c2550d12138c152824d0a260d7c0228dab07210116022825300e60f6c1b64073817e02ec5274045817e094c0228041008e14dc09d404386be127c03982f70086313a05fc513162e02fa062c647090e16ea05fc0bf0d12059205fc23f09c6139c1af84f1058e084c60f40bb84aa047a059c88f053225f2057c38717762f241ca40a9825e0b32050c2e30469027e63a84c706f5027622e846106b902664068461104901a614e808280a704740038b468097285c46540058ec6001c029876500d2199c2af80050ec239ac3af400580961d6c029800480d3014c3b28ae50ec5012e03b8763013a014c3b2801d15ca1984315865f09ea02643a981fb0eaa0fa43af80690096096c02c83b50a4902663b1809d00a61d9400e82a10e3213d4225875e80a71d8c03b805301321d6a04ec46d006d02663a78065972e03da02bc2850a31014e3b18077003a0a843a782b30e31012e02a8763003a012c3b08e6b07a219343ab862b00a618243ad8409084207ec16e8e510ea9012e02a87630a76007402b875b009612546fb85270eaa3afc783875680af01543b182a10e321264783875707da0ca42908da90eaa11e43ae405580ca027c3158007013204545728b470cce060c02b8499013a090c01f862f003a0c142568054813b027c04c862b09ea001c02b844b168e060c204842105ba1d3c789809d0dba1d5414b876a813b1d4c14b876880af027c315800701322d1c0c1811500ae1c6414c803f003902660328057000e028439284ef092a171404c809c814302840bf8077003a0a643ad40a180ee007414c808f0eb5019603b801d00ca0a643b0409f89ea001c694409d8e320fcc6b8871f073a0a6411d801c81330fb4390829b0ead00de5148036812f000446e4093850a2b92048c09113a2002c33c409180ee3eca046c4810981020e04288c11772020c45f8251056622e407b83e1011902165dc8083117e0d541284083823a2ee40488b971186129404b88b90812020c1ab889081072ee41288091010623045cb88c3012e22e404982888107025c45c809104a22ee428a8007010a127c5418082812f094438188bb01222ee41288adf1f32077458488c081232ee412880911172025c460870315be0d3c45d409784a2024445c8bb9047e2b7c0cd8eee8127107425883a916ba22ea048cbb901ee230441e84b106a621fc235860f09da094416788ad01220f9c7e48e391186016416e82ab09fa08b2048c87f00120eb4161408d811a3cd4128408d91760a1449386670abe35540c18515010a0a141288075086a231c45f4085972e224446088c309ea18a40184083972e230a03fc51d0f62332c3da405980b226a403f8077010a2564159825080b3016403fc077134221540498083135202444b6846d011a1d6404b80ab00fe057455a8924812f0a744ac82af13562b9415086610fb63f14264408d811a0d34049408d810626a44b683b100ee2684236809310aa269c28e82a10cc2199c3ed8605093e026427883e71f9226ac13a89a48107024c03b8855134225b40468083134e183c3ac8ee9093e025c0c180751639025e42a846b09da025c318860b01320f9c7e489a5051226aa04cc00905ce08d204bcb471349020e4d085070105024e03b8855134225b44bf809313520b945ae89a302f616cc00486310c1608d430787588127268403b8091012621545cb807e812726844b6846d12fe0b944d584f516262692048c85501ee01fa041cb5f010502364ac808580ee0a7442a4083822a26a203fc29d12b101f658c807b98560c4c6114079853a0072036c299006d01a65a382990ebd015e150803680ab0a643ae4053803a0a8438c403780ee007600e8739001a0e1400cc0190e720076036800c803300dc39f848100321d04054819b0039006601b873f007a149c00c403780ae1d0401b8bdf001900de02b84830e81003602a817b00a600dc1a980790e7200343a083bb00f21ce400687410e861ccc029873105d200dc39f8e6100d101e602a805989062f4202ac7410e5e00dc02a873e80a7014c39980790e721cbc02c80370e7e1d0c6f984a5023901e6047801c80a71d040068739006e014c39f4037806e01ec03c81950e7101e6006874100f2006203dc741000a003439c403780fe1ce4002804b0a4d0066399811d0e6e13b4280874300321cbc01b873100f60ddc24a85c50e69006600c807d0e71006608e80830e6a0064304871681071cdc1d683ed01061ce4239873b0c3a388a01bc7330cde1d0c042873705ba00dc39a83ed1cf500de04180370e71020e006874100fa1214293407d801a1d0433780830e8501ee39c873100fa01fc03d873a810b1cbc1ce80851e4e1d02042c00d07561ce401e873681071074399853b0e5e0b9c5ae873b16be0ef203fc00d02f61d0203ec739001a1d04281800d1b021d0203dc7390e5e1ccc17485b30c62182c03d83ad18da3a3c39a407b8e7201e60068ae30e8101b60068de10e8101a62f4873a801b1d3c28a8115001a1cec08e840900d21cfc5cb87430692060c1824069822a006438b80671e6a1d0a033c11d00cb) (q (ReplayFast.packedGroup 6 0x1dc308805f00c621c4304806f05321b1413886c680df017c031808080bb198430885fd007600e402f806300ba03dc04281f301120f5404a807700de01fc43886090532020204ac661007203dc2eb80950d7e1c24365806180be01841404095810a19842eb809500ee017c030869f0d720a0435040958cc217f414c807e811319040318061091e395c148850900ee1ae414c86d6810b021403b868505321a1a042c2a100ee3332040c6a904e21aaa039c011001d0176330807300ba0136320828f0099017602f806300ba361c6598125190901ce03b806f00e6013203fc08f0ab61b0a039c03900c22c2471f829080df01dc021404b968e176414740398072012a032c0ad001101360d486ce809701dc2c686a3008f0a5c35040438d960a64356403b8d820a6403b86a2807300e401d857d078e0f04005816107ca00b403185bd067a3b0a01cc039008e012c3698039008e012c14c8042809701dc307804b009a01942be8299076e1b12032c57d076e1aa2026c33d0afa0e7402f806300c209c42ef861505ba18e402680650d4e0fac329811d0a560a3c35c86ad092611d414840658afa0e74031805f0bbe0b8c352404d80c6017c13886130c062d0c14c867c80971aac14c86c6808f00e437f86f70afa0e7400583b70c1e0214004867f015a24ca01cc0390075011614c829b0d0900ee03b803b0d69010e03b86b480770a64369403989da01dc19e85c4804701dc5d4400f80ee003c01c82a105362182007c03b004603dc0f98b3504a2003c04986690c46199c2f986610bfa18ac150828503e60a6c12e82b51099003e01180f70126197c69e82a1007607cc59a8251001e0a6c429832d023a30b4256885d01620c0a007c02301ee0a8401d8b35001e0004616811c807701dc01d81f3050a09443da83a100fd00ee28a803901ee07cc14f89f500ee38646ee8ded09ea11b4665851680730194011c07711b1006e12282bb0962038c5af801b090211ec01c89010076008c1368eab1c02010c0f783c9188a33d462f827d0006074411e8dc519cd010e70080db048a0fa4232857917e60f8c13c80bc8047038c5af801b0072240401d80db08f612041228eab0082008c62283c903fe15e4232882107c63e4a011ce0108f6120401182b880773aac096803b008313c41e48787180900ee06d882c8073038c5af801b039a0fc446381c7048a0aec0f685810c923aac0ff80af0f0e199200dc0e3003600ec02080390609010600d8509148d00ee00d82451ebe14242a4401b848a006c0ec89551c0209f413f80e3036e076c2608b5f040e08041668c4510123d9200dc4c103da2d7c12282bb01c60fc4020803901c60fc426081ed16be091415d803b0036001c04c8b63016e11844bb81e114d9006e67b8c8919d62e4c2e4844300350106209800719ee32246758b65043e2e4c3ef88270b9617240f18dd1088606c400181bf0037034c664401587d2006c1af8015027201d432d825700b62d4406d804a803700bc32d8db506be0e4c1da801b08ca010424f835280830ed400d846507d20dfc1a9807504f5006e337802f03450056020822f0036005405c83531a8631fa020c0150cb600bc775837f0731006e00a80b90085005600a801b0082010e56b811e808300541b180ca802b0d7c79783e91d2a2d440218015012a0c0200ac041047e0d7c1f4801500de38a40f88214808719bc01782b9010231fa020c02f07d23a540d2865b16a23bac6e4812307e22f4c067402f8d12010405f8fdb0086144c1af84f1008e00bc02280b51e5e2e5c232848700e5012e2328352805f011c3448041017e010c289835f09e2011405a822f00960594017404b89e202fc02080470d1201147ed83e9105a121a017cb35008202fc1af83e91c5213c428980430d1201140b98047016a3bfc4058fdb005e01341428413009611847e8402f87e2259409b802f023d01ce05d80c4809b32ec6318d131a3602246844047808206640238c7f06be010c278804715da144c02080bf06020fa41c4820d1109011e0208689008b00e406d40418cb60d7c03980450082011c1c4853703720d92023c047008a06e47eb4041808a02fc021807316a20d7c278804d0a5e14dc24f8aed07120c040208dc8809b01140398b51009a0f9c0fb8352809b13c402683f1184d0136023804509e214e410d84df02ee3aea023c0471c0a14bc11f821d07e2036a023c04500e602fc021851306be13c457680470a6e127c1c483010082031c11f804c818f01cc1af8389008601142788aed017e0c040208b511b91011e022804306be13c45768073017e011c10d80c706c23cba063c0430cc61134289835f09e22fdc17b82731931011e022835f09e210640f84045808601cc05f8fdb008a121c24c8241042e08741f880db0a260d7c278866302fa106c33a8f2e808b011c63f807306be011c17b80bf1fb60114063404780e60d7c79780cd093201cc05f8fdb0086208405e80c7008e011205ec51309e202f433140cd80e6032e5a88352818f0d7c29885ad0b020e22039c0bf0086144c1af84f1019614bc24f84990cc6031c0bc80cd083619d403940cd8372031e065849f093202fc1af80430a5e13c40638aed06b20d4a063c0bf01963f6c24c80c710c502260448410808b011432340cb818e016c06d8148817f0fa42c184df034e) (ReplayFast.packedGroup 6 0x13b4278840109aa04041e4401795fe005c012c0370006076a00bc4d509de13b401980290056005c21d80030a6a13c427980250792100401a8dab01363a4409b8d331e9200e4189804917d100e60018beb18262e4415f8b2e806b00cc01a831317f900d601584ed09e200941e48401006a2fea012c03300520094015800301c6040407e803517fa0c4c6088be9184a2e3c0a08038806b13bc27882fd068a31e2014c02b006e000c27784f109e62e8c5d5822300662ec41898baf05fa0d14590804f16a600d459c802901c604045f38141170100a627684f1079210045da80291701013e0018ba3044613bc279814b1abe2f9c5748b38805700dc0198051180a00cc01b800309de13c40308afb16062c2c111804f061e2c1c17e834506662bac0158087040606d40a78b1480c300cc00184ef09da13c4299831d062e30845f582fd068a0ccc10e8b2f0406072c071855880a32bd45d88317176501265e281691659008601984f1011a1ac200bc0370006008403f8b1917ea2edc60d8c3b0116088c012814f002e30dc0248c2a802f10045cd8b19006e2edc0128c2b002e0142024c317010100861a98037000613bc2768533004208741a28033090e01f2010c333006e000c27784ed0066121c0308b1917ea2edc60d8c3b0042021c10180490446053c0da40518282000c5fa822301160144040407f89de13b42434017963200940018bf504462e6c0a08b1900062fd40458081010a0c5c00b403795fe01fc0e08037181501fe00181d909de134c26784ed1c4d01ee189803280db2fec1a28b2680a30144036807a80c301846fd807d00db01b461a8b0a80db0c4418c8b0680c32ccc597831915d5005e29a853309e62c645cd8c3701e203ac0d0803516cd000e0018017038a382201bcbfd063200ca00bc00309a6133c22c400389de13b40018487000613bc27686471815000e00b81cf048213bc2798245000628cc6054003806e13b42098003181610fc6064017897e00dc120803309de13c427981d718162bfc00b831f063233146804037838607140198aff18160c645fe403380c22d740198f630066002c47d40338cde10ec01b8327181e00cc0308d6300c200cc7618353006f01845ec8092806700cc01b80770d2100de12c8db3006714dc2978061006600dc7a9849d093e19bc0488a6f00da2d74531406d86ba01842be839d013a12a473086f11456054451d818d0782294201bc03300160474758803380c23c2c036803306ba002c0308b5d0036042c01b4033806612c4030857d073a002c5ae866f04d20c9c150880f0de205440c683bb14ad00ce03084a5006602442418d22806701b4019800b00c22d7448d888309fa0a84177837d100d00ce204841d094a12c4036800b09f602fc15182e116ee348c33b82c70942061431586410466073c0e2833317322df471684b718ca000c019816b0c9e012413786370c0e112403f8bc680db14dc2978061179e116c0368f5306ba19bc23e82e1054602ec05e897912e202fe27d82ee817b01b417082a300c214bc29b8f530cde2f3c23e835d08b6002c14c888b1b32220a05dc00b017d01b600587b080c3018433780770675018603680bd0176045402b86610c56001c0628b9909ea01dc3d8844b002a0182036c0bd0176045402b8661000e031427a807705321ec4225801500d9031603b80bf9b62047205ec0bb00ee1ec40138090817725dc03b8fb4817301dc440408d874a023205bc1a5016b2e5c057c50b015d02c64778857132a262c3ad84f91ad502be6e38546815301dc3f6409987be370a04ac36900af015c337828515ca01dc01787aa812701dc3d840578cde015a046c3ab0011015e049805709ee0a14572808d143e0a7404a408d850a1474572808d035a067a04ac28500ee249a049cb97011a0a147dd851c811b0a1428e8ae5158d022626984ef1e8d00e601c8d3e810b00e471740818072391a03fc03906b501be01c8d9e80db259c0fd896880830fc41218bdb0152036c0828f530081018e50c816313ed018643c805f85ca092202ec0771b4d01364ce80771169012e0218152808f22bc14c8994808b01dc3194043854209aa01ec077133d00a6078802902862bc414f8596807701b40024039807601dc023803880770a7401cc039007a0134003803b008a356435f403b8072001c021803d007603dc0258093172e1c4a021c04d007200ec02180f70d7e13e401e82628087010c022c039007a024c026803b172e1c22021c183007600e401e8045060a010a022c045007200f401d804d0e0a03dc0498b970e29013603b8045009a1acc01c80270c2d0136103803a808b00e401e804500ae146423787ff007200f4022851908de118c14880770d4a1c0c2484045807200ec27c84f5008a013403b8b970d71013603b869e808b00e427c82990d7a0a6401d803909ea2e5c36b40439b9e0a4201ec03b00ba00f43308077009a010a01ec4ef0cc2184402f8063008a01843688495007a01645cb807f0dad018603b86610532011427780390a2a025c01e8b970cc20a6404183390c22017c03186b907a6171435540458bae01bc022807701020a6434f80610d71020604686d0808b01bc277861100be018c02286d10dae125401e805900ff0f4c2e286c6808b01dc022406f80ee01bc02280770d0e0a84350406f893a))) (q (q (ReplayFast.packedGroup 6 0x1b2401889b080333a3c00c40358532000200cc009000201dc00782990161001600480770036001200bc9cd00190026006802700020a7414c800f12b6000414c800d0cde003c11f8ea502ba0b14151800900ae197c4da89b1135e34f47ae400d801a09b401a8000801b01dc006828508d10036133805700020a6403b8019002e199c2af800d0cde3d8473584ca802f19bc03b87aa801b000400787dc800301dc3378001002e009c3d54001801a01dc0338000802f19bc03b800d0002003c0c98017007a020c1d08d7f0cce157c03b800703d100fe00780b8807b19bc006800f002e01dc000800f023a129419f838b04660a8c6ff82bd10d90036337803d1d4a01dc00d800c807b01dc337800f007a3d8442b403d80ee003c14b886d004e0a6c3d74019823a0a843f040058a2a001414c8018806320bc01e400f806200540074031822a010c02b86610c0a18ac142803f013e0ba463a81bb0156130c12f8d87006100fe01f804100e6015c333855f050a19bc4c189851cd6261a01fc0430082015c32f8d3d0cc21904039803f009613d4029805d052e279c14a828b0c19017614b89e480a7015c330828505d207ec03b8030809700fc337804b052e288a025c03f00e619bc14280570cc218ac20e8b99052e018a01fc0730086012c02b86610c560a143378053168e385c0c1803f05322272029c0570cc218ac142866f00be2a340c181ba809701cc020804300ae1984315828500ba017c0c1829900a606ec6c380ab001e06447bd824d050a015c330862b0306108c2028605151602545448511009600846b380d114f9017e01f81a880bb010c02b86610c56378c019404380ee010402b86670abe0a1433788510086015c333855f050a010403b88510cde0a644c98e6b1319010602080570cc21814019805d00420304011405d80ba003a020c033001e015c330828500e601dc02081831e8a017c14c87ea8083090c24c821d1d4a27340204073806601cc08a80570cc20a14007808705320054042898d05ce3d12043c11500ae198400782850c563f4a042c183192e08fc705407380ee045402b86610c56047400782851fa5003e007807300ee099408e400f863603dc02b86610c560a1405a8b47030600fc042808b001e021c3e24085863603dc14280570cc218ac5a38183007e021400d808b001e3a9402a872281170214755831a810b01cc04280771e390216039808501161f82042c31b016a01cc07b828500ae199c2af84b5010a1294043408b85320212044c3d70041021e14c87e6810b0c6c03b80b500e61f1408e80f700ae199c2af82851cd501ce039831a8103125c023407f93660a6403f405d8932017203fc077119501f66838d03079a32ba038cebf006501be3168032807b12d425c8225007901b61d180ad05bd000e001891080d7000c17840618006030a02ec0030b890146001838c809f000c405404d80063f22025c00306dd01260018f58808f000c29c404580063af2021c1e9115500a6056837904c1007e00480270cb600cc03b8007016e00a401a811d003a0ec400f87aa806b00a403b8007016e099c27c82990a320a84333855f050500a6014828680571eac2658e37060500a6004866f1ec100260d2800b01ee1fb401589cd01ee08fc0048071192e36dc01a829900b201d40058d7f0cd2188c2aa83fb0042054400a8098801300cc01589cd016a03dc15d8009128a2af43838a8709f20eac28d86610c0a00a40718ea515b211bc1254029950e00cc3d380a1002a2a7a004c0030056273407b84f50086126475285c51b6e0084014879d1ad600540044043939a0d4a01ec3f707f605540a1806e80731a043c6824b0f3900d605a80f70b8100ae07b80b5001600cc41f88cd09f200ac464846f006a34bc333855f03d100d61d883ab074a007404183c3114100ae00580f70a8600cc00580f70056020c1228035016a00a4466402b8066002c07b883f00560d44449403587620eac00e8b59010500ae0018499048a3c7c2e2801d00420ec469d86610c0a005457388a08053000c24c85550b8a00860108029008900860108035066600ac1a9402196b6008201ac03500420fac01c81171f7900e6005804a806f300426b8e72806b002c059402b96be0082014c29d00b90086014802100ee369c43440299b2e008603b8029008e00844e681128043013401480770056010c010402b809a03dc02b86690c46199c2f986610bfa18ac1428077016a00f411f8035010600dc0c18c97005500de03b804d01ee015c330862b00a500ae015888e806b013407b80570cc218ac142803503060a645a38998806b08fc02680f700ae19a431186670be619842fe862b050a02d401e8c97053201644be802b856a00ca014c04d056601dc025402585ce00ca010c7b7001e22ba00bc0771199000e0198025002e000c27784f1181a2f8c1128bfd062a0c3c6058bfb0042073417e84b1174e0ccc035806c804b135400b8535180a040c1f88f7f005204ea010c017099e13b40e38088802f2bfc00b803309de13c45fe831317f60d3417e4017802e116c0124017806e00cc00b802b16220084583830f1615008657a8b11000613bc278853305fa0d1410e834b004100ae01b8017006601440308c04802f00dc00184ef09da366c7e68017005200dc0018e09059a07447a482b68053) (ReplayFast.packedGroup 5 0xefc00040618a0a000202fc003140d017600189e680b3000c50a40578006281202ac0030edd014e0018774809f000c3bc404d800621ba025c00310e50126001886c808f000c43b404580061dc2021c0031439010600187f8807f000c505403d8006289201dc003143100de0018a1e80670f14000402f804a3982016cb5b0001009e03b8003141d008e0018022802f00941b9401189060002006cbd10001000e000800302c20574019857d17a20d4c28f83eb004e0034008813907e20d1c0c0865280230004001816102ba15f40198bd10a3e0d4c1f58027001a00bc32481811802194c06f8016801b00341b580a30735000e019800300220d4a001c3eb00ee005401c802d01b6000401b8b5d007214141f5803b07d601dc00a813500063a4a01dc03b001a009a01dc04f014e018416440398c1e0002019cea5000200542be8011019100be08b8048800f0fb4003402b800214141cd402980ca020a010cb5d0001005e00b807c80373c2c0004017864a01ec015400b88fa000600a80770052002c0008021001f0fac026400b8016008412c852b009200a2005c02f003608fc0058f1f0075002e0178299001e006c4e6801700b201b40058026805f096401440218042006c4e6803506a500ae6888cb1079a3432000c0770001005603b817b0029009e0038088804301dc014401f80ee109200cc39f006500361e5811e80170f7c010400786ce0082000c0010016025a000c00d0002008401589cd0106007c00340018002009c29683dd093e011a000c019000200e401940199d1e008424e800d0032020c01581170089005600a80288033023c0138071002a006200fc3d1004e023c00f801907da01bc000401f87a2009c1f68033005e007c27e84151d46116c72982f5000100e6235800d05ca348400340318a0e00c201ac501006301dc005c00b0055006e03b802a80173a94005801b00750006000807e8057000413b402980020842013c0011135007e00088468033000445440178002271a007c0011321003600088e0800f0004003400988c200ca003c9c100ee06a2002c49f00ea325c120827a8003001401380010635001601f8001801e000400280a8800302d400380570cce157c00280010a2a10c471f80770055001e00f8000800b000400f802f00030034013803f00120034000866f001e08fc00b83d9022e00141f58c970102060c003851d0cc2199c2af801900522a7c54d8e6b1531006600480170cde003c3d3879d00aa1e8a002c00f0012005c1ec82bb000a00641428057006200e43d240318032005c0028035001e00241ec800d03e6015c33486230cce157c142800f00b2)) (q (ReplayFast.packedGroup 4 0x240308001002a0084032839d00ee055c00383f90c3e181400b82b1125224fc0078840802f01941ce8077125a21144a1800f804a2f5a002c003001201941ce84fd055200140ab80070e0100160018077005a01a2001c061000200b400a802100ca0e7403b80230006017c02b8029002e00fa001c015004600240308001004201941ce800f015a001c001801b008601641508407008235f4002805c800701941ce80770562000a007c077009a0124025802503ea2daa004c0af0011001600a802d00ee0fac0024009801e0a7400c800f005a019403b88cd0012018c00e40098012101c0138065073a01dc00a88ab004a1084310882e8033003c010802d0056007c01a806708b60a74032839d00ee020c46888c5003a00cc45180250656187c00c83fa803f003c010801e8057003c0108077084a005403b800f004200b44a780770b3a019c22d807701c601941ce8025053a020c03883fb0656187a007c021005a01dc0308001005600dc1a9800f060500ae00a802300ca018c1ce8077005619bc023803b007a02b400b402b8cde013a002c07300ea05bc6e18004800f001c01540198032009419582c1171100e601c80e08007000c0c7407380060592038c003074d00066c0800080df000c3d6406d800615ca033cbdf000101962be800080c7) (ReplayFast.packedGroup 2 0xb40008003000a01dc035806e800b00c41a9400380ca018c036400180ca0034001800100c6001400580e1014a036c2a58050800b0004032810300b6004c01c40018002000e008800c8003019403180150046000c030800100120084002804500aa00bc029400580ee01e4001c02d00ee000c03480050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24326 : (runProg 6 (evenMask 217) (s24326,get4 s24326 0) p24326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h92 h93 h100 h103 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s24326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5250 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u30 Z1087 30),Z5629,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u104 Z2498 104),(R (R (R Z6546 u28 28) u92 92) u101 101),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3677⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5357 u100 100),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1386,Z5738,Z1386,Z1386⟩,⟨(R u84 Z2705 84),Z6974,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4025⟩,⟨⟨Z579,Z5435,Z579,Z579⟩,⟨(R Z1761 u100 100),(R (R Z5992 u28 28) u92 92),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z3045 121),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4675⟩,⟨⟨Z859,(R Z5537 u93 93),Z859,Z859⟩,⟨Z2180,Z6294,Z2180,Z2180⟩,Z3385,(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5299 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R Z5647 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6602 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3760⟩,⟨⟨(R u65 Z422 65),Z5376,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5779 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2821 u117 117),(R (R Z7192 u28 28) u92 92),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4259 u93 93)⟩,⟨⟨(R u78 Z679 78),(R Z5453 u100 100),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1838,Z6046,Z1838,Z1838⟩,⟨(R Z3118 u128 128),(R (R (R (R Z7767 u28 28) u92 92) u111 111) u119 119),(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4776⟩,⟨⟨(R u84 Z906 84),(R Z5566 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2254,Z6356,Z2254,Z2254⟩,Z3445,Z4888⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1221 84),(R Z5671 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2623,(R Z6712 u119 119),Z2623,Z2623⟩,Z3803⟩,⟨⟨Z480,Z5401,Z480,Z480⟩,⟨(R u30 Z1620 30),Z5846,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2926 u119 119) u128 128),(R (R Z7491 u28 28) u92 92),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5495 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1961 104),Z6128,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R Z3233 u61 61) u64 64),Z4797⟩,⟨⟨(R u84 Z1000 84),(R (R Z5582 u93 93) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2280,(R (R Z6412 u28 28) u92 92),Z2280,Z2280⟩,Z3521,Z5205⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5339 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5697 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2669,(R (R (R Z6845 u28 28) u92 92) u111 111),Z2669,Z2669⟩,Z3859⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5417,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1720,Z5868,Z1720,Z1720⟩,⟨(R u121 Z2959 121),(R (R Z7633 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u78 Z800 78),(R Z5518 u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u121 Z2115 121),(R Z6208 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337,(R Z4823 u93 93)⟩,⟨⟨Z1032,Z5602,Z1032,Z1032⟩,⟨(R u126 Z2386 126),(R Z6492 u119 119),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3633,(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5254 u100 100) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1105,(R Z5634 u117 117),Z1105,Z1105⟩,⟨(R u57 Z2512 57),(R (R (R Z6560 u28 28) u92 92) u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩,⟨⟨(R u7 Z339 7),(R Z5361 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,(R Z5743 u117 117),Z1393,Z1393⟩,⟨Z2735,(R (R Z6999 u28 28) u92 92),Z2735,Z2735⟩,Z4203⟩,⟨⟨Z587,(R Z5439 u117 117),Z587,Z587⟩,⟨(R (R Z1787 u39 39) u43 43),Z6000,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u121 Z3055 121),(R (R Z7746 u28 28) u92 92),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4691⟩,⟨⟨(R Z887 u20 20),(R Z5544 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2187,Z6308,Z2187,Z2187⟩,Z3412,(R Z4848 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5304,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),(R Z5655 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2589,(R (R Z6644 u99 99) u111 111),Z2589,Z2589⟩,Z3775⟩,⟨⟨Z436,Z5380,Z436,Z436⟩,⟨Z1560,(R Z5785 u117 117),Z1560,Z1560⟩,⟨Z2830,(R Z7266 u101 101),Z2830,Z2830⟩,Z4275⟩,⟨⟨(R u78 Z687 78),Z5468,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1879,(R (R Z6064 u28 28) u92 92),Z1879,Z1879⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7785 u101 101),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z4784⟩,⟨⟨Z910,(R Z5570 u93 93),Z910,Z910⟩,⟨Z2258,(R (R Z6364 u28 28) u92 92),Z2258,Z2258⟩,Z3471,Z4897⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5326,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5683 u100 100) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2634,(R (R Z6754 u28 28) u92 92),Z2634,Z2634⟩,Z3823⟩,⟨⟨(R u78 Z485 78),Z5405,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5853 u117 117),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2946 57),(R (R Z7529 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4397 u93 93)⟩,⟨⟨(R u7 Z720 7),Z5502,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1975 u101 101),Z6162,(R Z1975 u101 101),(R Z1975 u101 101)⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),Z4803⟩,⟨⟨(R u84 Z1008 84),(R Z5587 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2294 u100 100),(R Z6424 u99 99),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3546,Z5209⟩⟩,⟨⟨⟨(R Z269 u14 14),Z5344,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1339 u94 94),(R Z5701 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2677,(R Z6856 u99 99),Z2677,Z2677⟩,Z3863⟩,⟨⟨Z550,(R Z5421 u93 93),Z550,Z550⟩,⟨Z1729,Z5872,Z1729,Z1729⟩,⟨(R u121 Z2963 121),(R (R (R Z7649 u28 28) u92 92) u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4495 u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R Z5522 u93 93) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6232 u119 119),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3352,Z4827⟩,⟨⟨Z1049,Z5607,Z1049,Z1049⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6502,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3645,(R Z5235 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5267,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,Z5638,Z1118,Z1118⟩,⟨(R u121 Z2535 121),Z6570,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R u1 Z389 1),Z5366,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5770 u117 117),Z1461,Z1461⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7015 u119 119),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4223⟩,⟨⟨(R Z597 u92 92),(R Z5443 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1821,Z6014,Z1821,Z1821⟩,⟨(R u121 Z3059 121),(R (R (R (R Z7751 u28 28) u92 92) u99 99) u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4707⟩,⟨⟨Z895,(R Z5549 u93 93),Z895,Z895⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u111 111),(R Z6322 u99 99),(R (R u107 (R Z2236 u99 99) 107) u111 111),(R (R u107 (R Z2236 u99 99) 107) u111 111)⟩,Z3424,Z4861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5312,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R Z5662 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2607,(R (R Z6664 u101 101) u111 111),Z2607,Z2607⟩,Z3782⟩,⟨⟨(R Z462 u14 14),(R Z5393 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z5829,(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2878,(R (R (R Z7355 u28 28) u92 92) u99 99),Z2878,Z2878⟩,(R Z4299 u117 117)⟩,⟨⟨(R u78 Z696 78),Z5472,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1897 u39 39),(R Z6080 u101 101),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u126 Z3198 126),Z7813,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4788⟩,⟨⟨(R Z940 u20 20),(R Z5574 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2262,(R Z6374 u99 99),Z2262,Z2262⟩,Z3491,(R Z5196 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5330 u93 93),Z141,Z141⟩,⟨(R u121 Z1271 121),(R (R Z5689 u100 100) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2661 u119 119),(R Z6787 u101 101),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3829⟩,⟨⟨Z499,Z5409,Z499,Z499⟩,⟨(R u1 Z1663 1),(R Z5857 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2950 121),(R (R Z7578 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4411 u93 93)⟩,⟨⟨Z758,(R (R Z5509 u93 93) u100 100),Z758,Z758⟩,⟨(R u104 Z2070 104),Z6176,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3320,(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z5592 u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6448 u119 119),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3572,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5348 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1358,(R Z5705 u100 100),Z1358,Z1358⟩,⟨(R Z2690 u20 20),(R Z6867 u99 99),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3875⟩,⟨⟨Z557,(R Z5426 u93 93),Z557,Z557⟩,⟨Z1744,Z5964,Z1744,Z1744⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7690 u28 28) u92 92) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4571⟩,⟨⟨(R u65 Z843 65),(R (R Z5527 u93 93) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2136,Z6252,Z2136,Z2136⟩,Z3372,Z4833⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5613 u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R Z2427 u39 39) u43 43),Z6520,(R (R Z2427 u39 39) u43 43),(R (R Z2427 u39 39) u43 43)⟩,Z3653,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5287,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u94 94),Z5642,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6592 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨(R u1 Z402 1),Z5370,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5775 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2813 126),(R (R Z7072 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z620 u14 14),(R Z5448 u100 100),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1828,Z6022,Z1828,Z1828⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z7756 u28 28) u92 92) u101 101) u111 111),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4770 u93 93)⟩,⟨⟨(R u84 Z902 84),(R (R Z5562 u93 93) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u111 111),(R Z6340 u111 111),(R (R u107 (R Z2240 u99 99) 107) u111 111),(R (R u107 (R Z2240 u99 99) 107) u111 111)⟩,Z3430,Z4866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1205 u20 20),(R Z5667 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2612,Z6696,Z2612,Z2612⟩,Z3789⟩,⟨⟨(R u78 Z473 78),Z5397,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),Z5836,(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z7449 u28 28) u92 92),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,Z4311⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5491,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6114,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4793⟩,⟨⟨(R u84 Z952 84),(R Z5578 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u107 Z2272 107),(R Z6400 u119 119),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3503,Z5201⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5335 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1288,(R Z5693 u100 100),Z1288,Z1288⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R Z6840 u28 28) u92 92),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,Z3835⟩,⟨⟨(R Z519 u43 43),(R Z5413 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1695 65),Z5861,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2955 121),(R (R Z7593 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4421 u100 100)⟩,⟨⟨(R Z779 u14 14),(R Z5514 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u57 Z2091 57),Z6188,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3325,(R Z4819 u93 93)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z5596 u100 100),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u126 Z2377 126),(R Z6468 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3608,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5352 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1378,(R Z5713 u117 117),Z1378,Z1378⟩,⟨Z2697,(R Z6953 u101 101),Z2697,Z2697⟩,Z3883⟩,⟨⟨Z573,(R Z5430 u93 93),Z573,Z573⟩,⟨Z1757,Z5984,Z1757,Z1757⟩,⟨(R u57 Z3022 57),(R (R (R Z7696 u28 28) u92 92) u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4631⟩,⟨⟨(R u65 Z851 65),(R (R Z5531 u93 93) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6272 u101 101),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3378,Z4837⟩,⟨⟨Z1079,Z5625,Z1079,Z1079⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6536 u28 28) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3665,Z5244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5251 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z5631,Z1088,Z1088⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R (R Z6548 u28 28) u92 92) u101 101),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3707⟩,⟨⟨(R u7 Z335 7),(R Z5358 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1389 u92 92),Z5740,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u84 Z2707 84),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4031⟩,⟨⟨Z581,Z5436,Z581,Z581⟩,⟨(R Z1762 u100 100),Z5994,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z3046 121),(R (R (R Z7742 u28 28) u92 92) u101 101),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4679 u117 117)⟩,⟨⟨Z864,(R (R Z5538 u93 93) u117 117),Z864,Z864⟩,⟨Z2183,Z6296,Z2183,Z2183⟩,Z3386,(R (R Z4845 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5300,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R Z5649 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6622,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3762⟩,⟨⟨(R u65 Z424 65),Z5377,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z5780,Z1553,Z1553⟩,⟨Z2826,(R (R Z7217 u28 28) u92 92),Z2826,Z2826⟩,Z4263⟩,⟨⟨(R u78 Z680 78),(R Z5460 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1839 u40 40),Z6052,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R (R Z7768 u28 28) u92 92) u119 119),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,Z4777⟩,⟨⟨Z907,(R Z5567 u93 93),Z907,Z907⟩,⟨Z2255,Z6358,Z2255,Z2255⟩,Z3446,(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5323 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1223,(R Z5680 u100 100),Z1223,Z1223⟩,⟨Z2626,(R Z6725 u101 101),Z2626,Z2626⟩,Z3805⟩,⟨⟨Z482,Z5402,Z482,Z482⟩,⟨Z1640,Z5850,Z1640,Z1640⟩,⟨(R u57 Z2939 57),(R (R Z7502 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4379 u93 93)⟩,⟨⟨(R u7 Z714 7),Z5496,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1962 104),(R (R Z6132 u28 28) u92 92),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R Z3234 u61 61) u64 64),Z4798⟩,⟨⟨(R u84 Z1002 84),(R (R Z5583 u93 93) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2281,Z6416,Z2281,Z2281⟩,Z3522,Z5206⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5340 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1322,(R (R Z5698 u100 100) u117 117),Z1322,Z1322⟩,⟨Z2671,(R (R Z6846 u28 28) u92 92),Z2671,Z2671⟩,Z3860⟩,⟨⟨Z546,(R Z5418 u93 93),Z546,Z546⟩,⟨Z1723,(R Z5869 u117 117),Z1723,Z1723⟩,⟨(R u121 Z2960 121),(R (R (R Z7645 u28 28) u92 92) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4455 u117 117)⟩,⟨⟨Z803,(R Z5519 u93 93),Z803,Z803⟩,⟨(R u121 Z2117 121),(R Z6212 u101 101),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3339,(R Z4824 u93 93)⟩,⟨⟨Z1041,Z5603,Z1041,Z1041⟩,⟨(R u126 Z2388 126),(R (R Z6494 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3641,(R Z5232 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5255 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,Z5635,Z1108,Z1108⟩,⟨(R u57 Z2515 57),(R (R Z6562 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3713⟩,⟨⟨(R u7 Z340 7),(R Z5362 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1449 30),(R Z5747 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7000 u28 28) u92 92) u119 119),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4207 u100 100)⟩,⟨⟨Z590,Z5440,Z590,Z590⟩,⟨(R Z1788 u39 39),(R Z6002 u99 99),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R (R Z7747 u28 28) u92 92) u119 119),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4695 u117 117)⟩,⟨⟨(R u84 Z891 84),(R Z5545 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2188,(R (R Z6312 u28 28) u92 92),Z2188,Z2188⟩,Z3413,Z4849⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5305,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),(R (R Z5659 u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2596,(R Z6646 u99 99),Z2596,Z2596⟩,Z3776⟩,⟨⟨Z440,Z5381,Z440,Z440⟩,⟨Z1566,Z5787,Z1566,Z1566⟩,⟨Z2834,(R Z7281 u101 101),Z2834,Z2834⟩,Z4283⟩,⟨⟨(R u78 Z689 78),(R Z5469 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1888,Z6068,Z1888,Z1888⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7796 u119 119),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4785 u93 93)⟩,⟨⟨Z915,(R Z5571 u93 93),Z915,Z915⟩,⟨Z2259,Z6366,Z2259,Z2259⟩,Z3472,Z5193⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5327 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5685 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2635,(R Z6758 u101 101),Z2635,Z2635⟩,Z3826⟩,⟨⟨Z486,Z5406,Z486,Z486⟩,⟨(R (R Z1656 u94 94) u128 128),Z5854,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2947 57),(R Z7533 u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z5503 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6164,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3317,Z4807⟩,⟨⟨(R u84 Z1009 84),(R Z5588 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2295,(R Z6428 u101 101),Z2295,Z2295⟩,Z3547,(R Z5210 u100 100)⟩⟩,⟨⟨⟨Z270,Z5345,Z270,Z270⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5702 u100 100) u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2678,Z6859,Z2678,Z2678⟩,Z3864⟩,⟨⟨Z551,(R Z5423 u93 93),Z551,Z551⟩,⟨Z1734,Z5954,Z1734,Z1734⟩,⟨(R u121 Z2964 121),(R (R Z7650 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4531⟩,⟨⟨(R u1 Z817 1),(R (R Z5524 u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6236,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3353,Z4828⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5610,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6506 u99 99),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3647,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5270,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1121,(R Z5639 u117 117),Z1121,Z1121⟩,⟨(R u121 Z2541 121),(R Z6574 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨(R u1 Z392 1),Z5367,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,Z5771,Z1464,Z1464⟩,⟨(R Z2745 u61 61),(R (R Z7016 u99 99) u101 101),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4227⟩,⟨⟨(R Z598 u92 92),(R Z5444 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R (R Z7752 u28 28) u92 92) u99 99),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4719 u117 117)⟩,⟨⟨Z897,(R Z5550 u93 93),Z897,Z897⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u111 111),(R Z6324 u99 99),(R (R u107 (R Z2237 u99 99) 107) u111 111),(R (R u107 (R Z2237 u99 99) 107) u111 111)⟩,Z3425,Z4862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5313 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R Z5664 u100 100),Z1182,Z1182⟩,⟨Z2608,(R Z6668 u101 101),Z2608,Z2608⟩,Z3784⟩,⟨⟨(R u78 Z467 78),Z5394,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1602 u79 79) u93 93),Z5831,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2885,(R (R (R Z7356 u28 28) u92 92) u101 101),Z2885,Z2885⟩,Z4303⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5487,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R u126 Z3204 126),(R Z7828 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4789⟩,⟨⟨(R Z942 u20 20),(R Z5575 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2264 u43 43),Z6386,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3498,Z5197⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5332 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1276 121),(R Z5690 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2662 u99 99) u119 119),(R (R Z6808 u28 28) u92 92),(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,Z3830⟩,⟨⟨Z514,Z5410,Z514,Z514⟩,⟨(R u1 Z1666 1),(R Z5858 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2951 121),(R (R Z7589 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4415 u93 93)⟩,⟨⟨Z765,(R Z5510 u93 93),Z765,Z765⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6178,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3321,(R Z4815 u93 93)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5593 u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6452,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3575,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨Z292,Z5349,Z292,Z292⟩,⟨(R Z1363 u28 28),(R Z5706 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2693,Z6879,Z2693,Z2693⟩,Z3880⟩,⟨⟨Z561,(R (R Z5427 u93 93) u117 117),Z561,Z561⟩,⟨Z1746,Z5968,Z1746,Z1746⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7691 u28 28) u92 92) u101 101),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4585⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2138,(R (R Z6256 u28 28) u92 92),Z2138,Z2138⟩,Z3373,(R Z4834 u117 117)⟩,⟨⟨Z1076,Z5614,Z1076,Z1076⟩,⟨Z2454,(R Z6524 u111 111),Z2454,Z2454⟩,Z3656,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u94 94),(R Z5643 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2556 u117 117),Z6594,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3756⟩,⟨⟨(R u65 Z415 65),Z5371,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5776,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2815 126),(R (R Z7097 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4243⟩,⟨⟨(R Z621 u14 14),(R Z5449 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1832,Z6024,Z1832,Z1832⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z7757 u28 28) u92 92) u101 101),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4771⟩,⟨⟨(R u84 Z903 84),(R Z5563 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u111 111),Z6342,(R (R u107 (R Z2241 u99 99) 107) u111 111),(R (R u107 (R Z2241 u99 99) 107) u111 111)⟩,Z3439,Z4867⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1206,(R (R Z5668 u100 100) u117 117),Z1206,Z1206⟩,⟨Z2613,(R Z6702 u111 111),Z2613,Z2613⟩,Z3795⟩,⟨⟨Z476,Z5398,Z476,Z476⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨(R u104 Z2916 104),(R (R Z7451 u28 28) u92 92),(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R Z4313 u93 93)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5492,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6116,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3211,Z4794⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5579 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u107 Z2274 107),Z6404,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3505,Z5202⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z5336 u93 93) u117 117),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u30 Z1293 30),(R (R Z5694 u100 100) u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2666,(R (R (R Z6841 u28 28) u92 92) u99 99),Z2666,Z2666⟩,Z3837⟩,⟨⟨Z522,(R Z5414 u117 117),Z522,Z522⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z5864 u117 117),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R u121 Z2956 121),(R (R (R Z7594 u28 28) u92 92) u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4423 u100 100)⟩,⟨⟨(R Z780 u14 14),(R Z5515 u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u57 Z2100 57),Z6192,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3326,(R Z4820 u93 93)⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R Z5597 u100 100),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u126 Z2380 126),(R Z6472 u101 101),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3613,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5353 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1379,Z5715,Z1379,Z1379⟩,⟨(R u84 Z2699 84),(R (R Z6961 u28 28) u92 92),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3885⟩,⟨⟨Z574,(R Z5431 u100 100),Z574,Z574⟩,⟨Z1758,Z5986,Z1758,Z1758⟩,⟨(R u57 Z3029 57),(R (R Z7733 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4633 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5532 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6284 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3380,(R Z4839 u100 100)⟩,⟨⟨(R u30 Z1081 30),Z5626,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6538 u28 28) u92 92),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3671,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5252 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1090 30),Z5632,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2507,(R (R Z6554 u28 28) u92 92),Z2507,Z2507⟩,Z3708⟩,⟨⟨(R u7 Z336 7),(R (R Z5359 u100 100) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1390 u92 92),Z5741,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u84 Z2710 84),(R (R (R Z6995 u28 28) u92 92) u101 101),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z4191⟩,⟨⟨Z583,Z5437,Z583,Z583⟩,⟨(R Z1764 u100 100),Z5996,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7744 u28 28) u92 92),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4683⟩,⟨⟨Z882,(R Z5539 u93 93),Z882,Z882⟩,⟨Z2185,Z6300,Z2185,Z2185⟩,Z3388,(R Z4846 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5301,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),Z5651,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6626 u119 119),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R u65 Z427 65),(R Z5378 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,Z5782,Z1554,Z1554⟩,⟨Z2827,(R (R (R Z7251 u28 28) u92 92) u101 101),Z2827,Z2827⟩,(R Z4267 u100 100)⟩,⟨⟨(R u78 Z683 78),Z5463,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1843 u40 40),Z6060,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7770 u101 101),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4778⟩,⟨⟨Z908,(R (R Z5568 u93 93) u117 117),Z908,Z908⟩,⟨Z2256,Z6360,Z2256,Z2256⟩,Z3469,Z4891⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5324,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1226 84),(R Z5681 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2631,(R (R Z6738 u28 28) u92 92),Z2631,Z2631⟩,Z3806⟩,⟨⟨(R u78 Z483 78),Z5403,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5851,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u57 Z2940 57),(R (R (R Z7525 u28 28) u92 92) u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4383 u93 93)⟩,⟨⟨(R u7 Z716 7),Z5498,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1963 104),Z6136,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),Z4800⟩,⟨⟨(R u84 Z1003 84),(R Z5585 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2284,Z6418,Z2284,Z2284⟩,Z3524,Z5207⟩⟩,⟨⟨⟨Z247,Z5341,Z247,Z247⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5699 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2672,(R (R (R Z6847 u28 28) u92 92) u119 119),Z2672,Z2672⟩,Z3861⟩,⟨⟨Z547,(R (R Z5419 u93 93) u100 100),Z547,Z547⟩,⟨Z1724,(R Z5870 u117 117),Z1724,Z1724⟩,⟨(R u121 Z2961 121),(R (R (R Z7646 u28 28) u92 92) u101 101),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4471 u100 100)⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z5520 u93 93),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u121 Z2119 121),(R Z6224 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341,(R Z4825 u93 93)⟩,⟨⟨Z1044,(R Z5604 u117 117),Z1044,Z1044⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6496 u28 28) u92 92),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3642,(R Z5233 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5256 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z5636,Z1114,Z1114⟩,⟨(R u57 Z2518 57),(R (R (R Z6566 u28 28) u92 92) u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3725⟩,⟨⟨(R u7 Z342 7),Z5363,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1450 30),(R Z5749 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7003 u101 101),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4211⟩,⟨⟨(R Z593 u92 92),Z5441,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1791 u39 39) u43 43),(R Z6004 u99 99),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u121 Z3057 121),(R (R (R (R Z7748 u28 28) u92 92) u99 99) u101 101),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4699⟩,⟨⟨(R u84 Z892 84),(R (R Z5547 u93 93) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 Z2219 107),Z6316,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3415,Z4853⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5307 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z5660 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2598,(R (R Z6652 u99 99) u119 119),Z2598,Z2598⟩,Z3778⟩,⟨⟨Z456,Z5390,Z456,Z456⟩,⟨Z1574,Z5788,Z1574,Z1574⟩,⟨Z2836,(R (R Z7322 u28 28) u92 92),Z2836,Z2836⟩,Z4291⟩,⟨⟨(R u78 Z691 78),Z5470,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1893 u39 39),Z6070,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7799 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4786⟩,⟨⟨Z917,(R Z5572 u93 93),Z917,Z917⟩,⟨Z2260,Z6368,Z2260,Z2260⟩,Z3488,(R Z5194 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5328 u93 93) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5687 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2643,(R (R Z6769 u28 28) u92 92),Z2643,Z2643⟩,Z3827⟩,⟨⟨Z490,Z5407,Z490,Z490⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5855,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7554 u101 101) u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z5505 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6168 u119 119),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3318,Z4810⟩,⟨⟨(R u84 Z1012 84),(R Z5590 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2310,Z6436,Z2310,Z2310⟩,Z3550,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R Z272 u14 14),Z5346,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1341,(R (R Z5703 u100 100) u117 117),Z1341,Z1341⟩,⟨Z2680,Z6861,Z2680,Z2680⟩,Z3866⟩,⟨⟨Z553,(R Z5424 u93 93),Z553,Z553⟩,⟨Z1735,Z5956,Z1735,Z1735⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7652,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4535⟩,⟨⟨(R u1 Z823 1),(R (R Z5525 u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2126 121),Z6244,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355,Z4830⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5611,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2404,(R Z6508 u99 99),Z2404,Z2404⟩,Z3649,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5275,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1123 u94 94),Z5640,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6576 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩,⟨⟨(R u1 Z398 1),Z5368,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1473 u61 61),Z5772,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2809 126),(R (R Z7019 u99 99) u111 111),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4231⟩,⟨⟨Z599,(R Z5446 u100 100),Z599,Z599⟩,⟨Z1826,(R Z6018 u111 111),Z1826,Z1826⟩,⟨Z3071,(R (R (R (R Z7753 u28 28) u92 92) u99 99) u119 119),Z3071,Z3071⟩,Z4727⟩,⟨⟨Z899,(R Z5560 u93 93),Z899,Z899⟩,⟨(R (R u107 Z2238 107) u111 111),(R Z6326 u101 101),(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,Z3427,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5314,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1203 u20 20),(R Z5665 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2610,(R (R Z6672 u101 101) u119 119),Z2610,Z2610⟩,Z3786⟩,⟨⟨Z469,Z5395,Z469,Z469⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R Z5832 u117 117),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z7413 u28 28) u92 92),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,Z4307⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5488,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1931,(R Z6100 u119 119),Z1931,Z1931⟩,⟨(R u126 Z3205 126),(R Z7851 u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4791⟩,⟨⟨Z943,(R Z5576 u93 93),Z943,Z943⟩,⟨(R u107 Z2269 107),(R Z6390 u111 111),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3500,Z5198⟩⟩,⟨⟨⟨Z163,(R Z5333 u93 93),Z163,Z163⟩,⟨(R u121 Z1277 121),(R Z5691 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2663 u99 99),(R (R Z6819 u28 28) u92 92),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3831⟩,⟨⟨(R Z515 u43 43),Z5411,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1672 1),(R Z5859 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2952 121),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4417 u93 93)⟩,⟨⟨Z776,(R Z5511 u93 93),Z776,Z776⟩,⟨Z2083,Z6180,Z2083,Z2083⟩,Z3322,(R Z4816 u93 93)⟩,⟨⟨(R u84 Z1019 84),(R (R Z5594 u100 100) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6456 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3579,(R Z5224 u93 93)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5350,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1364 u28 28),(R Z5707 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2694,(R Z6911 u101 101),Z2694,Z2694⟩,Z3881⟩,⟨⟨Z564,(R Z5428 u93 93),Z564,Z564⟩,⟨Z1755,Z5974,Z1755,Z1755⟩,⟨(R u57 Z3019 57),(R (R Z7693 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4587⟩,⟨⟨(R u65 Z847 65),(R (R Z5529 u93 93) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2151,Z6260,Z2151,Z2151⟩,Z3375,Z4835⟩,⟨⟨Z1077,Z5615,Z1077,Z1077⟩,⟨Z2461,Z6526,Z2461,Z2461⟩,Z3661,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5297,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u94 94),Z5644,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2560,Z6596,Z2560,Z2560⟩,Z3758⟩,⟨⟨(R u65 Z418 65),Z5372,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5777,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2816 126),(R (R (R Z7131 u28 28) u92 92) u101 101),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4247⟩,⟨⟨(R Z623 u14 14),(R Z5451 u100 100),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1833,(R Z6028 u119 119),Z1833,Z1833⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z7758 u28 28) u92 92) u101 101) u119 119),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4772 u100 100)⟩,⟨⟨(R u84 Z904 84),(R Z5564 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2242,(R Z6348 u119 119),Z2242,Z2242⟩,Z3441,Z4883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1207 u20 20),(R Z5669 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2619,(R Z6704 u111 111),Z2619,Z2619⟩,Z3799⟩,⟨⟨(R u78 Z478 78),(R Z5399 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u30 Z1608 30),Z5842,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u104 Z2920 104),(R Z7455 u101 101),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u7 Z707 7),Z5493,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6120,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3231,(R Z4795 u117 117)⟩,⟨⟨(R u84 Z997 84),(R Z5580 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z2275 107),Z6408,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3517,Z5203⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5337 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1296,(R Z5695 u100 100),Z1296,Z1296⟩,⟨Z2667,(R (R (R Z6842 u28 28) u92 92) u101 101),Z2667,Z2667⟩,Z3854⟩,⟨⟨(R u107 Z529 107),Z5415,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1712,(R Z5865 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2957 121),(R (R Z7595 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4445⟩,⟨⟨(R u78 Z796 78),(R Z5516 u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u57 Z2102 57),(R (R Z6196 u28 28) u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3333,(R Z4821 u93 93)⟩,⟨⟨Z1023,Z5598,Z1023,Z1023⟩,⟨(R u126 Z2382 126),(R Z6484 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3620,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5355 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1384,(R Z5734 u117 117),Z1384,Z1384⟩,⟨(R u84 Z2701 84),(R Z6965 u101 101),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z3995 u93 93)⟩,⟨⟨Z576,Z5432,Z576,Z576⟩,⟨(R Z1759 u100 100),Z5988,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z3031 57),(R (R (R Z7735 u28 28) u92 92) u101 101),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4655⟩,⟨⟨(R u65 Z854 65),(R Z5534 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6288,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3382,(R Z4841 u100 100)⟩,⟨⟨Z1082,Z5627,Z1082,Z1082⟩,⟨(R u104 Z2491 104),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3672,Z5246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5253 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,Z5633,Z1103,Z1103⟩,⟨(R u57 Z2509 57),(R (R Z6556 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨(R u7 Z337 7),(R Z5360 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u92 92),Z5742,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2713 u100 100),(R (R Z6997 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩,(R Z4199 u93 93)⟩,⟨⟨Z585,Z5438,Z585,Z585⟩,⟨Z1768,Z5998,Z1768,Z1768⟩,⟨(R u121 Z3048 121),(R (R (R Z7745 u28 28) u92 92) u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4689⟩,⟨⟨(R Z885 u20 20),(R Z5541 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2186,Z6304,Z2186,Z2186⟩,Z3390,(R Z4847 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5303 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z5652,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6632 u99 99) u101 101),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3764⟩,⟨⟨(R u65 Z430 65),Z5379,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5783 u117 117),Z1557,Z1557⟩,⟨Z2829,(R (R Z7253 u28 28) u92 92),Z2829,Z2829⟩,Z4271⟩,⟨⟨(R u78 Z685 78),Z5466,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1844 u40 40),(R (R Z6062 u28 28) u92 92),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z3121 u92 92),(R Z7775 u119 119),(R Z3121 u92 92),(R Z3121 u92 92)⟩,Z4782⟩,⟨⟨Z909,(R Z5569 u93 93),Z909,Z909⟩,⟨Z2257,(R (R Z6362 u28 28) u92 92),Z2257,Z2257⟩,Z3470,Z4893⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5325,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5682 u100 100),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2632,(R Z6742 u101 101),Z2632,Z2632⟩,Z3808⟩,⟨⟨(R u78 Z484 78),(R Z5404 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5852,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2945 57),(R (R Z7527 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4391 u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z5499 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1966 104),(R Z6148 u101 101),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R Z3260 u111 111) u128 128),(R Z4801 u100 100)⟩,⟨⟨(R u84 Z1006 84),(R Z5586 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2287,Z6420,Z2287,Z2287⟩,Z3545,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5342,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5700 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2674,(R Z6850 u101 101),Z2674,Z2674⟩,Z3862⟩,⟨⟨Z548,(R Z5420 u93 93),Z548,Z548⟩,⟨Z1726,(R Z5871 u117 117),Z1726,Z1726⟩,⟨(R u121 Z2962 121),(R (R Z7648 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4483 u100 100)⟩,⟨⟨Z811,(R (R Z5521 u93 93) u100 100),Z811,Z811⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6226,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3351,(R Z4826 u100 100)⟩,⟨⟨Z1046,Z5605,Z1046,Z1046⟩,⟨(R u126 Z2391 126),Z6500,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644,(R Z5234 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5257 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1115,Z5637,Z1115,Z1115⟩,⟨(R u57 Z2521 57),(R (R (R Z6568 u28 28) u92 92) u119 119),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3733⟩,⟨⟨Z387,Z5365,Z387,Z387⟩,⟨(R u30 Z1455 30),Z5768,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7010 u101 101),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4215⟩,⟨⟨(R Z595 u92 92),Z5442,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1820,(R Z6008 u101 101),Z1820,Z1820⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4703⟩,⟨⟨(R u84 Z894 84),(R Z5548 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u107 Z2225 107),Z6318,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3422,Z4857⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5309 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R Z5661 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2602,(R (R Z6662 u101 101) u111 111),Z2602,Z2602⟩,Z3780⟩,⟨⟨(R Z461 u14 14),Z5391,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1586,(R Z5828 u117 117),Z1586,Z1586⟩,⟨Z2838,(R (R Z7354 u28 28) u92 92),Z2838,Z2838⟩,Z4295⟩,⟨⟨(R u78 Z693 78),Z5471,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1894 u39 39),(R Z6074 u99 99),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z3197 126),(R Z7801 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4787 u100 100)⟩,⟨⟨(R Z938 u20 20),(R (R Z5573 u93 93) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2261,Z6370,Z2261,Z2261⟩,Z3489,Z5195⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5329 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5688 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2660 u99 99) u119 119),(R (R Z6783 u28 28) u92 92),(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,Z3828⟩,⟨⟨Z493,(R Z5408 u117 117),Z493,Z493⟩,⟨Z1659,Z5856,Z1659,Z1659⟩,⟨(R u121 Z2949 121),(R (R Z7568 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u7 Z725 7),Z5508,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6172,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3319,(R Z4813 u93 93)⟩,⟨⟨(R u84 Z1015 84),(R Z5591 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2313,(R Z6440 u111 111),Z2313,Z2313⟩,Z3564,Z5221⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5347,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1352,(R (R Z5704 u100 100) u117 117),Z1352,Z1352⟩,⟨Z2683,(R Z6865 u99 99),Z2683,Z2683⟩,Z3868⟩,⟨⟨Z555,(R Z5425 u93 93),Z555,Z555⟩,⟨Z1743,Z5960,Z1743,Z1743⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7689 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4543⟩,⟨⟨(R u65 Z840 65),(R (R Z5526 u93 93) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2128 121),Z6248,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3359,Z4832⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5612,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2411,(R Z6512 u101 101),Z2411,Z2411⟩,Z3651,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5276,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u94 94),Z5641,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6580 u101 101),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨(R u1 Z401 1),(R Z5369 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5773,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2812 126),(R (R Z7043 u28 28) u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4235⟩,⟨⟨Z615,(R Z5447 u100 100),Z615,Z615⟩,⟨Z1827,(R Z6020 u111 111),Z1827,Z1827⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R (R Z7755 u28 28) u92 92) u101 101),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4768⟩,⟨⟨(R u84 Z901 84),(R Z5561 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6328 u101 101),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3428,Z4865⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5315 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1204 u20 20),(R Z5666 u100 100),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2611,Z6694,Z2611,Z2611⟩,Z3787⟩,⟨⟨(R u78 Z472 78),Z5396,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z5834 u117 117),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R (R Z7447 u28 28) u92 92) u101 101),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4309⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5490 u117 117),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6112,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u126 Z3207 126),Z4792⟩,⟨⟨(R u84 Z945 84),(R (R Z5577 u93 93) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z2271 107),Z6394,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3501,Z5200⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5334 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1282 u93 93),(R Z5692 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2664 u99 99) u119 119),(R (R Z6829 u28 28) u92 92),(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,Z3833⟩,⟨⟨(R Z518 u43 43),(R Z5412 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1694 65),Z5860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2954 121),(R (R (R Z7591 u28 28) u92 92) u101 101),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4419 u93 93)⟩,⟨⟨Z777,(R Z5513 u93 93),Z777,Z777⟩,⟨(R u57 Z2089 57),Z6184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323,(R Z4818 u93 93)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z5595 u100 100),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R Z2342 u101 101) u111 111),Z6460,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3591,(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5351,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1365 u28 28),Z5710,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u84 Z2696 84),(R Z6925 u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3882⟩,⟨⟨(R Z569 u28 28),(R Z5429 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1756,Z5980,Z1756,Z1756⟩,⟨(R u57 Z3020 57),(R (R Z7695 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4623⟩,⟨⟨(R u65 Z849 65),(R (R Z5530 u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6268 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3376,Z4836⟩,⟨⟨(R u30 Z1078 30),Z5616,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6532 u119 119),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3663,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5298,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),Z5646,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2576,(R Z6600 u119 119),Z2576,Z2576⟩,Z3759⟩,⟨⟨(R u65 Z421 65),Z5375,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5778,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2818 126),(R (R Z7133 u28 28) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4255⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5452 u100 100),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1834,Z6040,Z1834,Z1834⟩,⟨Z3105,(R (R Z7764 u28 28) u92 92),Z3105,Z3105⟩,Z4774⟩,⟨⟨(R u84 Z905 84),(R Z5565 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2253,Z6352,Z2253,Z2253⟩,Z3443,Z4887⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5321,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1219 84),(R Z5670 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2620,(R (R Z6708 u111 111) u119 119),Z2620,Z2620⟩,Z3801⟩,⟨⟨(R u78 Z479 78),Z5400,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1614,Z5844,Z1614,Z1614⟩,⟨(R u104 Z2923 104),(R (R Z7476 u101 101) u111 111),(R u104 Z2923 104),(R u104 Z2923 104)⟩,Z4347⟩,⟨⟨(R u7 Z710 7),Z5494,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6124,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R (R Z3232 u61 61) u64 64),Z4796⟩,⟨⟨(R u84 Z999 84),(R (R Z5581 u93 93) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z2278 107),(R (R Z6410 u28 28) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3519,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5338 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1305 30),(R Z5696 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2668,(R (R Z6844 u28 28) u92 92),Z2668,Z2668⟩,Z3858⟩,⟨⟨(R u107 Z535 107),Z5416,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1715,Z5866,Z1715,Z1715⟩,⟨(R u121 Z2958 121),(R (R (R Z7596 u28 28) u92 92) u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4447⟩,⟨⟨(R u78 Z797 78),(R (R Z5517 u93 93) u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6200,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3335,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z1030,Z5600,Z1030,Z1030⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6488,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3632,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z5356 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1385,Z5736,Z1385,Z1385⟩,⟨Z2703,(R (R Z6972 u28 28) u92 92),Z2703,Z2703⟩,Z4023⟩,⟨⟨Z577,Z5433,Z577,Z577⟩,⟨(R Z1760 u100 100),(R (R Z5990 u28 28) u92 92),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z3033 57),(R (R (R Z7740 u28 28) u92 92) u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4667⟩,⟨⟨(R u65 Z856 65),(R Z5535 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2177,(R Z6292 u119 119),Z2177,Z2177⟩,Z3384,(R Z4842 u100 100)⟩,⟨⟨(R u30 Z1084 30),(R Z5628 u117 117),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u104 Z2495 104),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3675,(R Z5248 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24326 ok24326)
