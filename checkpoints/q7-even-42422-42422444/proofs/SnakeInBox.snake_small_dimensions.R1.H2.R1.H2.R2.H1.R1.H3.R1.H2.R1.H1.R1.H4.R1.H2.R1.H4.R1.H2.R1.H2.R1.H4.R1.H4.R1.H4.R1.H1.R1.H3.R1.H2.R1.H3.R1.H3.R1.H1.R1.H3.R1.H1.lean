import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32373 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654517784) (lf 7453367404769078444074) (lf 90117)) (node (lf 3557072901) (lf 774704902646890524) (lf 3557072901) (lf 3557072901)) (node (lf 1679437) (lf 1026920777310273590) (lf 1679437) (lf 1679437)) (node (lf 15906726117) (lf 118757591285786) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293049477) (lf 100064618610742) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 8412697168098940895260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 8633995066380284166208) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 118760544075846) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 117656804655190) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 8634031084182186917932) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882121) (lf 1117021358502264904) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457321) (lf 6789095454835348815892) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397525) (lf 918834384642424856) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 981901273039798324) (lf 15235342531) (lf 15235342531)) (node (lf 6510288929) (lf 16443179064) (lf 6510288929) (lf 6510288929)) (node (lf 3440987) (lf 8191093043734633545754) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 1026906486276390940) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 1116978477548339228) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871693) (lf 9150449853951027707962) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 11006361636) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302667) (lf 1026922978950807610) (lf 1302667) (lf 1302667)) (node (lf 3288719405) (lf 94562832252972) (lf 3288719405) (lf 3288719405)) (node (lf 1531272257522401300) (lf 8412697187890150195264) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16510730462) (lf 5682272791614206427148) (lf 16510730462) (lf 16510730462))) (node (node (lf 819742003734659206) (lf 128652189450336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120639541) (lf 8634112148975479734316) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221012) (lf 9150611993433217990732) (lf 136354006221012) (lf 136354006221012)) (node (lf 3424565) (lf 7674584206371291693076) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 954868679756480536) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 126450683084852) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542276) (lf 90169349013516) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391851) (lf 909815090625626144) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 7896071240443822080028) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 8043744288718243676218) (lf 6376005711) (lf 6376005711)) (node (lf 130857723101360) (lf 101166478721066) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5436219409) (lf 116557561364552) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 837764093523214380) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 981896874993221704) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 7231844329804901122060) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210772) (lf 963856087935844376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1414164371814629402) (lf 918836583665713204) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253867210) (lf 9150639019429028773972) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 5903651740395191353366) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 1026932871938015256) (lf 53328528777241) (lf 53328528777241)) (node (lf 47834058006599) (lf 864791190456238134) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400238163494748198) (lf 96766955749396) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3449251) (lf 7453277329477995986980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1400971) (lf 128651921014836) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 8412634117704157593628) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 9150620990736868098106) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 118759604551736) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 1035940073810214988) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 918828887084433452) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1053959967663112264) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293463) (lf 7453313345080875483148) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 100059182432280) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288670369) (lf 112155286896692) (lf 106115288670369) (lf 106115288670369)) (node (lf 52232909938767) (lf 8486529214475047567450) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440973) (lf 747680005676646422) (lf 3440973) (lf 3440973))) (node (node (lf 2886000675) (lf 119853210615832) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061658452038) (lf 8412634131997808754742) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1925227) (lf 101165136543766) (lf 1925227) (lf 1925227)) (node (lf 9328558104) (lf 7231952430489609371686) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 286739) (lf 136348770959384) (lf 891813885987242040) (lf 286739)) (node (lf 125905692565637) (lf 8633850931400998748188) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 8486529194683838267446) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 101165807632416) (lf 1941709) (lf 1941709))) (node (node (lf 7526974222789667537028) (lf 1035927978913873974) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 1035913683048071196) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 954868680561950784) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 130855440597066) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 1117010364661170262) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339772813337) (lf 8486466138791496826924) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769429) (lf 963882476886474828) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244331) (lf 6272613642368306118676) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230797) (lf 100062001020952) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1053958868151468084) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 16443375696) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 7674611231267590848538) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 819749699509993516) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 7822239228152575868956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 981886979388538938) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943847) (lf 114360215797796) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433735) (lf 954868683447631936) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 981879282806980652) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1026926274868412480) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510730462) (lf 6493929530858903093260) (lf 16510730462) (lf 16510730462))) (node (node (lf 7896026205551422750854) (lf 1035953267949748324) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120639513) (lf 100060390408244) (lf 8120639513) (lf 8120639513)) (node (lf 52232909840411) (lf 8412679184486756958292) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 6494019607249497178132) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 1026926274868150296) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 1117018059967332404) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848296484) (lf 9395748876) (lf 195719848296484) (lf 195719848296484)) (node (lf 3285391) (lf 6789149506826970382372) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 102263909990452) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 8486367050803601473564) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 9150548933142830039098) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 101166881374256) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 9060483144) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 837764095133827116) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1053954470104891464) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7453223273088327909388) (lf 3162383) (lf 3162383))) (node (node (lf 32437539397651) (lf 1035913683047514136) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550815898) (lf 1053944574500094004) (lf 12550815898) (lf 12550815898)) (node (lf 999919527894007962) (lf 1026938369496318038) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227973) (lf 8191048005539336503318) (lf 3227973) (lf 3227973))) (node (node (lf 87046200935750735069642768) (lf 981901273039798296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 918834384642572342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007335) (lf 108861583835156) (lf 15504007335) (lf 15504007335)) (node (lf 3187075) (lf 7453313358275015016484) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217707533) (lf 136347495333899) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351104630041640972) (lf 954848889352650780) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388905489) (lf 963875879145504832) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007269) (lf 13556596798) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 963886877550231636) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1026915279751938092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1035947767908483144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162395) (lf 7674728317161321299980) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539944263818) (lf 112155286732824) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115221553312) (lf 6443040820) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967070927) (lf 9150639022727563657306) (lf 14967070927) (lf 14967070927)) (node (lf 3178833) (lf 7305739397988488773654) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 125351037239320) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 954863183003811894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 111060741341206) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 9060286488) (lf 891803990382592038) (lf 9060286488) (lf 9060286488))))) (node (node (node (node (lf 1138821) (lf 837755301926486044) (lf 7969885253729721565240) (lf 1138821)) (node (lf 125355399856260) (lf 85766739230748) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920055308) (lf 864793387868880954) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906480301) (lf 111061412429856) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 864793392365174842) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 8634103132980131954716) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 9150539929242110165056) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264353848) (lf 122060286967896) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1237015) (lf 1035947770391609434) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 8486484153190006341676) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865689) (lf 8412697194487219961932) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391789) (lf 7674566191972782178324) (lf 3391789) (lf 3391789))) (node (node (lf 121506572181645) (lf 981886979388424216) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 1035945568885194804) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 1103475378200330276) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 7674728324857902694426) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 954857688331354156) (lf 4630618117) (lf 4630618117)) (node (lf 3825606693) (lf 8486322014807327686684) (lf 3825606693) (lf 3825606693)) (node (lf 8117504253868195217548) (lf 1053944574500208698) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960177) (lf 101166210285606) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695919) (lf 105562445185088) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 1116987273641361452) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 8486529200181396406336) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 6125012663782550487052) (lf 3162371) (lf 3162371))) (node (node (lf 31338296188951) (lf 1117021359509012586) (lf 31338296188951) (lf 31338296188951)) (node (lf 136352328261814) (lf 981884780365135924) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 8412697198885266473044) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391803) (lf 7453277320681902964756) (lf 3391803) (lf 3391803))) (node (node (lf 10805829787) (lf 116553870278680) (lf 10805829787) (lf 10805829787)) (node (lf 954875284410613892) (lf 837769591081353270) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 114358605185036) (lf 15906676933) (lf 15906676933)) (node (lf 3391859) (lf 7969741127546529169444) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 117653515960331) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 954848888547246108) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 9150566947541339553850) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 111062486171696) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 136348502523976) (lf 1204243) (lf 1204243)) (node (lf 1387139475112869924) (lf 7527136367765052981292) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110882003) (lf 116554675683400) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293455) (lf 7453232280287582666764) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 864785690750451736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 954868679756480564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 8486529212276024311894) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 7453205264187376533526) (lf 3342663) (lf 3342663))) (node (node (lf 88521290514576) (lf 1053958868151468056) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035945575395639430) (lf 100062001168438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 122055723565076) (lf 16577781959) (lf 16577781959)) (node (lf 9059893259) (lf 7674728330355460833316) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 80999653353768227677749252) (lf 100064886849590) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 9150539909450900865052) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448525) (lf 1035933474257174592) (lf 14027448525) (lf 14027448525)) (node (lf 8121147479) (lf 108864805060676) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 116557561462868) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 8412634126500250615852) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 126450683084872) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 6051207677487115059220) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236565) (lf 6442876952) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570617411) (lf 136347495497780) (lf 5570617411) (lf 5570617411)) (node (lf 1004422578034032798) (lf 1053968763756265568) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391829) (lf 6051252716781923729434) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 1035953265466703896) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 8043744286519220420662) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411765419) (lf 87971265249306) (lf 131407411765419) (lf 131407411765419)) (node (lf 116557292929048) (lf 7674728331454972461094) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 1204359) (lf 963856091493089308) (lf 1204359) (lf 1204359)) (node (lf 6912532515) (lf 85768349843484) (lf 6912532515) (lf 6912532515)) (node (lf 121509793849541) (lf 864793389479493690) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648378493358686254) (lf 91270471270436) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187975) (lf 981886982677020730) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 9150638988642703196188) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 8486466149786613104704) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007261) (lf 6789068428839538032652) (lf 2007261) (lf 2007261))) (node (node (lf 84023517438318590189256710) (lf 125353386082400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 1053936877919010860) (lf 4362543157) (lf 4362543157)) (node (lf 66526426767385) (lf 1035940071327137868) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178801) (lf 6493992585651732906004) (lf 3178801) (lf 3178801))) (node (node (lf 990878240020267148) (lf 1053944574500093976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 1026940568519524404) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 81373255860236) (lf 15772442819) (lf 15772442819)) (node (lf 3408231) (lf 7674611234566125731872) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 94564442800139) (lf 11074117765) (lf 11074117765)) (node (lf 162731479400484) (lf 7896044218846057807900) (lf 162731479400484) (lf 162731479400484)) (node (lf 8707854109071898083468) (lf 7896161328929044070458) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941713) (lf 111061815083046) (lf 1941713) (lf 1941713))) (node (node (lf 3288473613) (lf 112159514787912) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 819749696624312364) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 9150620994035402981440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326211) (lf 7453178237092054122508) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233365) (lf 819740897712504856) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 1053942375476805684) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1053958868151566420) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162431) (lf 972858889278570516) (lf 3162431) (lf 3162431))) (node (node (lf 14966579355) (lf 128649974579224) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839556) (lf 7527136373262611120182) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892455) (lf 87970862596116) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 7453250307880231714852) (lf 3252619) (lf 3252619)))) (node (node (node (lf 352267) (lf 9060483124) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 1026906483658915868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 1116994970223116346) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 107764488110136) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 981896878281670732) (lf 5570224147) (lf 5570224147)) (node (lf 1387139475112755220) (lf 864785692898099244) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653084887) (lf 1117009263874179144) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162391) (lf 7674611223571009454092) (lf 3162391) (lf 3162391))) (node (node (lf 120407194837147) (lf 94564442800152) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 1026926274868150324) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1026940568519573594) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 6493992586751244533782) (lf 3162443) (lf 3162443))) (node (node (lf 105563922071696) (lf 1026938369496236056) (lf 105563922071696) (lf 105563922071696)) (node (lf 48933166964805) (lf 1116992771199664182) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999717) (lf 90170020102166) (lf 16711999717) (lf 16711999717)) (node (lf 85770966892568) (lf 7231889380094826070054) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 112709673787525) (lf 954863185889493046) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 8486466129995403804700) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 8043699256020504772672) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 122058944790596) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465157) (lf 1053958870366240852) (lf 29139004465157) (lf 29139004465157)) (node (lf 828762948696850582) (lf 8043735273822407524396) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48934106603545) (lf 1053967664244621384) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244321) (lf 5903651739295679725588) (lf 3244321) (lf 3244321))) (node (node (lf 1279039888305635348) (lf 136347495333912) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 1026932871938015284) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 9150639028225121796196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 7231844337501482516506) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 1117019159478976536) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 9150548930943806783542) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071986469458493610) (lf 10335272986) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 119856096296984) (lf 7969786166841337839658) (lf 119856096296984) (lf 119856096296984)))))) (node (node (node (node (node (lf 155653) (lf 126452897726488) (lf 7674728333653995716650) (lf 155653)) (node (lf 6778429477) (lf 7822194192156302082076) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921925) (lf 1035927976699232310) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726093) (lf 90170691190816) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552835717) (lf 100064887046198) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 8486484144393913319452) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 9150503900445091135552) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 114362765934666) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670533) (lf 117657073090646) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 9150539918246993887276) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 7896161338824648720460) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522857) (lf 7231817312605183361044) (lf 3522857) (lf 3522857))) (node (node (lf 88521223397517) (lf 954863182198259736) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 116554675683380) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 16443277380) (lf 6510223393) (lf 6510223393)) (node (lf 3473755) (lf 7453232287984164061210) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597579) (lf 1053928084040663068) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 7084369465202851627036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 918836583665827898) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958119) (lf 107763145932836) (lf 1958119) (lf 1958119))) (node (node (lf 1433739) (lf 1035930178205564986) (lf 1433739) (lf 1433739)) (node (lf 4362477613) (lf 918828887084269612) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237843) (lf 8486484164185122619456) (lf 121510599237843) (lf 121510599237843)) (node (lf 2015470) (lf 5903633720499123699724) (lf 2015470) (lf 2015470))) (node (node (lf 963857191810515078) (lf 136348502524000) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279119897) (lf 9150620983040286703660) (lf 66524279119897) (lf 66524279119897)) (node (lf 16644776150) (lf 9150621000632472748108) (lf 16644776150) (lf 16644776150)) (node (lf 3473717) (lf 7969732111551181389844) (lf 3473717) (lf 3473717))) (node (node (lf 6375612447) (lf 963875879145439256) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 128649974775860) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542244) (lf 93467883945996) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441003) (lf 7969876233336327274528) (lf 3441003) (lf 3441003)))) (node (node (node (lf 882795696851353733) (lf 1116987274916986924) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90067113590792198824411146) (lf 8043645193033766928412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 963872581281824826) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 11409014826) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 117656804573256) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 7527109346167288709164) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 112156629106760) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 6125057699778824273932) (lf 3195149) (lf 3195149))) (node (node (lf 10330573028832560988180) (lf 981870486713761816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1414162721943142426) (lf 981886979388424244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867162) (lf 981902372954128470) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 6051225692985136201750) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 1035940071326973976) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 8412580088802280210486) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012120989734) (lf 101165002326036) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473785) (lf 7969786163542802956324) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1663115) (lf 128652189450292) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 9150503880653881835548) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 9150639005135377612858) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 130854232637496) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 1053954472319729740) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 954857684640268332) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1117010363385823304) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408153) (lf 7674674273965792755724) (lf 3408153) (lf 3408153))) (node (node (lf 120409073868947) (lf 102258474123288) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953518256) (lf 116553870278708) (lf 12953518256) (lf 12953518256)) (node (lf 122610245099727) (lf 9150612001129799385178) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457357) (lf 7453232285785140805654) (lf 3457357) (lf 3457357))) (node (node (lf 3422904355) (lf 1026940568519524376) (lf 3422904355) (lf 3422904355)) (node (lf 1477229061658452036) (lf 9150503894947532996662) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 61030076604459) (lf 10066837526) (lf 61030076604459) (lf 61030076604459)) (node (lf 100064618266648) (lf 7305739406784581795878) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 548883) (lf 774704907143184412) (lf 999900278654746680) (lf 548883)) (node (lf 94569074278532) (lf 9150359765465805717532) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104516) (lf 9150611981338590085174) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1941677) (lf 10737926176) (lf 1941677) (lf 1941677))) (node (node (lf 7527046280383705464964) (lf 1053942377691824182) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 1053928081825988636) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 8412670166292385923136) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 118761215164496) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 119855827910746) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136309) (lf 9150548925446248644652) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332377) (lf 8486466156383682871372) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260715) (lf 6789122476433113088020) (lf 3260715) (lf 3260715))) (node (node (lf 88521223348365) (lf 1116992771199516696) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734143692867) (lf 1117009263874179124) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181492323) (lf 16443441240) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 8191120065332397817882) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7158066364012550996100) (lf 837764098019508268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653861) (lf 7896026204447548293148) (lf 3288653861) (lf 3288653861)) (node (lf 121509793800333) (lf 102261024423994) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 118758262374436) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695879) (lf 981890281211904064) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 94564442865708) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 1035933474257371200) (lf 121510599237829) (lf 121510599237829)) (node (lf 991329) (lf 7231799293808627335180) (lf 991329) (lf 991329))) (node (node (lf 18143619768341) (lf 1117018060974129252) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184567) (lf 918834384642424884) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 8486466160781729382484) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408183) (lf 7231889370199221420052) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 1035933474257109016) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 1053968763756265524) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789637) (lf 107761535320076) (lf 15369789637) (lf 15369789637)) (node (lf 3309935) (lf 7231871364596804927524) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 105562444922932) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 8633941003393546321948) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 981886979791339578) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 11811668016) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 9328918600) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 8633913990591875072044) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1117004865827602504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 7969732107153134878732) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 1053928081825431576) (lf 50029725442067) (lf 50029725442067)) (node (lf 12550750362) (lf 1116994970222805044) (lf 12550750362) (lf 12550750362)) (node (lf 14832853205) (lf 1035945568885276758) (lf 14832853205) (lf 14832853205)) (node (lf 3211591) (lf 6272613643467817746454) (lf 3211591) (lf 3211591))) (node (node (lf 106113677910173) (lf 116554675683352) (lf 106113677910173) (lf 106113677910173)) (node (lf 118211393151171) (lf 954863182198407222) (lf 118211393151171) (lf 118211393151171)) (node (lf 16577847527) (lf 111060607123476) (lf 16577847527) (lf 16577847527)) (node (lf 3219847) (lf 8191183121224739258404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 24740957888517) (lf 136348770959412) (lf 24740957888517) (lf 24740957888517)) (node (lf 1351106279510409228) (lf 8412670146501176623132) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53331750363153) (lf 981890277923422272) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007253) (lf 13959299134) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 963886877818667092) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1053936877918814252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1053962166686400584) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195163) (lf 7969876222341210996748) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 116553870114840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 125351037042740) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 1035953265466703968) (lf 14967070879) (lf 14967070879)) (node (lf 3211601) (lf 7453313350578433622038) (lf 3211601) (lf 3211601))) (node (node (lf 15235063971) (lf 126450683084824) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 8486457137089800208438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 114359276273686) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 9328721944) (lf 999890383050096678) (lf 9328721944) (lf 9328721944))))) (node (node (node (node (lf 1204357) (lf 85771235688476) (lf 7674755362948341383224) (lf 1204357)) (node (lf 1026915284114751620) (lf 918820090991247388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 7527136375461634375738) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 114359947362336) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 102263910105146) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 9150611967044938924060) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 8043744292016778559552) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 130856380121176) (lf 16712130745) (lf 16712130745))) (node (node (lf 47832447000599) (lf 1053962168901124186) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 9150566939844758159404) (lf 3825655833) (lf 3825655833)) (node (lf 66526963769417) (lf 8486484170782192386124) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440941) (lf 7969714097152671875092) (lf 3440941) (lf 3440941))) (node (node (lf 720662262378037388) (lf 102261024309272) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505183301) (lf 1053959967663112244) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 1103483074781839396) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 7969885237237047148570) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 963864887586111532) (lf 2483200005) (lf 2483200005)) (node (lf 1333096279248781348) (lf 9150404801462079504412) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 8707800064226900869260) (lf 1116994970222919738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958097) (lf 11140579366) (lf 1958097) (lf 1958097))) (node (node (lf 7600842271574581133446) (lf 1026926277485690944) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 7084369473998944649260) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 8634103152771341254720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233367) (lf 1117021359777448042) (lf 48930482233367) (lf 48930482233367)) (node (lf 16644513974) (lf 100062001020980) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350227) (lf 9150566961834990714964) (lf 122610379350227) (lf 122610379350227)) (node (lf 3440955) (lf 7674638249566820237332) (lf 3440955) (lf 3440955))) (node (node (lf 10805829783) (lf 117653516124184) (lf 10805829783) (lf 10805829783)) (node (lf 1026932878448541828) (lf 837769592691966006) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 118756651761676) (lf 15906676901) (lf 15906676901)) (node (lf 3424627) (lf 6789167521225479897124) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1138699) (lf 117657073008692) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 963856087936204828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 1026922976333529146) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 114361021104176) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 136348770959432) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112869908) (lf 7822284272944942678060) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311441748167) (lf 1026937269984591944) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326223) (lf 6789167508031340363788) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 94562832187416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 963875879145439284) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 9150611998930776129622) (lf 14832803997) (lf 14832803997)) (node (lf 3408201) (lf 7969714098252183502870) (lf 3408201) (lf 3408201))) (node (node (lf 105563922088092) (lf 1117009263874179096) (lf 105563922088092) (lf 105563922088092)) (node (lf 1035945575865442438) (lf 1026920777310076982) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526599) (lf 130851816718356) (lf 131407143526599) (lf 131407143526599)) (node (lf 112159246352395) (lf 7969885242734605287460) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 81000833945388945089052676) (lf 918834388602028086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 8043744272225569259548) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432081) (lf 1053947873035092032) (lf 14027432081) (lf 14027432081)) (node (lf 8121147447) (lf 111063828348996) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 1026937272601968724) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 8486421102795223040044) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 128649974775880) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440925) (lf 6272568606372032331796) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 125351036878872) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644359235) (lf 963882476215304244) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 1117019159478976608) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424597) (lf 6125039693076896153626) (lf 3424597) (lf 3424597))) (node (node (lf 12013887651) (lf 1053967664244621336) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 963870382258569270) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 90170288537626) (lf 129207851638955) (lf 129207851638955)) (node (lf 116557561364504) (lf 7969885243834116915238) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 1335431) (lf 981870490002604060) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 1026906483658752028) (lf 6912598055) (lf 6912598055)) (node (lf 130305886871749) (lf 8412580091001303466042) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943847) (lf 93469494558756) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302673) (lf 102261024309255) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 819749693805723692) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522516036) (lf 8634040102376557953088) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1941725) (lf 7231790286609372577804) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546408279781031942) (lf 125353654517856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953542169) (lf 1116987273641721900) (lf 35737953542169) (lf 35737953542169)) (node (lf 136903762043093) (lf 1053954470105055308) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244337) (lf 738671706910261268) (lf 3244337) (lf 3244337))) (node (node (lf 990879889489035404) (lf 1116994970222805016) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55530505150469) (lf 1035947767908483124) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772442787) (lf 82472767504396) (lf 15772442787) (lf 15772442787)) (node (lf 3424615) (lf 7231952427191074488352) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 94567328907308) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 837755299040804892) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8043735281518988918842) (lf 1695823) (lf 1695823)) (node (lf 1941681) (lf 114360350015526) (lf 1941681) (lf 1941681))) (node (node (lf 5435957261) (lf 116553870278663) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 8412535047308448284716) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 9150639008433912496192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 8191048000041778364428) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846101) (lf 864776894657298456) (lf 48932092846101) (lf 48932092846101)) (node (lf 34638576115755) (lf 1116992771199516724) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066955) (lf 1117009263874277460) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211583) (lf 7453367392674450538516) (lf 3211583) (lf 3211583))) (node (node (lf 14966579351) (lf 136347495497752) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 90169885884436) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 7969759141945038684196) (lf 3375481) (lf 3375481)))) (node (node (node (lf 614411) (lf 6442876939) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 1035913683047874588) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 8486529196882861523002) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 108863999754296) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 112159246516300) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8412580083304722071596) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 981902372551442504) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211543) (lf 7969759128750899150860) (lf 3211543) (lf 3211543))) (node (node (lf 102814874558611) (lf 1026915279751708696) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 1035933474257109044) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 1035947767908532314) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195211) (lf 7231862349700968775702) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 1035945568885194776) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 7822338321638029361206) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040039) (lf 91269531746326) (lf 2040039) (lf 2040039)) (node (lf 85771235328024) (lf 7453250308979743342630) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 95118293082253) (lf 963870384875814966) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 8634040082585348653084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 918839883542921280) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 130855037943876) (lf 2040055) (lf 2040055))) (node (node (lf 46732801187861) (lf 1117009264881107028) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277862) (lf 954857685445673004) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287348809) (lf 1117018059967332424) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 6051225691885624573972) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635340) (lf 837769590141796376) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235326147) (lf 1035940071326974004) (lf 15235326147) (lf 15235326147)) (node (lf 6510338081) (lf 9150639029324633423974) (lf 6510338081) (lf 6510338081)) (node (lf 3359063) (lf 6125057707475405668378) (lf 3359063) (lf 3359063))) (node (node (lf 3557072931) (lf 1117021358502264856) (lf 3557072931) (lf 3557072931)) (node (lf 8634058124478226456714) (lf 981884780768084022) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1062978719843958954) (lf 107762474844186) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 9060483096) (lf 7453313361573549899818) (lf 9060483096) (lf 9060483096)))))) (node (node (node (node (node (lf 155659) (lf 128652189450264) (lf 909823886718648368) (lf 155659)) (node (lf 55528894341157) (lf 774704904257503260) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 1053942375477149750) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 91270202834976) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552966797) (lf 1026920779659116598) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 9150566931048665137180) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 7896161332227578953792) (lf 14698586323) (lf 14698586323)) (node (lf 2023639) (lf 118760812511306) (lf 2023639) (lf 2023639))) (node (node (lf 85771907383428) (lf 1035945571099918422) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558581) (lf 963864884700430380) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882073) (lf 954875277631717452) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162411) (lf 7969687075554907602964) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682651) (lf 963870381587218456) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235375299) (lf 1026937269984591924) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 16443293766) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 8191102050933888303130) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 1116978478823964700) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 819740898920677404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 954865381221662778) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958095) (lf 108862657576996) (lf 1958095) (lf 1958095))) (node (node (lf 1695883) (lf 1053944576715079738) (lf 1695883) (lf 1695883)) (node (lf 3288702993) (lf 954857684640104492) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530437) (lf 8634058116775067467840) (lf 119311307530437) (lf 119311307530437)) (node (lf 2015454) (lf 6051207673089068548108) (lf 2015454) (lf 2015454))) (node (node (lf 963870385950048390) (lf 136348770959456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543129) (lf 9150638997438796218412) (lf 4362543129) (lf 4362543129)) (node (lf 16644776148) (lf 9150639015030982262860) (lf 16644776148) (lf 16644776148)) (node (lf 3506485) (lf 7453232284685629177876) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 981890277923356696) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 136347495694388) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 96766418878476) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 7969885240535582031904) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 100064618266676) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 864776896805077020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 8412679170193105797178) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 108863060230186) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 117657073008712) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 7822257251347178405932) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 1026932871938015304) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 6272631652368769122316) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028833030774804) (lf 85768349646872) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 102816351084699) (lf 102261024309300) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 8412697199984778100822) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178821) (lf 6125012669280108625942) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293657) (lf 1117004865827602456) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687899719) (lf 8486367065097252634678) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911075) (lf 9932619796) (lf 16040911075) (lf 16040911075)) (node (lf 3506553) (lf 7231952429390097743908) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1155085) (lf 136347495333895) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 7896161312436369653788) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 918839882200711232) (lf 53331750412361) (lf 53331750412361)) (node (lf 1108019663920054450) (lf 13153894462) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013723795) (lf 1117004866834595916) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 963864884029227052) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 119853210615880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490073) (lf 8191183108030599725068) (lf 3490073) (lf 3490073))) (node (node (lf 6862900449933387776138) (lf 105557411659800) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953518240) (lf 117653516124212) (lf 12953518240) (lf 12953518240)) (node (lf 14967070935) (lf 8634112174264247173210) (lf 14967070935) (lf 14967070935)) (node (lf 3490125) (lf 6494019608349008805910) (lf 3490125) (lf 3490125))) (node (node (lf 11208532131) (lf 1035947767908483096) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 7896161326730020814902) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 107762206408726) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 100064886702104) (lf 7453313359374526644262) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235524636) (lf 7453367412465659838520) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 819740897712701468) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495239061920104460) (lf 9150620988537844842550) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676941) (lf 107762877497376) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980976582794) (lf 1116992772206690358) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 1116978477548699676) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 8486457142587358347328) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 122059750096976) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 119856096346202) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543159) (lf 981879283209945132) (lf 4362543159) (lf 4362543159)) (node (lf 66526426865737) (lf 9150548943038434689100) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 720657308400746516) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682645) (lf 864793387331960856) (lf 121506840682645) (lf 121506840682645)) (node (lf 55530505150531) (lf 981902372551442484) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023779) (lf 1103472078591655956) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 7453277323980437848090) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 94567328710700) (lf 1089541) (lf 1089541)) (node (lf 3825524773) (lf 8043600157037493141532) (lf 3825524773) (lf 3825524773)) (node (lf 130305886822541) (lf 1026922976333332538) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 93469628776486) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 105559559241735) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 1035922479140732972) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237781) (lf 1053947873035288640) (lf 121510599237781) (lf 121510599237781)) (node (lf 991297) (lf 7674521151578461880332) (lf 991297) (lf 991297))) (node (node (lf 31337759301653) (lf 1117018061242564708) (lf 31337759301653) (lf 31337759301653)) (node (lf 12886417590) (lf 954863182198259764) (lf 12886417590) (lf 12886417590)) (node (lf 1558297154224275482) (lf 9150548947436481200212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522871) (lf 7674611227969055965204) (lf 3522871) (lf 3522871))) (node (node (lf 6375596055) (lf 1053947873035026456) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 1117019159478976564) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789605) (lf 108861046964236) (lf 15369789605) (lf 15369789605)) (node (lf 3482023) (lf 7453232293481722200100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 112159514787892) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 9150449837458353291292) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 8412697184591615311930) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 107763951239216) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 125353654517832) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 9150422824656682041388) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 963886874261880904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 6789149493632830849036) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 1116978477548142616) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 105557948629044) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853197) (lf 1053959967663194198) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 6789122477532624715798) (lf 3227975) (lf 3227975))) (node (node (lf 106113677893777) (lf 1026937269984591896) (lf 106113677893777) (lf 106113677893777)) (node (lf 963883583311200390) (lf 963870381587365942) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 114359142055956) (lf 16040911047) (lf 16040911047)) (node (lf 3416479) (lf 8781478931584518651940) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217674757) (lf 837769595577647158) (lf 42334217674757) (lf 42334217674757)) (node (lf 97318390292645) (lf 8486457122796149047324) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 105559559307328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 14496235582) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 981901276328181844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 1116987273641525292) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 1117012562409111624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244315) (lf 5682272796012252938260) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 117653515960344) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 126450682888244) (lf 5033730115) (lf 5033730115)) (node (lf 14967038159) (lf 1053967664244621408) (lf 14967038159) (lf 14967038159)) (node (lf 3244369) (lf 999881586957074454) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 128649974775832) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 8634031089679745056822) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 118757322850326) (lf 131407411962059) (lf 131407411962059)) (node (lf 112159246352408) (lf 7305793449980110340134) (lf 112159246352408) (lf 112159246352408))))) (node (node (node (node (lf 1335429) (lf 918820095219302428) (lf 7674737355146901635140) (lf 1335429)) (node (lf 125355869642884) (lf 963856087936040988) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301387) (lf 7896071256936496496698) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076833871) (lf 118757993938976) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81605370723245044590002182) (lf 918836587893719098) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8634112140179386712092) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 963875879816708160) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16711884985) (lf 6051198665889813790732) (lf 16711884985) (lf 16711884985))) (node (node (lf 47832446984211) (lf 1117012563415990362) (lf 47832446984211) (lf 47832446984211)) (node (lf 8120639543) (lf 1026915279752134700) (lf 8120639543) (lf 8120639543)) (node (lf 53332287234073) (lf 9150566957436944203852) (lf 53332287234073) (lf 53332287234073)) (node (lf 3457325) (lf 6125057704176870785044) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489084564) (lf 1026922976333217816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042054213) (lf 1117010363385823284) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 1103500666968145956) (lf 15772475619) (lf 15772475619)) (node (lf 3539301) (lf 6789140497428692369440) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 981879286095626284) (lf 4630683653) (lf 4630683653)) (node (lf 162730942447652) (lf 7084387479601361141788) (lf 162730942447652) (lf 162730942447652)) (node (lf 8707854109071898132620) (lf 918836585008037946) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958065) (lf 107763280150566) (lf 1958065) (lf 1958065))) (node (node (lf 1187857) (lf 1053947875249963072) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 819749695013699628) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 9150611986836148224064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 6789095450437302304780) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846103) (lf 774704900767711256) (lf 48932092846103) (lf 48932092846103)) (node (lf 136352328261814) (lf 1026920777309929524) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 1026937269984690260) (lf 122610379350219) (lf 122610379350219)) (node (lf 3473723) (lf 7969786154746709934100) (lf 3473723) (lf 3473723))) (node (node (lf 14966595743) (lf 6443040792) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276495052932) (lf 9150422830154240180278) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 82473304375316) (lf 15369543845) (lf 15369543845)) (node (lf 3506547) (lf 765702100767555620) (lf 3506547) (lf 3506547)))) (node (node (node (lf 106507) (lf 119856096297012) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 981870486714122268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 1035930175722487866) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 118759067680816) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 954875280517398604) (lf 1812111379) (lf 1812111379)) (node (lf 11363446580124630417428) (lf 7896071249239915102252) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311441748119) (lf 1035944469373550664) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195157) (lf 7231889365801174908940) (lf 3195157) (lf 3195157))) (node (node (lf 87421711769747) (lf 954857684640038936) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732417495893667069982) (lf 981890277923356724) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832738461) (lf 9150621006130030886998) (lf 14832738461) (lf 14832738461)) (node (lf 3457353) (lf 6125057705276382412822) (lf 3457353) (lf 3457353))) (node (node (lf 864779649745649808) (lf 981902372551442456) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486466157489704943750) (lf 1035927976699035702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 84672461881366) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 119856096296967) (lf 7674755351953225105444) (lf 119856096296967) (lf 119856096296967)))) (node (node (node (lf 81000834017446539126980612) (lf 918834388870463542) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 963856088607408156) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199888) (lf 1116998268757803072) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 114362363281476) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 1035944471588290644) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 9150503889449974857772) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 136347495694408) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 675621312126959636) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 126450682724376) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 981896874993221684) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 1117021358502264928) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473749) (lf 6272613645666841002010) (lf 3473749) (lf 3473749))) (node (node (lf 15235113123) (lf 1117018059967332376) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 8412679167994082541622) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458690250) (lf 91269800181786) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 117656804573208) (lf 7674755353052736733222) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 1597575) (lf 85770967449628) (lf 1597575) (lf 1597575)) (node (lf 6912663591) (lf 1035913683047710748) (lf 6912663591) (lf 6912663591)) (node (lf 112713566560397) (lf 8486367067296275890234) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 96768029491236) (lf 1958123) (lf 1958123))) (node (node (lf 1433745) (lf 102261024309259) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 837764092583641132) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 9150548936441364922432) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16376496348) (lf 7453151215494289850380) (lf 16376496348) (lf 16376496348))) (node (node (lf 118209782145171) (lf 126452897726560) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524816023605) (lf 8486529189186280128556) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354006221012) (lf 1117004865827766348) (lf 136354006221012) (lf 136354006221012)) (node (lf 3375413) (lf 7231862348601457147924) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 105557948629016) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 1117012562409111604) (lf 55531042021381) (lf 55531042021381)) (node (lf 8634112179769926238370) (lf 84671790792716) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457383) (lf 7305739403486046912544) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 1026915282369413164) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 864776895194464284) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 954865382027067450) (lf 5436465227) (lf 5436465227)) (node (lf 15906513073) (lf 118758396592166) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288604689) (lf 116557292929096) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 9150404810258172526636) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 954875276826345544) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 6272613637970259607564) (lf 3547567) (lf 3547567))) (node (node (lf 48932092911641) (lf 85766739034136) (lf 48932092911641) (lf 48932092911641)) (node (lf 34638576050203) (lf 864793387331960884) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 9150611997831264501844) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277119) (lf 7674728321559367811092) (lf 3277119) (lf 3277119))) (node (node (lf 1318945) (lf 954875276826345496) (lf 1318945) (lf 1318945)) (node (lf 47833655337027) (lf 7896071254737473241142) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219142) (lf 91269397528596) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408249) (lf 6789194542823244169252) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155211) (lf 9328918580) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 1053928081825792028) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8634103149472806371386) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 111063023042616) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 112159514951756) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 8633941012189639344172) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 117654187327560) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227927) (lf 7969786150348663422988) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 1035922479140667416) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592289) (lf 1053947873035026484) (lf 4362592289) (lf 4362592289)) (node (lf 53332690034767) (lf 1053962166686449754) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244363) (lf 7305649325995941199894) (lf 3244363) (lf 3244363))) (node (node (lf 2617548835) (lf 1053959967663112216) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 7896125297933001785398) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040037) (lf 93468555034646) (lf 2040037) (lf 2040037)) (node (lf 94567328481304) (lf 6789194543922755797030) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 112710479126669) (lf 963870385144250422) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 9150548916650155622428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933395) (lf 8412634137495366893632) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 111063962566726) (lf 16712130791) (lf 16712130791))) (node (node (lf 83417800140907063963435012) (lf 1117009265149542484) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675685277846) (lf 8412670155297269645356) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 66526963769431) (lf 1053968763756265544) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375401) (lf 6125012668180596998164) (lf 3375401) (lf 3375401))) (node (node (lf 1279038238836817932) (lf 864791188308672536) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 1053954470104891444) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 16442884116) (lf 6510288977) (lf 6510288977)) (node (lf 3424599) (lf 6272631660065350516762) (lf 3424599) (lf 3424599))) (node (node (lf 3557138469) (lf 774704901304713244) (lf 3557138469) (lf 3557138469)) (node (lf 8634058123378647646346) (lf 8412697182392592056374) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071985919098699946) (lf 108861986488346) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 9328918552) (lf 8191183124523274141738) (lf 9328918552) (lf 9328918552)))))) (node (node (node (node (node (lf 548875) (lf 136348502523928) (lf 7674755358550294872112) (lf 548875)) (node (lf 125905692565667) (lf 8412490002516081475612) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1116992771199860790) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 96767761055776) (lf 1941733) (lf 1941733))) (node (node (lf 6346382602072256233604) (lf 1026920779927552054) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1026906483659112476) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8043735284817523802176) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 122059347443786) (lf 2023607) (lf 2023607))) (node (node (lf 954848892909928580) (lf 1035945571368353878) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655861) (lf 8412679162496524402732) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332425) (lf 9150539935839179931724) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195179) (lf 6125039689778361270292) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 981884780365135896) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 1035944469373550644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 16443326538) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 6789167515727921758234) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 94567328546860) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 7527091322972686172188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510062301325) (lf 963872580610621498) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958063) (lf 111061680865316) (lf 1958063) (lf 1958063))) (node (node (lf 1302663) (lf 1116994971498381370) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 963864884029063212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 9150566950839874437184) (lf 119311307530389) (lf 119311307530389)) (node (lf 1949918) (lf 6272568601973985820684) (lf 1949918) (lf 1949918))) (node (node (lf 963870386419851398) (lf 1035953267681312868) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120705081) (lf 864791188308672564) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 963886874932985940) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 7969741118750436147220) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 105559559241752) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 1053967664244621364) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 101164465455116) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539307) (lf 6272640672762163413028) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 100064886702132) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 8412580074508629049372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 8634040099078023069754) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 111062083518506) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 119856096297032) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 8043618180232095678508) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1035940071326974024) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 7231862344203410636812) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1026906483658555416) (lf 1269787) (lf 1269787)) (node (lf 12550815914) (lf 1035930175722176564) (lf 12550815914) (lf 12550815914)) (node (lf 990912328639266970) (lf 9150566962934502342742) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195205) (lf 6272586621870053474326) (lf 3195205) (lf 3195205))) (node (node (lf 87045020344130017658339344) (lf 963886874261880856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 9150449851752004452406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007367) (lf 107762072190996) (lf 15504007367) (lf 15504007367)) (node (lf 3539321) (lf 7305739405685070168100) (lf 3539321) (lf 3539321)))) (node (node (node (lf 24740957921293) (lf 136348502523956) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351106279510458404) (lf 8043735265026314502172) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750395977) (lf 954868679756546112) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 13288128574) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 94564443029548) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1026940568519524424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522841) (lf 909804095509348364) (lf 3522841) (lf 3522841))) (node (node (lf 8043492070650799079562) (lf 4832264216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953452704) (lf 119852807815220) (lf 12953452704) (lf 12953452704)) (node (lf 122610245099679) (lf 9150621008329054142554) (lf 122610245099679) (lf 122610245099679)) (node (lf 3539277) (lf 7453250300183650320406) (lf 3539277) (lf 3539277))) (node (node (lf 11476967587) (lf 1117012562409111576) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 8043735279319965663286) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 108861718052886) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 102263909990424) (lf 7674674288259443916838) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 1106053) (lf 819740903416971292) (lf 7674728341350577111096) (lf 1106053)) (node (lf 1026915284114751620) (lf 864776894657495068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 9150639002936354357302) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676909) (lf 108862389141536) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980775231620) (lf 1116992772475125814) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8486529180390187106332) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 8634031095177303195712) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 130855843250256) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747780) (lf 1026940571136852058) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953558553) (lf 8412697176895033917484) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 981896875395989580) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375405) (lf 7231844334202947633172) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682637) (lf 963872580610506776) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 117654187327540) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 1103500665894404116) (lf 15772459235) (lf 15772459235)) (node (lf 3424613) (lf 8191183115727181119514) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409392645) (lf 918828891312324652) (lf 1409392645) (lf 1409392645)) (node (lf 3825606695) (lf 819740900531290140) (lf 3825606695) (lf 3825606695)) (node (lf 8707854109071898132676) (lf 1035930175722291258) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958125) (lf 96768163708966) (lf 1958125) (lf 1958125))) (node (node (lf 1695903) (lf 105559559241739) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 1053936877918650412) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 1116998268757999680) (lf 119311307415701) (lf 119311307415701)) (node (lf 794689) (lf 6051225687487578062860) (lf 794689) (lf 794689))) (node (node (lf 48929945346069) (lf 1117019160754192486) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 963870381587218484) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224209946) (lf 981901273442500692) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359035) (lf 7231916391796985692180) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 1116998268757737496) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964839618) (lf 1117021358502264884) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 125909316706469) (lf 111060070252556) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359091) (lf 7674593222366639472676) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 116557561364532) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 918820090991411228) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 8486484160886587736122) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 108863462883376) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 936845490254913676) (lf 126452897726536) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 837769598262853778) (lf 864785691287486508) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511405016791359471638) (lf 981901273039798344) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 7231871351402665394188) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 94561490010136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 918839882200645684) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 1117010363385905238) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 7305631311597431685142) (lf 3260743) (lf 3260743))) (node (node (lf 864779649745649808) (lf 1035944469373550616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 981884780365283382) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 118757188632596) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 7453367401470543560740) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217805837) (lf 100064618414134) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 8634031075386093895708) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 1026926274868215872) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 14898937918) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 116557293027412) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 918828888426643500) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 125351037239368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277083) (lf 5903633724897170210836) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 119852807651352) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 128649974579252) (lf 5033746499) (lf 5033746499)) (node (lf 14967038111) (lf 1117018059967332448) (lf 14967038111) (lf 14967038111)) (node (lf 3375445) (lf 7674728322658879438870) (lf 3375445) (lf 3375445))) (node (node (lf 12013854883) (lf 136347495694360) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 9150539923744552026166) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 122055857782806) (lf 131407411962027) (lf 131407411962027)) (node (lf 112159514787864) (lf 7453367402570055188518) (lf 112159514787864) (lf 112159514787864))))) (node (node (node (node (lf 1597573) (lf 954848892238331932) (lf 7969930297422576746566) (lf 1597573)) (node (lf 1368103) (lf 981870486713958428) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 8043645209526441345082) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833839) (lf 130852622024736) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 954865384912748602) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 9150620974244193681436) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 8412679173491640680512) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 6272559594774731063308) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84022336846697872777953286) (lf 1117012563684425818) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136281) (lf 1035922479141093420) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769369) (lf 1026932871938179148) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522861) (lf 6272631656766815633428) (lf 3522861) (lf 3522861))) (node (node (lf 990879889489084556) (lf 1035930175722176536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734143692805) (lf 119853210615860) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504007331) (lf 1103500667370799146) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 7453232291282698944544) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 94567060471852) (lf 10000375941) (lf 10000375941)) (node (lf 162731479318564) (lf 837755297430192156) (lf 162731479318564) (lf 162731479318564)) (node (lf 8707854107422429315212) (lf 9150503897146556252218) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040730801) (lf 108862791794726) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214731789) (lf 1116998270033264704) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 7527091331768779194412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 8634112159970596012096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260675) (lf 7231817308207136849932) (lf 3260675) (lf 3260675))) (node (node (lf 31338296188949) (lf 85765396856856) (lf 31338296188949) (lf 31338296188949)) (node (lf 16644571321) (lf 1035927976698888244) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350171) (lf 1035944469373648980) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506491) (lf 7969822183543728963604) (lf 3506491) (lf 3506491))) (node (node (lf 10671579287) (lf 125351037042712) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 864791188845625398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 84672327663636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539315) (lf 7231889378995314442276) (lf 3539315) (lf 3539315)))) (node (node (node (lf 221195) (lf 6442876935) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 85768350007324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 1053944574500405306) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 12348538936) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 963882479772155980) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 8043645201829859950636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 1053958868151468104) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277077) (lf 7453250294686092181516) (lf 3277077) (lf 3277077))) (node (node (lf 102815008792731) (lf 981879282806915096) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 105559559241780) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 995415378645057692) (lf 9150639020528540401750) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3490121) (lf 6272631657866327261206) (lf 3490121) (lf 3490121))) (node (node (lf 105563922088080) (lf 117654187327512) (lf 105563922088080) (lf 105563922088080)) (node (lf 44535120453701) (lf 1053942375476953142) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 87970996813846) (lf 1892581) (lf 1892581)) (node (lf 9060483083) (lf 6789167522324991524902) (lf 9060483083) (lf 9060483083)))) (node (node (node (lf 95117487743109) (lf 954863185621057590) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 8412679153700431380508) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 7822338327135587500096) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 118760409858116) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 1035944471856726100) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 7896161321232462676012) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 1035953265466703944) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 7969669061156398088212) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 128649974415384) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 112156629106740) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 9150621013826612281444) (lf 6510338129) (lf 6510338129)) (node (lf 3490133) (lf 6789122479731647971354) (lf 3490133) (lf 3490133))) (node (node (lf 8338730055520019054755) (lf 1053968763756265496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 8486466144289054965814) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071986469458690218) (lf 101165404979226) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 117657073008664) (lf 7453277332776530870314) (lf 117657073008664) (lf 117657073008664))))) (node (node (node (node (lf 1204363) (lf 85771235885084) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 1053928081825628188) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 8633941019886220738618) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943823) (lf 101166076067876) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695889) (lf 102263910301754) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 864785690750517292) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 981890278326222912) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577847519) (lf 7674512144379207122956) (lf 16577847519) (lf 16577847519))) (node (node (lf 118209782210711) (lf 128651921014880) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 9150611975841031946284) (lf 3825639449) (lf 3825639449)) (node (lf 14564376788) (lf 8486529206778466173004) (lf 14564376788) (lf 14564376788)) (node (lf 3391797) (lf 7453223277486374420500) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 918839882200645656) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 125351037239348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 87970325725196) (lf 1876069) (lf 1876069)) (node (lf 3359083) (lf 7969822190140798730272) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 7822284264148849655836) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 9150539925943575281722) (lf 5436465223) (lf 5436465223)) (node (lf 1712305) (lf 96768432144426) (lf 1712305) (lf 1712305))) (node (node (lf 5436088337) (lf 116553870278667) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 7084387488397454164012) (lf 3557187603) (lf 3557187603)) (node (lf 52232775721031) (lf 963882476215304264) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 6789122472035066576908) (lf 3383707) (lf 3383707))) (node (node (lf 10330428900450345598996) (lf 954848888546885656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1414164371814629418) (lf 102259413696564) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 9150621005030519259220) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309887) (lf 7674755343157132083220) (lf 3309887) (lf 3309887))) (node (node (lf 35736342732825) (lf 112156629106712) (lf 35736342732825) (lf 35736342732825)) (node (lf 56629748359235) (lf 8043645207327418089526) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400242012121219110) (lf 93468420816916) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424633) (lf 7305703376888051138596) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1269899) (lf 125353654517812) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 1116978477548503068) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 9150611983537613340730) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 114361557975096) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 1026932874555457612) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 9150449846254446313516) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 1026938369496236104) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277079) (lf 7231952416195958210572) (lf 3277079) (lf 3277079))) (node (node (lf 120409073885339) (lf 1116987273641295896) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953509409) (lf 1116998268757737524) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690001999) (lf 1117012562409160794) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391821) (lf 6272640665065582018582) (lf 3391821) (lf 3391821))) (node (node (lf 2885984291) (lf 1117010363385823256) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039095364) (lf 918834385984782390) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16644882660) (lf 96767089967126) (lf 16644882660) (lf 16644882660)) (node (lf 9060122648) (lf 7453277330577507614758) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 112711552868493) (lf 981884783653765174) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 981870487116922908) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 8486421113790339317824) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 114362497499206) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 981902375839809622) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107986675685179542) (lf 8486457131592242069548) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332287348761) (lf 1117019159478976584) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408169) (lf 6272586620770541846548) (lf 3408169) (lf 3408169))) (node (node (lf 1279039888305586188) (lf 100060390408216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161600707) (lf 1117004865827602484) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 16442900502) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359067) (lf 6493992588950267789338) (lf 3359067) (lf 3359067))) (node (node (lf 6778363941) (lf 6715389547731715719196) (lf 6778363941) (lf 6778363941)) (node (lf 8634058124478159274122) (lf 9150566945342316298294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941739) (lf 111061009776666) (lf 1941739) (lf 1941739)) (node (lf 125353386082328) (lf 909820588183765034) (lf 125353386082328) (lf 125353386082328)))))))
set_option maxRecDepth 524288 in
private def p32373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1340d3833d048a048414381e101a21bac792cdcb02ea36ba122c0591da23c9413080d502ea091486b814ea1b706cc853c04d214d1c1e72887071c8d42fe2cc802a9fbf180c34e4f9784d21ea639187158f5a1c52383c7a91c7237fc0f08059050e0cf412387070f961cec0d382871c220d6c1a94f838da2071a3d4c1db1c7207840d98287009a04840688dff01861bac3c3c16f03a11c36306869c8df701340d981208ddf184413e46c7817209840b98059067a091c38687870d8e1bac00180708dd701640d3833d221e053a368c0590df61bdc3d487cb0e161bac36841df834e012417290da83b7076c734415380ae054a0edd11522123f7c7ed8f831ec60a1c02c833d034e035c377814f217e3e5c1ad81711e4a076c38387cb0e760d4a0edc03700b20a1c123824503b6077c12e820b1f5942fe0b78287018642fc38387cb0e76445a85fc05900ba091c12281df04ba42fc7d646ef867a016414386ef0f521c2c123824503b6077c12e8fad0072082a871c0c3206d15862b0811b0dc21cfc1ab45618ac2438c1ab5109a212444c6ff51159cd244548848e38a22f0a1c1a9835903a544566ff8e6900ae069c8898fdf1fb63b44143833d04c2444412243d580a20f52889c28d034e015c723833d03c2091c888c7070f961cec1ab415382a6443e86b8246a21b1a54291510b8c3a1a9a86bd0d70ddd44261728de88e7f1e1c39f51078cb61a927b5cf6b1ec60b7c7f24f6b85ca0b747b546e98f921ba2882c0d30256045a881c1e521ff0a7402790fea18b06cc059502ba18a091a563c06120551b3e2288640812b1b3c04a4ac3958e0f9c56146ed80921bb2880c0cd21db114405946c5801a43b436250b7a16e01d236bc7a90dad43fe2e78222a1fb16f487dc7b10f3143e61b081d68eb71f2c3ad50f780c20a4c05943fb80c60fea87ac2b3016543ce06481d0a1e30d840e750ef829a1f6a85ac095216a04621ffc06307fd1eae0d3805701ae0b9486146d1848e00240a74619812a1b443c387ab0c311b4e3698094a1db1ee435a50eb895e1492871d0e301291ec63e687b10c9d43a60f38282a1cf00f408250e585620d9a871c6cf0e7b1ea439e46ed81ae069402c833d05ca053c86d86dd0dd942ae006809521561aca856c061215911be2bc846ea1c301340dd84db02451d263dc87488ea3079c13f47418e821d4284dd09b219142de85b80948ed300e413986cb83ce082a364c6cb012911be220809508de1da436450df818a0ada86ec68f0665436e06b8116a1b311fc2ad852c84870164121471f8f9a1c7a398c7cd0e61435e3d4870aa1ab01740628275217d434e8688977171203d450f50d1a1a203cc07b8a6ea1a3274407d894aa19f1c8c380c7ad0e01433636e87088f7f1f043df47718f9a1dc2865c2bd05a5432615e82d0a18f114c05950c5812a42ac38347058f921c12861c047012a42d408d472f8f9e1cba38fc71f05a11b0e3e586c2a183168c824c64f20921e2a85fc039010d42f63e58706a177067c0b990b9812a01cc85bc6c90f921b02366c6cd01291d363dc874ca16742cc04a46dd8f721b7285ac6dd0f721b32859c6cf0ba2045a36cc7c90db142c63d486eea15f080c6a450ad83ce096a855c7cb0d9505a602f8168a153026c15b50a781b6048236ac7cb0da941263e787ae8f43018c82442158f9a1e82106c20d002a0852852c0170052082a851c22f0b7d05b602f816c8e5b188c35146bd8d7a1cb2846d08d0e5d4286335851b0d2d07be0f781f10cc9427e03e8438a13b05340bc509b8f7a42663e6871ea12f032c0ea50958cea0f1426550938d02199c1958696a1234134015508f8072083a394c7cf0e5142363e7871ca11711ec24e47b38f66193a844c4730c81421e37987738f821dca3bfc77f0f9e1bc2842c67b0d453d8633d8f5f8c4a1a8a7a2cf451ec20cf47af46e58c6a0d8a35dc6bb0dc91e162818dec8d7f1afc3bf852a8e6f14b41a087850f121cda841c76f21031f3c3bf507f81920ada83ec6510d3941ee29690798c9e1e043e087b2a0ef1dbc3bdc7cf0ef541d61a4834b05960952839d0650cc941c6169906f8de61c863e08720a0db0d9c835c2b5055a02ca834c62f0d39419e31a8366a0cb0094013859ca0c707d414d8254a0c319e427f81130999417e14c82548e8b154430683a7085d1ac61cf800d0e8a1f24358505d89ea416e23c849aa0b30d8c0e9505781be0412276c37d09d94156031845506fa0ffa829c0db02094146082802504211ce622d81bb09c615c238cc287054e0d4c38c87c90e711b7e04f80af03a117463d486de8b8f0f3c2e385d10cc9413e05280ab005541360f481eb0cc9412e02884550799412622b83fea08f1a5429250458366073a821c6590cbe13a2820c451207f06d42b841d9836607420e9c1d90136074a81ec6110d3940ee333867b0d2d40e605681d48ed31f243b444ed80c611541fb44e789da196c2735037836a0742819c06306ee40ca81ac05106ea0f3a819c413089a0fda818c611205f1954816c5550d3940ae14d8256a05307b4129478d8f9a1e32813c3e70a6103ae0758166a04b121c244802aa04707b414c8228a043156c23f852aa03313ec2339018a03f407c27e850118d9407e63485131929407680e8bcd0a262fca80ec4fd0a022f4280dc21d061a08ca80cc3c507bd) (ReplayFast.packedGroup 6 0x6ba123c5530d3906be7418e69033e078402486d1088210fc7438e7d035e37a406d81bb09c6048a0d7c1e105120cf4123870b0e7a035c17286eb037e415a0cecf2505fd054e71c828903c2000c06880c9085237fc39d81d7051207840248059033a06cc0da8e691bd23a1c19e80d705ca06bc0a9442983c237fc214899982de0bfa214c42905bb397414481e11cd20cf40d382dd064a44ca39dce69067a1cec4cc42f785e20bdc4b1c38106fe1992368c05905160cf481540038006391a214c36103a509de22783ce8007000c6ff41df890612ca0e7c69d04ee10a2049c78f0f0214aa001c0930006034470880bf0c7e3a0a049c1cf01a238e40f0800301261b447348e5d03be0cf416e80db0366436c12381230d1a0bec38582c50e7a258c18c90568da3024c05a83610da2077a0e7ce3903c2034400180b50126073c17fce6905fe372a0e7cf2502de073c7c191311b5d3e0e23181df83c239a46f4833d03be43341234f259b9605c47084ee78c4a1a82001c0031c8d3a263d482668f9b116c1ea4739803e0482384c4b10d391c162aa86090d3a19a410646ed804a0412368c1b303ad157631d869c88c706cc878444b8376048221dc5ff0d390d7610783578bfe44920a8c5ff001318742fc40039c720a240f08059009203440a880c5019203346ff8e691c2236bc7d08e83067a05cc36890d7048e00240e48003217a1b04364846300e505466ff8e39051203440a88357087639a4708833d06ba3e0a21dc1731c210d5e14481e1039e39a419e81a70f9a1bb41238dcb1bd21c2c86d873d05b60d5a0e7c065051207840b78e691e4a0cf412387090e161b7439e81df133241146f441519c720a240f080590092034438281cf1f4239a46d78e11067a1bb402e86d1048e37a40e4870b217a013485886c902a210ec293855d1d0e06ec39c80b31cfa0a5c2258e88839f1c1471c828903c203447348daf067a1bac376824701aa37a43858dcb03661cf40c581ce8e0b034471c828903c20164024816f0e0a3b9c7d08d871cd236bc708833d00ba44d40b8824704ee372c38490bd006e1b74364808903be10ec6f4804d016606ec743844120be3a0a773c7051c720a240f08059009239a46d7833d034e01741238709217a1b7436481df087637a402690c48e0b05bc71c80d1052e3b9c7348daf067a44d413b834b0e093e860d3819f1f4144d60b780871c2200dc0b88dca9dcf034481c828903c20d641b091311dce3b8419e81a705ba44ce1a88246a2634354713822d1cb918f631e869c9ed702c423a41cf839e26661ac836120ae0b6c86d8f6a8e0b17e44cc4009867a0a2c3748705226200241235131867a069c0a7512f858a0d32896c60b050144ae304902c9f07067c7c151298c121a7237bc6c30ded449e1bc83b4a24b163c2fd51238bfe17ea890c45b0799447e2d68664a23b0af419f511b8aa212d235bc5d10d6d446631c869ca22f031c0c88427011144562ee820ca22700a41d951118cce1a7236bc6d70d6d443e01280130415435e0a790d7048d44262a8869ca20b413410950bb8186075a85bc6b90e3910a6214808aa1431a1435050638b6a0ed282fc4270d394166302827ea0a3032c0e8427984f21a721bcc37b06f2199213cc03904f210b40455005885a1a727c6c7290e391f3e13c869c8f9b05d417f47cb8216154c0cb47c98b661a723e0c0cb08e9034671c80d10f820b6c8028f8d034e3fdc19e828b03c215823e0ce471c721f04068473b848e42f439d47c19cd20b6c0f082851bfe0cf40d38561a222091a17fc0d50dd50be617c865d05fd0d46385873d06a106be0d785608f73015485b47b7816e42ea2e3c0510b8d1bae14586ea8f570a343d547b58aaa41623d9c03d20a11eb60d091048f3700f4105414f80ae053a03ac05500e901c602a807087d7016c1f543c780960f1a1e4c04b0791054602b81508237011c08d4119808e046208bc047022d0fa602d83e880e70154039424780b2091a3c7c7c10f651e263e0879a8efb1f043be475f8f821e3a3acc7cd0ebd1c463e687108d6b1ee435a47438f921d62393c7430e4d1c5e3a187168e071d0c38146e78e861b9a3bbc7890eed1d963c487648eaf1e243ab46f58f121bd23d2c7ad0f491e763d6879c8ec71eb43b147558f5a1d523c8c7ad0f211ae63e786b88f3f1f3c3cf47978f9e1e5a359c7cb0d651d1e3e587468c9f1edc32747af8f6a193a35cc7af0c9d003635c800c8d6f1adc00646b58d6a0032359c6b30019415e19e81a705160d42825c67f214140a60309062a047018482f4707807a415a1fbc06307ed023e02e808e811701740454221809e08821fcc06307f10ff603183fc8453013c1144225809e0892111c04f0445089e027822684b7018412d425380c2094a12ac06104a9095e03082568d8f0184814425980c2096225ac66b09690f3e02883ce824301340904127809a049a094c04d0251022602e8088810f0174043408d80ba0232092c04d0249048e02681228b6f19a42db44bb8cd612ea25bc66b096d12ce33584b2897319ac25c46978cce1a5a075c05f01d5059e02f816682cb017c0b2416b80be05aa1e8c05107a10f4e02883d2879b01441e6424586fa412a0edc04f2045034673481db0e0e39440688dff1c72391c0f082871c221b1c6d740d19c8e37fc86d81b3050e)) (q (ReplayFast.packedGroup 6 0xb4c39187250f4a1ddc408810b10f20664285854f093a11ec43f48118cce154c779869d10fe18242ff860b210a21d444588290bd3184c1f382410bd11e1602e805f01de03dc0cc855310f10bae05180210442007c16787391dea0bac3c288110fca03cc42348119de638043f387f9029a204402f8df505ca37e2700cef300be03cc4248855029a2044089812f10a6146c700481180be37523c2c0a50046203c3ed8efd102220640898785102520463338f0685d73bd400f8011020a0084167866706061ce4052802300c2017c777880f10221f6c40682c105a61c743948efd05d62064783c4830cfe171c27542eb85820baa77ecef310360294050851b103215c440f81130ab637ba777cef51de6007c00881050146008411083030e723c1c7778efd0fcd3bce031805f0a96469a777cf07003e004408280a30042088439c8ef30142025c44f81d103823bba779cf071dea007c00881050146008411080970e720284030805f1de6044c0e88eef038204cc481851b1b9d3c1e77a801f00220414181873900c2017c43687e5108e3bcc15e82d30e4a1aec37a8f07028a07044414f0789e204cc89a8179029a21fa77ac01f002204144278f070fca203c43c8ef51e26220a77ac0a1012e0742779cef31de9213e786884f0fc203ec3f9484f81ea03cc4274f0d8fb6203407b88169e0f3c1c00f8011020a028c01082210e72028404b881703a23c32175c67902263bcc1754f0d8fe63bbc0e088f09e0f007c00881050146008411083030e7241dc40887db101a0b0416987250eee46ec7778db5022604cc40c849d08f6463440d4eef9e0e3bbc1728f0ca3770b04181880d05a61c9435d87db003e004408281bd027d41de181907710920aec16987250d7646ea09fc13f1b8a0b946de51bb8fce227c28581c1028941de00f8011020a028c0108221012e0c0c39c80a100be41dc77e81d1237605346db51bb921a07046dc4ef39de60cf47764efd8582017c3f087f905a6053438e8eed1dfa1cbc17283409fff1ff47ff8902a0ef0b0400f8011020a0c0c050809703a241dc3fe885d05a61c943bb918d120646e623c84f9093941de160830320ee0b4c3928777228e3c4c8c687f6a0ef1f84789c50b03821a547894fff8cf2044c27c80f5099a41dc24e4fdb84820f9c7ed8ffea36f07f412091b587ce3ee27edcf6705ca3f6a800c39904820f9c80051b38c0e18242ff892d11ce24cc8d8c589048246be1f385eaa35b11ec28580f7235712748d4c2d31eff1c9c3bc47cb80ba007c008805f0f96064a757c05d00c2017c7578f7d04c23dfa8d3c4850a8d469602e806100be09ec14083610d36065a8d1c47f204d1ce60508738a3431564352519f8ab214b22e2c5c50cc9467602e805f1ee63bf40bb8eb0a337182c13f519984820d0c2f387a50e69465e3c885a0a32b07fc8a4519380ba018402f8eb31eea05dc77f51918b12168a8c7c14d12254636031805f2317122c2b285488013018c0308008a3131aac49051878d5620ea8c2c7310e55460e02e805f1eee3ad40bb8f0091631aac45851818916151a8bfc8b70d5e24928bec67f0d2d45ee30e8640a2f31a143525177853207b41115175852a45b28b9c03b011545c63218649099545be0f981f50cc945b60f28222a2d7111c1b785bb07913a3606b90b48aff15d42bf8e8ca2d303240da80b2a2cf11741e951658bfe17d28b1c29304da45860f38252a2b301348ac505f8916417a8afc5890b4d449e02091269d3710142018e9aa2bb0cb434b515b8bfa180c1fb515980a2139a2e9c45d0d41135e26b83810d42174c1e75157807a042a85ac04721694556157861100fe09fa094c1b701c604a28a9c4d722a3116c1e9513d88aa44f28a7c0c50115453613e827f031e1f3a8a5c2c5068d45262c385a2a28f11e4279849ca28b1e5c3c551438f1a168a8a0c48b0a85043e06e81648213043c0098108a27f1214259513d86fa0f3a89dc1fd04d144e62d0875f0f450ee6302869c875f0ebc00b83b8a26f1c9c16851358a96121425a51338ee21e342d08649093544c624284b8a24b057c0cc50fb8d1a13ba87ac68d05f943c624184b6a1db1e942f550db890612d286bc79f0e1d43361d385b6a18b093c1a650bf8b1e17d2858c54f20bf057c2a1476b8e8e1daa82bc5930b2200aa822c4850a8140ae15590f49f43189c0594f83849e17da792c24f068d3a1e15886409cd318743514e47857a0d0a71cc5890bd537fe305869c9b0f11ec298499980ba030c05946f78a9a151a0e3d0fb0b7d01c60e386f700e11eb601d80888e7700f4108470b836a032c87646d9805e011c05b870b0f5a1b64360470b82ee01c22b0c5950be9118e245854085bb06dc0718164839f184421b419d8a7a03aa0a9c6850d45045e0db812081a306ac1728116812303740d8818102c9000e7238dff0006054c71c80d1033a024405a8e11016e36bc01b91171b0e073a0cec00302a61cec708409183c20672001cdff012238e416e80028123054c0488e39051207846ff870b08c6436c16d8e69067a1582231c0d102a602d471c81e10e162664231473b817e3a0a385c1531c7202446f4828903c239a419e82e50ac11bae2cd90be8da3167433244e38c621a72214c55105ff19ac34e41af815a075a0a9ce3903c2000c06881531bfe38440ce8dff0c7e) (ReplayFast.packedGroup 6 0x1f5411f88f68fab018c030823f107e23848008928847f0b0433b858b047d157e48789110b1219dc11fc21d038d08f633d85590cce21d434e41a980c6017c2a785448293052475684031d55052620284071edd002600484bd027e0294050867b0d2e019c2b886a10292199c2a99068829312f428f406b8aaa035a033c05d003e004402f8ef30a9e3bba029d00b1eda0b847f54009897a029405080090ae20d7409f8739012e008c02f8069079a07443f2882902263754029881f0ab6206a029c1a900c601740298061029a052441a87d5121a157c0e08f4b1d463d447a7823d047e019c035836f215520a63fc855b0ff91f9602f806d0fca43bc3fc47e5822637ba1dec14d00db3e3c7a482e11f0901a60518021044100261ae813f0e72018c02f8ef30cf600242a285470ab211dc06b882f0d2e035c052809700c60174011801100c211d41d88069102e23c446a88c100de119c76c8ee904820e4c74c406981ae13c403688290ede01a43bd88b90bb6425447040d780c6017401180110bba0ed42188639086d01b625e8fff103d002609f867b0d2e13c4779835d0cf20b0402e80230022018434d854d07620024465883b103e23c446e839100de11e477f8ed504822482004c54d1de6008c00883b1014a025c23a869b06ba1ce402e882f0012205c46a88c100de177423388f307263ba2004c02300220ec4030802100d222e42ee800911be083c12087e480d312f4052809700ba014c011801100c2008402f83cd08ea0ec4034881300de1774466820f073207fc76340698722119c7c88f6f2006405477481a501ae011c11e823f077a0f040368069215520be25e80a50146008c0088021106220bc2ee85db107a0edc110883f07aa20b41cc821d078a3fb2414c84f228d0d763c2813f111e0d7443f8ef310f220a4011801100c20084784888b0bba09044438871101f0ed410787e5872a07fc7db435d8cce0294050852706ba203c3f2855320961a742b8867b10eb18bc35047e586ba203c3f28828909b19ec28f86968fcb21e444180a5012e008c00887e510e221342aa887508ea0ec423383911ce92136333805d00be066434e80ef10221dd43d285dd0bfe1824443888b236221d21aec8830142025c00f801100be05bc0a6835d209621e43f281d1020e070407a8ef886bb220c2938829014a0284031805d00220184010805f0ae221f42ad8f8b1d760904131888b06ba3e023c2c6ab11061ce409f91870d563ac4757881f1de619ac75787850d3a154442647859de617fc3048784801300244714eb1827e461c3558eaf00c6017c780881f11e23c2449082411e0e053448685470caa1a7402e802300220184303860912360edc46e839900de3b52426cf090f0b2134786878504823ac2426c06100be213418a88e304823e1a786c0a300ba008402f806f04423a82784c5ff00113c0609f91870d563abc7804eb180ba018403783151da53a8675a8ea105c23ac2780c69b027e207c780854d121a0534783800912413c1e030805f04820c547c34f01827e0c5440f88dd00de23c4031805d004600440308ed3048246241ab891b076e0e6476f4eaf91063abc4788883058219cc03180610ffa0c5c2888ef10d3615542a788dd121a11ec77f892104820f9c7fd4eff80c601841ab85fb123616141cc8efd8f5e3bd63bb849a9de3017400f801100be3bbe08581989d7b181c34e4eaf80c601843358ef30aa624343fe83171d5e0d5c49082411ff60f9c38688dc9d5f217400880610042246c10982051f66090434e85ff12413a6647c835711e53a5e7858f0102e63a6274ac80b0fba028404b805f107607440e08f769c43184c3514e018b4637e63c887229beb017403082b12335236615d80f305a5226615d82d2904703bc0cc480d80c6018402f880d06ae208c1208f471dfe04ac7ba480d901a0974008802100be084c41082051df63dc40958f4290ab05dc7a0484d902a053446c484983fa07fc42f484783fe46423f9c81b122609043f7413f827e0cca3f7c06123261fbc0b981751e111fbe8c9805d00c23a5c0b88ebc8f0b463c41142eb8eee1f14348413f86061ce4051806300ba004403080210cce088417587cb06c21e1409f88490fde082c41387f303fe217c1ab88630482181c34e85550a9e213442a83e71dae09947fb47f380c21fca3f7c36100c2211c8a6413f8f960d84333830300ba017c09f85531de61a740cc80ef0fde211c415883521961c8c3d286070c1217fc842883d105e22644204847802200848d2860f04211fbe15d80110042097410582d30e461e943f788470c0e18242ff90851142225445288998c26162444bc3e70bc9211e03081fd0fe73abc3f9833d1c411fce7da8f5705ca3e9a3f7c8990c0e17fc842890f1226184c2f4c5890482179a09fc7cb037a017400f801100c2008402f810b03321a6c2aa854f04fe082c09f88ed0ff220d407b81fd1de23c541728f1a827f0aec09f87e7112e46b444f413f857604fc86582d10bd203dc0fe87dc8bd307f4418413f8e461e9409f87ef01ee23544188009210a17a447c47ef8e3a42043f987ef08f6002433d86a5100a15641f3852a827f1c943bb806300ba04fc3f987ef0fba11ec0fe849f1e3e101c74a413f8e4a1aec09f48118a16422a3c2c05d003e004402f886d0fca211c44182bd0f0a))) (q (q (ReplayFast.packedGroup 6 0x20fe6ef812f1b8120ce33d883f009e20cc71e8019001e2314451810b1142013c0268ddb009e04bc6de48cd8576080c2c391490cee4122419c83f0cf620cc44ac8951146231646288cd1202145446148cd89fe140c46448c58ff61fa427d87f491470144026848309d5225644a88a18ff61fc428387e8912b2254287850b1191225647785151179222e47a821d10ed20ce41f800f00363a2c31f8e55045620cc715487b920a087443d487f9bae04d4704487990f221fc443cdc3026236d243fc04d026e21f60958de090f301346eb8db9025a38223dac099015611d431f87b5223120fe34a883e90eb15540e848718d3a154c2aa83b090db153c34e485581ee432c39287772371214e7bf90ca909f013c02682c506012136308820e908b18e4884484190061fa41e287f4907f20d472f800f00361774108863f107e387c1158e48907f013c718483d8aaa446241ac8310fc71f8c18983070fbd1f8e3f1831f108920ce2ee82109063013c02682f8905f03dc8a3482d8cbe198c0fb482b858a0d22414c36b07b20f1a410c10b020a207e2a984b29037005c00e80230052409425b4749887a100c1f4839f0e921d7240cd04f079d205e22e83ce8bfb16542fe481586ee0fda409c6870d45203e246880d870a1992405c3ad007a16da2f6c4590bda0e141fc48058f4a1e0a3fcc79f0e391fde09183008fe71c9c3e386908fdf1fbc3f9894701ee29aa3f9c0f301f627323f7c973143603d45c2477f8582053483d417b8a5a1dfc0bd47e58c5e42123eec6230fb71a0c35047d589061e1634686648e730e5425087750ef21e4439385a70c960b5239bc3950e5b16242d0457b8c8a191c8d545778d0e1a922afc48b0a8244f42774529872616821dec64909390ede34d835d832e065401b808a867f1d943c9433d8d1a139211fc5892272179211ec5890f161e7c2f241a98c22021413f41498076023a06bc58900d7168c034d1370f2900266fa8003827e000c00488a7105621b405180110042088418a8069043a228c2eb88a1041e07fc70f40699056018c02e801100c200847eb8ecd1fca09841318fdd1f5218ec31f820f0b6a10cc7f38fe108062252004c003105621b4008802100d2176c45185dd1142083c0ff821d1c31000e1ae82c10f0a04fc39c806300ba01840018843001219ac779891700a6239c784893304820f9c7b38ed71ff60b7c037833f104a1cd42a9869d0f4a46ca029c5510cd644a2004c785000623f4004806b124a210c1ae813f0e72018c02e860900a610d42a68555122e20940a680d71e1224ca06bc2c100c2017c1208f891f0e3d1c2bb82df0e6d014e304805280db1a0c396406b80c6017c23b847b0dee245a029c8430146018c03080210c6617e449982410442018402985d7125e0874716405391a623f4421802300220184010880f1259002639c813f0f0a0d7400188e711fa249405280a3012e008c008802111a60ec423a82210679000e1ae813f0e72029404b805d0046004403480090006035c029806d22fa4634278806b08ea0ec411e88f11196243446e847b0722126c0d4876f210214ac2028149047e3fc219ec46707223fc47b7823f85c2403a11ec13f0e720d7403480090006035c0298023002201ac1d880a5012e11d4010823d1062230446a84670bba23cc1078393047d08f609f873906ba01a4004800301ae014c011801100d60ec411e83b71172177419e839911990ede2ee833d07220e5446f433d802200842ee820f10923f147ad82e11f5508f600880230fba20b42ee883d076a0e541898e58820f07fc2d4406d8e7204fc1ae80690012000c4268053814a0284030805f1de6412c2b8806d0fee214c1848ffd067a014a06bc003001204fc034835d0e72035c779904b047a206206bc13f0142025c06b881f03a2041c31f8368820f041c40988171016008c00880210bba20841da820f072a08fe0ff8fd0820f204c031805d0046004423388150bba18241da843281af002409f806906ba1ce40508097003e004406b81d1020e15ec0a68f09047d08f605280a100be23fc2b883bc81af04fc034873900ba008c008918d106623ac46280d711ae01bc1c883b10351035e2a680d683533aac76f82e11d9d000e00480a5012e018c02e80230022017c2ac80031de646342a281a91066240c40c88eb0a9a0ec423a88d7118a01bc1c884671dd1000e004835d027e1ce4050809700c6008c00f801100c208f41db8003121a206c47f891320960d5c47681d1020e1fe446383b5121e070407a83951e1d000e034806300be018400180a1012e007c00885290abe0744083857b101620343ed457b80be0174750919d23060b8442a8eec8abf028404b805f2096240c40c87f703a207046ea8f7705c23dca1dbc67b0142025c030805f0bc208fc1db904b1066240c40c87f703a209040a681c11ee90ede03480a1012e007c008805f076e202c0a681d1020e3a546ea82e123390ede12085590142025c00f801100c2074408387ef103e1a8431985770af63e6211fc0a1012e007c008883511fe412c0e881070fe508f6784823d0aaa154c09f867b0d2e1564034835d0e720294031802300220184010805f0bba176c10783cf0d42184c31a8369031a147c2778477047e210447c88051226000c43188490a5203dc77d423f804600441db82c10abe) (ReplayFast.packedGroup 6 0x3722422c3710ab91f5e2ac9159009a38547458ded0af2131c480457f8ab24564028804d1c1e3a042bf8de70983130448047c5840a0b642e8cdf90b51136602884c99cb639841ed8e5e86e70074007866b0cd20ed21b8c019001e19ac085435b9d06101c6d842e78d0e213a171c6690c1a40b2146c28d0fbe248c1b8891d05ce13c433786910f8a1aec1b982e3009e43ac29287fb0cd612b40a1814506b60f5c26491191c7513261eb85bb10890d6e0d087df1246247433786910f861d541e187d7008a3a841f185bb017e39ec31a8e4d050a025439e828503423994172835b06a90dc617387df05c643ac14682e305ce1f7c292866b095a0dc400d85d712321cec71181ff1bfe20da1b8c2e70fbe0b8c1468525095a19ac2eb88da85cf13641b9828d0fbe248c02683711d2237b46be82e7123a228c48084c911e61a44028804f0f7a1e342e886230ba90b9e1e282e69afb02ac04c8e2d1cee15441eb84751d15136673c82e286e70a343ef892300a20dcc477850d1d021f7c292437385c61364256866b06e60a340288e711afa236e48c83932252236a6bec4ad0cd63af226cc05109b10dce14682e300a20dcc25784d986e23a021b9c7df12460144477850d21d63a021b8c28d0fbe248c28082e791fe2402171c2e300a23722171c7df06e6374414682e30ff6146449142e3897a373c26884d91b9e013c6de804d1b6a370c02287d7124637ec6e68873087e0dc46be82e31ba60b9c2dc86351b82013c6de85df045616d46dd42e78fae0b9c48e4d7d814e026405f80c11b7243e46e04371809a36d40d58dc485cf0dc40278dbd009a36d46be804505c60b9c6e982b90b890dce3ef88c50a46373a1b8c04f1b7a0a3c1428dd30c6a3702173c6cd0e9a0f24005837306e2430c17387c885c716ec14786cd0e9a0f24005837306e2430c17382e30f931a4435c87ba8e9f373c1ed8dcc8ba30e242c285ab0b422462146c1830fbe0a343e48dcd1bf6373a002c74f0e9a17443668005023137ee055809908ea18e46be91090a490a363ef828c8f931f7c14687c89b131c8c3808236908b211474586331d2521163ef8525095a19ac88c90691d1d1f260c18dfb0032003c00d88451b1238a47459157095a1f241084845815602644224e8d9d1a1492750c04f1c7a43ac71a4e998aa239e274ac65f0cb213aa746c4ad223137ee05580991bf6211623a8e790cd6211273cc019001e042a716c0ab014e12cc24184850ae23a441ec8e789bf7060c3ef8dfb051a3a2a6fdc1831b121f7c29284ad1bf615747294dfb809e08ac71d4def8b6a1cea451c689114536de84c82d89b3b154486d4d83814e2e1604c81d694d7105488c492988464462493c01d001e418a489c5b504ea083a481c6691d7922862d8869c90831a7430483b28f5710ac34e45838a9a2412235c3ef0be9060e3ef8183051b144c28a8806830701441f48e81009e38dc0268de708ca11ac3ef80a70132148c25e85831c1e074473381ab05ca0a343d58dfd030606046d68dc900aa034c86143e987ae0f6c232846708d61f7c05580a70032228473b8e791b06240c1f48571097a13644208dfb02ce154c34e862f0d4521060268de5009e38d43d58e6487d3360c73c87df090a152c29184bd07d2151c34e875d8156007442043e98a4e360c0278e350a7e39cc1b783e90eba1d348b590691cf5240e1eb83db0a4a39da450c7df114214944814911834a3a32482c0a7003240b40b34903803a003c45083b50b6a0f6c7488e2b11e6013c71e86a30c6a2352450c88907b602ac053866b11ee3a4447f88f90ae118660278e3d008a3a4c450828f0c3123ce0278e3d009a37b4343869f0d0622844798e6c91ff1a1445148f98a961a7247bc88909560bfa47ac2032191233e4618db91b3205cc6db48c39186367c0ba8df0918705dc0b88d9c912b08142d4488b8d3a222600e800f0c1216c41d948418c1217fc1fc47d380aa016c3e98da7083a39723ffc7d121691fa614782851cc618d472447e389561a723efc8950d2a1f8c44a8051001e006c3f4851b0bb6177442087ff0fbe08441018e24910b161c2d0487b88f24252418c2b106d11fa63f187e90fc60144027801d001e1fc42ed85dd10060ed43ff83951cb239c471a822f0b76393431a8e7a8fc7225434a88310fc521e60268e59025a3792439c05110df37241eb8dc69067013443c47e3912a21cc34a883300a2013c02687e31c6e38c46ed812d1b7a12bc71a83d711e91f8e44a88730a361f8c437888511851f8e44a88730a361a54028887b110a176c44483c50fc6396a442c113110921ee2ed887a910b225434a804d06263782439c8950d2a013400e800f11ee17741da8873110223244778885123121ce44a88330d2a21ca442c3951cb20b846f248738bba199c2ed801d001e0ed4028888b110a21cc189821d1cb2396c1eb88ce90e7029c04c804d10de119c1ca88731cb237943048131205a074470648f7912a1a54027804d0032003c7188ddb025a042c6de48f5862621ba479c2e5111123b6307869c91d703dc2504895912a013c007801b1c7a17741088e2b04563954471c6352109225633d889491c30f6c71b48df91be13cc28388c291bf232427a890091bb42dc16848d7840601a2442c885043a249a46ac22b1ca901a603491489143014474985bb1d01)) (q (ReplayFast.packedGroup 6 0xbe0c68019009a03446cd8177005e01540278ddb1afe06f40e480ef0152011400d84010da61b0437487430512060c6f58639051a108c2a684151bca24146f4836b1baa11141f580d5033e1edc0a785e10c7e213c19c825a851b01346bf869c851315540cd40d1803201346bf81c901a2236c232855d1bbe4014026804f1bb6007400783b30b6a09e61158dd881a301346bf80ab0132078423a40a78cd6199c29240738aa212e200cc0d100e60634000801902561a5429180ef0156029c04c86950a4a120c25c85530aa2074423a88e8803303440398001031a09e482380ef014e026400c800f090612e42a985510a9607443ec81670112230a13cc7df0a4503fe23d849a81a301cc00088f7208d02f629f8166816f082c2db407182ee02dc0384075918a007400780bd11fe0ec2039c18d00ea01ca05ecd9d0fbe15cc283850d124501d609787fb0fbe144c4034073831a034c0e480ef00e601d470a81a1017a10fc1e183c1088a3a2c40187f502323a1445186db0df21fc43618e77072200d43f686d3082e36ca05ec07300ea1f4470a80bd1c2a0a3474540bd834218fc72a80bd0c66186203ac0a7031a00040698073039201d4745843f170a013c71e804506c23954736828501820b940d587d1216501d66c5858280e7362c0e4818d025638540398e7707ae160c7454073831a04ac70a8d8b014e026400e800f03a2222443840338cb6198c1804001831a00040198073025e3982039c04d1bc100ce0268de1006636040c680ef000220cc0e4887907ae1ed472f4033809e38c46c086e11cbe034470f81dd00660074007807307620ecc25585b100e901ce000818d08021f4c06980ef106607240538099008a07440b7855500ea10b420d8da71cba02ec039836f0d890346007801d0b6a0ecc49384ab0036213403acd810d3900ce0c68d81013200bc01a80331b4e396470f846504f100060e4818d009a003c00d8de101a601d472f83d7087e39641f481ad098e1b247248001005e00cc6d389131c3d000626c8001031a01346f080d300ea397c0e4843f07ae39641f481ad098e034436d86d50512013c718804501fe249c70f81dd0d660dbc72e841d1b4e02ec3f490b481ff01346f080d3014e026424b878701fd136603a84d91cbe07241eb8e591b020074007883c8003034436d86d5039201d472f83d71cb206340268de101a6015400087d31b4e10042bc46c9809a37840278e31050a03043ff43e9839201d472f804f009a0fa439f804d1bc2013c71882e51cad03460c6804d1bc2034c0278e3101a2395a144c0751cbe0a3470440758156026423a8d8103c2369c53581c91cba111402d8401031a1d6c72c803506d601346f080d3009e38c46c0804500ea18e43f4863f051239246fb80b9034a1b223adcd810dc324a43eb407580aa013c71880a9008a006c3ad86c30d661b841f581dd1c82178470f825504ba09b403a80b91c91119600e800f0856119241ec3b1076612ac450481d88321a7239fc2f9110115e604c801d001e02241d8816f0af11be600e800f082640cc89a83b086e70dcc00e800f124e16d425588408b0702ac05380990c721a7443a84748af3125c07f446589560ec21aac54d0869060e0c1881c851b060c3fd42898b0644620f0c42722310726028804d1bce063472d828d06aa383c0d080d30256046436e86f90db61cfc73f80bf030607240b7817703c236b20c1c579030507860288099001e021c12e81e1107a39120f0c0bf00a201346f381a101a604ac08c86dd0df21b6c85e804f1c6e029c00c80590512078485a824308ca0ce40e4816502e237f239fc0511c1e02ac04c84750e7e23cc01780351b5a109473848f388021b0c028804d1bce034c0278e37008a1b4c6d684251ce2105c41e8e7d1c8a0db4370483d8132003c043804f00a238dc41e826f1c4a21161158e4e8da705dc369483d8132003c13980868e7f01446c2883c8dc301640f086b28da702dc039435580a201346f380d31b060d64028804d1bce399c0d5804f1c6e0d84727828505ca046e08d86e10e7e0d522b9c8ef0a2623ea146c051051a396a1b8c65f09710a3625e8051118a4434740418d831a15cc422828d0156026423a869506e2149429183c98aa2120c25c428d908a15cc1468051009e0134022800f1b02370c72d8e311bc2396422481ad098e0dac319863f1cc639242dd83c90e821b4c6d39117223121162b98051108a21ce72d8e5907ae397a422c573108a21ca474c05111bf383470983d71c1d1b4e02a828501721b4a427c285109d236e0268de511170f5c6f5487390e63732427c2891c7d21160c6828d0d2a1564028804d0a4a2114291437186e21a547464845894e1a1427747d78156026423a474f885640122b9c57306e6063400e800f208e12ac48188408ae70dcc2b9888a8aff1de439382d88ae706342558e791b851306331865d09dd12fe1e28ff2831b0a342ac9159109e13040c680ab01323a6423a418d89820a343a7818d0afe15640c691590fae237c1ed84bf07b223a42588e74831b029c04c818d03a11306146804f0036211446d874f098215cc72a8e8b1c7a0f5c73b8def045638aa2b9c55922b22312260c0510ab245640268e7f1d02379c2b984c091b7236c1b8911891b70a342ac9159109f23146e74845908a18fc3a7c0510e9e) (q (ReplayFast.packedGroup 6 0x3ffe0208ffd807a12e205bc607016d0fae1f582329ff734d48ca8afa9fef199c16286810cc920ce41982549fdb11fc57b4e878c163a1a7c5cf8b23212d763578b5c9f530aec46e4ef5872a1cdc77a8792885b1d7c2164cb59ade1abc65a473f9fda14e439f86a71baa11643138fa907fd3fc62aa909e8e7f182439f4fed8a723fae30c83fa9fcf1aac3568ca89fcb08842ea4fe1a092457a7eec399072a33227ebc0f7093920ce2c988329fa311ec7e2c507072a126a7dbc0ef05ad3ed602083b49f670e648994fab87323aee75d877509353ea601482549f33027c05882b69ee7080c7b94f91804a09527c7c0c3010d1d763fc82d08a7314e434d8f5b0eb93e2e6fc8ece9f131ab43558ad89f0f0484277475d8c121d7430580630d4e375422c86270b9a02ca7c2c23b1c713e0628787389eeb46a42504f7381f639f48af4f7181ee39e673c87929edf0e643964f6d8d020cac17d4f67873216827adc1611ea3441c2a14f498b163d227a7c7230f2245227a5c2bb1e9319dc35c4f47957a08148c84f438f461d7c8ca4f41862e259278dc66f166d22f600088bc9e2b0aec1684f138a1a142452b4f0da27a1392783cc071d9a2c6a780c0f712793bfe054844491d323a416b4efb80ca05fa77cc31f12a13bbe8d4843e8dcf1de437381449ddb070c0df89709dd319ec3504ed9840a3a8e15d8ea30e463b5618382d09d9f0aec18282d09d4716247514ecd85760c1410282d09d2702dc7494ec7881e0cfc2d34ebb8f221cb2758c6a10c261792757c33f0e593a4e74983f89d5b00e40474eab85760c2c168480d8706203272cc3991cb13a8e3c885a29d43176c67b4e9989ee14246a440b78052005c05b4e938162027c15b8840816f0e141bb80b69d1f0ec42db4e8d80720222522c6ab0d5a2912741cdf905ad39f63c987950e4e1ddc16b8e7b8c9a127a73cc777094139660e4833f081d395e5c58d858d562e0a3e9cd850d561f4a728ca8d0d5e2932722cc830d5e3472420c44d1081390610191488a731ba435285391c5b19741a447ed81f61fb21dec7770779389e1cc905a9bfb0df422a83f88e7f1cfc6ea4dfb8a9a36c434e4dd589b21a926e8c4f71a9936c632b83469b5b1a14332494b838606fc4f4490587fe113421c47b78f6e291a47bc5130a2e26da426c1c312951cfe39f884d0aaa1ba2426c90511ee21343a58d9b8f0e1f5a6c1c0af024123de4268d8304760f943a587dd0d4a19b4342868711ee1aac3568bc1192a32b465582bb08f2162c41a48f79b0a23dc3578d5f1ae6301c23d858b057620d247bcca7197232bc64e8bc708f623da6c2ccbb0d5e35d26c1c74b1aff35fc35586ad16ad35fe5d286af16bd35f60138b85802e042a50dc0170421281e1c283fe925319fc27249278d0e1aa2489c7770f25241635384590536096c01483fe920314242868cf291ff06dc071816691ef408415d858b20f123ce3de90990ee20b4c474c64d0939203e40783fe8aff0c642bf849c91b7162421647478a161d1a462c67b1dcd228e23d8d872106126a444c0fb01ee24ea43cc5871ae1213e8768782909b0ac442683ff004e213c43ac3490cba1a92438c69d0cae0d22427c16703620d9a426c47110831164320483d9c8e423486448358f1e1e8c2f5483383ce16da414c39520b9200e35786ad1ae91ffe32a869c8feb0c1444c47f1861622623f6c72711311fa610485b68fb306c405947d79a761ab464447d599ea1ab463647d38d5a32b23e8c0f701f625123dbc1c113511ed62bf84a08f0f1abc3558c908edb141c2798c688ed7071449b475b83da0a6412d474d86660d923a5c67b0d491d26283850909e6338a3a3c50709e626ca3a1c6ab12f11cfe2a686e98dd21a7237cc6690d391ba632886a48dc314242798b948db71424285897889af137426b46d586da1d22369c6610691067e338819e80eb06c403a46c9860620d2363c66b0fa911b62a5846c817b06e405e46c58a9e417a08bc0e3022d1b0e30090be805f1724017419d83720672360c5ef20511ace14c86c68c73173431c808a8ca70fec1fc848506ee12e231cc015002e095405883f88c33116435345cd813a027c12a858380520fe22bcc45f053602ca2b9ce270456394226cc65d068d133e102826888db057c06a446583ca0882222c2c505f510fe07b91b8885b080c2d144238c26204a20ec295044d105e0ff823722920fae3c686fe87d3009400982108787036c009802707830ed46ce83b2873f07941124373a2b617da1b7c0c701190dae342848b0aca1392146c56522810a2601e810c83930e648af419f89ee11e4267413b827636d20c6cb6b19a603ec52c41839a7e0e64691414f83ce083a06ac4850a85034605d84430f7102ae2e68816815307b48114099813227f41018a06813307f40ff8a1a80eb06140e8404f81b60bc4090404583ca08a2017c6590ca6197c0f782950445007601d808680330f742048031017610fc1b5801910521d2c3a687470eda0e7c285846c80330f742048031017613e427f839f0ed611b2007c4f909fe141469d4001831a072400c8001009a03bc6f683d900ea3792000c04d003200040e4804f001e35fc6ed8dd70b06360c46d83611bbe0dcc13c400f837a00640e4818d01de02ac04c804d003a003c0688d9b02ee00bc23a88db1bd60ec40c184ab0335) (ReplayFast.packedGroup 6 0xc248d651fba3f647da915c14721b13f761028f149f0b31f463791ff196532067ee8f8518e632042339133a2661d4c1f1522988ce0e4c4d292290a2a169c85ec7930eae0f8a7c2c5070a1626e2451c3e7073203fc4518775028e1e947c2834ca177141c77a50b18cf645725c2c15f0a9e42f48588547069215a42b582cd07f22e1485d477d88fe1df2914c1ff15ad1df62ad877d21b14626840879f2311489e1cc80ff244b244c2d442eb8bba0baa911ce4524431ab463d521f857603dc90ec3911ee9486e07b8f74a43319d48fec4791df9275e8fe8ccd09fe26c227cc9d719ba13e44da52178a2a336290ac0af08e9484e2878b68a423184c2ac8ee8a41f02c414d920d82a615c4353520b81ce0492904c6132109481e22b83faa40b1234332520387ca0e242175201a10214b24ebc4f50a1e275a8fec4fb0a2a271a8fdc7810ee603fa8f9c2bb03fa3b5285ec15f2179471e8fa803b033146261f390270a5e19248b5c5590bca184c7744eef81ee3bba85ec66306911b06162914d229615dc84290bd0d82137c6d642eb85d63d262a789029d63115c1fc46d787224172161c5591d6103f616186d701f9204607b88109a4b079c8c442eb85c6442417586db1cae3d243558b7f1a4a2dc27a4cb7716d22e5c5d1839108f60f9c9004d25973a2ebc23d91fc90ef15648bc45318a56471c29842eba3e60b8c43b82eb0d5634946768bff1ad224548418d15122e141c1c882bb120601b46b386770b163bf423c916b1a8d3496355910908f634947a491eb057611ec355920307ce47ec0368cff0cee162c8e8520385763404592839109361de439381fd05a20c244fd4f4988f6303c5ec91e923f934963558d2519962f8c28382bb00da348c33b858b0d721dbc24e80f713890bae43b82e323e644241758c071a3a33d48f18d5f1aea0aec1c88f4923d603fa8f2c40f04c617aa7a4cd1d07ce1dbc840852b0ab21f747a48d7285d70bac6728bfb161a143415d867306163d0634887bd213243e2175d10908f6479490182bb0ce60c2c7a0847b240a0bac1c891d10bae162c678520599e60e44175c2eb01fd480e23d91df180a2f441f383912403126c451876f028e420443a85590a55479668d8cc317be143415d8673061601b468c858b0f9121de17191f3221221dc48191e50d561e1c47e8bef1a66350468382bb00da34fc33b858b23a211fc696916b8d0a054c352916b08be15bc0c2906ca3a30f9c3c7878123a147968f991091a762fa466882bb0ce60c2c8f287bd0d2214644e551e5a132479416851ff88f60f9c28391fb8722119c8fd51d1a3a2409a8fec39108ce0f9c8fdc49b081647e63b18774a3ef11ec29651f5832a0664061808a8763005401483b0a3e719a4415914d2296055c8f8c687058a15dc40986250d8215c426f8664a3df159436251eba3d647728f6c5091e83143428889b4862347b41888f40a3db0c9c5934beb96ae0c4459948bd8ce619bc5f54877917a21dc18588faa3d7142c2878cf4a3d3301c2838bd8a3cf0aec33982e8a3c3478464451e583fa2bea8f1cd5f08f634ea36dc6db16e22e942838b8a8db7478c36d851316c5478e5b4850d170547862898c66a3bf2fa42868bd0a3bb27bc4dd850713a5476e18e896112ca0c444bc50c38142430a875d0eb231d475e8d483468e93475c3a489b313a6003c69651d7a3ba476c8eb51dd9a4e34ec2808cd0a3b713dc2868cdca3b311cc21a519d80be0d2218ed193063a46728ebccf509ea353a8eac3fb23a7115c22c8ee8a3a314ac8e3c147238d473e29184b2a39b47344b384ff16c9473628a84fb12d9472e8e589710a0a2e3a8e5c51709fa25b28e4c349069601848d451c78ab221d28e2c05f00c20d2a8e1c45f207d26ce28b84fd0a2626ca8e0c4831b59075e04b80a103ae1f2a8dfd1a90056056e0ad8348a37720ac0ad91baa37b46f4282851919b946f64da850113ad46ee415914d02ae048a8dcc09f0ae146ce58990d9161546a616582cd0055469e2c981f6a34b0c7c183897c8c7341d41a5809d0c72075c0cb505586960d24030865d22d5360e82a83fb1b0613ba18ec31d060a0c6c4c5519d860e2f1a85dc195217606628cdc0150115464e1858323063a25f2482c905086d463e6038305195d46261498254a30f06e4861518388fe2fca8b5d0750696456e14d86a2a2b319c43398bf2a29b0b143439077060144e62b8845f0d4544de0588570924f0b144938687222f0d1c3608664a21b0c2c1918988a213154c4815107839a0d9a3fbc2c50fed43e60fe82d09033164c2c68818a1df120c28d84b2a1db07e416c50eb86160c745e050c3815a41d285fd04d041542f634082c5068e0d24054815702b61fda411c065104542ce11d914aa0c318342db4eff9dfe452a3bec7810efa418239fc4830e7d132e265909f8efa1e0284ac7110f793fae3558ba292531824888473f8a3624a229cc5390e7e3faa783cf07195d423632582d6a107357c3578ca68d17009c00b81048b2f1a2c2cb8664a0ef02a41a35071858a1b1a39fc0530e7d418e3049108a0bf19841a3504f8a023522805c7210ebe0b5c80585a6a0530aec079830920e205f2811c54b090a12cc89a8377202b00fc1d94e938c0e3a4a344c6890cc9402e1c480ef0971401670082d885ff152c17f500381de44d2800c54b090a))))) (q (q (q (ReplayFast.packedGroup 6 0x201c18182d10576223439f480786c60d9414b880722d1219e433873e90d3237423d846d23de1a1417588b719761a8c352806d0c4e184c2ac9075028e14b443487830cae1e941a3823b2475237623691ef210647bc48b89150d0a0e3a43cd08123ed21a62c48ca722561a8c64186131b0d21963578ade8f0f15b4350439d8d560e72370c6850d4a15b4351905502ae017c173873e873b003c342846d11fa23ec3c3838fa0aa1a9408ac1570d4615b439f400fa0aa057c8dd800f022a0e3c8ac839d1a9a2c145c78bf31a86162410282bb061611ec46e439da376003c1c79159022a13dc23c839d0dc23014266806d10f11b860078115071e0e7423c84f7237645642c484cd1d760e545e844cd85760c2c3e4439d88f213dc5d18ebb072a2da21c7c11520aa057c00791bb08da35d46a791e3180e162433c8ba505761ebc3bb843f13dd045682a815f001e46ec2368d391a762bec6938d2f17d216248ac847f1706081407ec2bb06162372007d1bb20aa057c0a3846d02de1aac00780fd022a351c5fc922d13bd045682a815f028e04546b48c0f245a27ea08ac4790b12045486c87810ebe494c7a3411588f22c4c5ff8679057601b435c8d670f164652007c6ab001e2fba07ecb95173a21a44328baf16761b8423c855b21b2162433c8ad323f613343c0838f073a04543b9878f01fa451a767d2530f013b36603925d1e0d320633c8efc98f31a1c415857717771a8c0ab86250ae12e160af834895a719e4089909e801f34b469989d3001e48d23b2d2010e3911b6236905500be055c8428f610fbe1cfe313906b0d83441c059463987ce3292236c66705d61b04921846d0e7e18e43b282eb2486345c6b6846d23de35641f38cef23aa2c5469a83af07222e7c10681fd1f9d228e07b850f235511b631c876505d6246c8c3863905d61d9445185532486246c23648a38c721d941758d491952199c3608c011a6a2e7c18282bb1dde27a23b2c66705d618e436086af2486228c8f7873f0ec9228e17586390cce1b043578bc316b20aec9218c7d1966325c4518ca107ce32942c585db1961228e357863905d6228c9218553116611b60af846c91470bac357863916b2199c3608bc319162e14650922d135122568fc84108ecb32847c28c8a8c7318e48f7924315a6199c17586c123aa1cfc451873f112a1d945558b0d15f60ebc1018bba8ecb1cfc44a876518f208141d78c811d9a1e543938bbb24b53b360e4926a99033b3c5fd4c798e7e22545cb8b83075e07fc5ddc39907ce08347e7489595de3b346828b77040a1c8c80d879122bd1d962c48ad918f62d5c6448bc1193e08141cc82bb039201ac3c984f10eee03fa31cd2430cce2b4c3608639163232b468d8ba3180a33cc1028393112918e692186670d822b4c2c4863918f21d945558b0d160a2ae457382bb0cf211fc1c986b90f161cb23b2cad32486199c36085890c7231e43b2855317762fec5998bd107ce08141c9915f1d8e1e2c3ca80650f3e462439385eb028e08ec7db4bbb95a6490c33386c10b1218e463c876505d6154c34e8bbb23aa3202767cb9724ce08147678d0f9bf2457a640c20d03fe32041f381ff054618ec7e04c819f162e5a63ccaef1d9a34245ef8d0f24be2dda5ddc58915b231ec5ab8c95178231b463c82050cf211fc15d83931fc118e63b29243190111b6242863908d91d969218ad30cce1b043b288a3963232b469c8d1b174630141cc8205112b3b3c391879111291d965c282eb15a6490c33386c123aa162483c9261041a0ebc914876515562c1455c82031db11d9680d858911461cb43c587930f3e1d945dd83e723ca3f3a5ddcd4309ea3392451d01b0b122eec45183e705723f3c1029258a4532f7c5bb82031f15406e1cc901aa0f32b645ab8c9519122f041028ed8899b13342964bbb9a86343c23c83991775406e1ca8cc280d719ec34b830300d53b6615d858908f219e49324c8f8f2a1c0c80d4bbb83fe126c489915e95a72b4c5dd86670d820bac39f8c8f03ae461a652c67908fe41e263ccc79177e2b5c6528b5518d608142c482bb0726169c3ca872705a20c244d24c8f95a62eec640c55302be12142368ef30c73151c2b5863897772b4c2a989288d7f1afc3c54ad3970a2b4c92186af19021abc2c4923f191e11ec5dd4c8fa45231e25c2d24317092eee35790bb1f563192569c6af0cce323c56986c117763b645a85187a4c6461c3a5526d82be41526c3c3e71b0d49ae8af839319a13b365bb8c7b1d9a2f7a92dd25b17053e0607b8f80a4d32e0c4b88b6908f60e542878ebaa4cf343c1c98ce4a4cb1ae43c59190a4c71d2c7b08570a4c334bc5c18d2717d2496c92fc47f24bb19e415d90b6a4b72bec6448ecd17d149665cb8b33171e2e0c5b4847f0cf213d41ca8efca4af03dc16952558576494c23b900aa4a70aec33c878e8e7f19fc2a984830a3643bc25a803f076604041ba873f089613aa928d0bd020d493e3ab8792a0f341e48105229a45231aa926c55321dd3ede1a6819905723eda925c3890b4d469618c91a4a49316242f3524784d2491638b8794a487199c8955241840a035a91fc507247b142c4ce523b8bce16242c58cb0a47342643715237843a16fa91ac1130cf211fc84fc55b21b2133684f84cca467115c2b84d879b0e48c640285e4a45f00a424a522d8576) (ReplayFast.packedGroup 6 0x16242f2488187ce3432433c00111a113362c484cc909f1ef4348446d873211b239cc0f70e7120de1c98eaf0815055e0ab90c2900b491413547d588f23eaa3a6c157069111b61ca8cca85d7189c35142cb88fe42da161c47b1fd902a68ad83468037154c25a400f80360bac0548d6d1232246c2368d6f001e19ac7f3905522560b2c036814702be345c32e86851ad635641f383471a92162c11d847f058502a6175846d003602a43558d78873b162c2f3431786422cd418b8972871f079c847431d8c9a43e2054c6ab0151045627e8d288153006c23682eb001e24b4495866b175232d482a815f22560b2c0368d631a421a143438d7707ce354c605858b0576329200dc46d003619740548115123e248440242cba0aa1a8c0ab838e82b7256428c8ae6822b0b2c00785530152006c162865d0572198c236926d022a0c7482a86a502b6054c02f81570ada0e7488684b907120cc410288370e7d0cc668782d0863b0b2c35681150b1202a400d82c50cae0ae423690eb15b244ac102922305a21c8c3c885290fa9045693680a900361974236885d10b204546bf42cb803611b40548ba5163608141628c071246249432e82b924da0b2c82a86a502b6054c0ab856d0e9a27bc0e68309016601a43168d72859702a4236926d1abe006c5d28b1b040a003c2a982c5059a0b2c32e86570cc60bac8c78f0710ce1c8c89587911a3a0c74198915f07ce3f241c48ffd042502a635580a908da24c400d89330cba201693687d3022b4154352811502b51e0e3558bae8dc30814741915e873b0b1482a81810e990c769038d8285cf41ac1b440a98d56162400d865d08da003c17380a9063a4154352815300be051c0ab85590ada184c1ce86e10a5f1794402852e8dc31974352856d02a60f9c02988e50e7d0e7648a873e863b47bc173c01b24da19740add05517761a92054c46d0dc21abc56f801b05720814162846d063a035a00dc00f0cd6056c3c180a900362c641028b851aba11b46ba8d4d08fe19c48dd806d180a35c42c380fc8037003c335815b05ce1624054800f170a1e0c8dd915900362c145868ab908fe0aec02991d115dd0b0e427902680371e0c17380a9221a1e0c102800f05862e142a9919d08da0d241a381570476483c12a801b073a149c3898267053e201e1998362873b196c1c786a285cf003c335815b0f0602a42368b1b040a2e146af85891a9e11fc8dd8c070cf20aec1ce42c388da1f4c0078b850f0602a42a9866b08da162444086ad15b2327c895820524460f9c40384830d0a0b9c1a490eb0585201e3568c9f18f2325423f8806910316240078b850f0602a42a9866b08da2c6c1028d5f225634741f3886709061a141738349231e0b0e0a382c290cf357c2c48d4f18f211fc76644cd8ce613323c1c0a91746003c33580a915560d24895834700da057c5bb823b17422e5c1f38f431c711df62ac86a68a5b0e8425c40a98d5602a2216c64d0a590b9e17386c70906154c335868d233a452c8a6842d124e07d426d810309660de48df475d89fa142457b40a9801e19ac0ad80a88587149c3c087a3058614ba293c75f0e420b6416880ef0c96492c25c40a9a37602a4293800f08da0d240a388670eba2c9455e8b0b2366162423f8ece8ebb051c102877d1aae2fe42c482bb00a60d1c686823b07ce277c2f583090eb91df686c87810f061e944408c0f0efa27ea440c47f0b12494c029834717c608ec8d7486796762e543be89788dc311b46bf40a9801e19ac054815b89061a1488b815281531b84236800f170a35a42c48d47122a2c4c2a9919d10ce08141a491bb02ae04a41a38bff047602a490782bb24aa09540ad87a303ce07342f389e70166184c08986a70d463d5422d86831eba16ec6b3487782263d32434c319194d219e2368b8517391f5e18e91db064a2d7a370c46d170a420a216c553229a46ec24190db09b6249a1cec64f0e4e3b520adc23b06ca0d9c181829f1d120b42007c2eb001e056c2168d6d1a6a2e7c3709055028e057c6ac87d7073a30023ebc47b0ce60aec0368d6b0b161e3c8e887811a2e14b42aa86090ab21ba2370c00f05d63f9c0ad442d8d56056a1cec6e123750e3e312873e82b7003c23682eb1ade34f45d49055028e057c6b1815b0f021dcc40889f482b743648fb88771aa5003e007868523de0e74216838f02b64154352815300be051c0ab85590ada1b844338b1915562c3455c858908f619cc3eb486790ce247c39f48678b121cfc03688591216220448e820508f619cc15d904922911f5e15d907a82b710b41ce87d7073a0e3c216800f23de11b43e986ad1afe162464f820508f6201c162882b229a452c2bb815b134e055c8f884db01ee14446ca91571b1d201e5e090eb0ce63ea23ebc6ad15b10e3e007839d0d0a23bc478838f073a11b43eb442d801e47bc1ce868508da249458d8d5f23c610b482a86a502a6051c2ac856d174a1b842968205180e1e0415d872105a20c0c1848806885b11b46ba8589124a2e9435186a50c26189c2ac9075028e14b43c087830e421e9478390b30bcd0e76355800f073a11b44338ab1164a16248f78b130d0a415435281470ab247dc216878090cf003c1ce88670d5e21a2433c39d001e237423d846d0d0a415435286e102a6017c0a381570ab215b429687810e421dcc43382051022)) (q (ReplayFast.packedGroup 6 0x1eb2950c0fb14bd4a7e29c8540a53b15b4773529b92f208144fa529994e203dc51052978d5e35ca94ac6af178d4a4e3578d4ea52327e407b8bac8a5f0f9c297528f857a4a361208342a46f19dc91b528ba19e3d0a944c1b5036221d28f2cf610e9647948425287868a067488b5285857619dc10e830721f216fc3cb871ca50701ec14142478cd6091a751c2031d454a061c1853b07fd444e00a9112a4ff1ab44d3527d8aa20e9c259429788be0a5a93dc6850ade1a922b0c45f08ae158293cc1b9069144fe5568b4704822eaa829c1e50e753de634d827e8677154c19d4f778906436c259803f20a51afe23d8589073216841f386be9dbb00fc2594eb58b2a3b720bbc1771d6a05d47bb4f0f8aa612e2781c61b0ac105de0bb8eb485370a6c12d4ec18cee087489f444f889e0f4a75fc55109753ade75b817502e23b0275bceb702ee3de20b9cf0302e63c3a75acebf02e23ad293bc1fd03fe2ea255dd277166a07f455d5277840607fc54d413d827a04cc0988e60827b378409e8deca4eb38ac0998dd885eb089c11182f503dd49ce8b782529e83140433883211e8149c622b8814a4df0ecc0138104a047408c2a3526d80de257a7f4c0131fd10d061608340a4bb06e40b248878376049a09bc137110d4026020802b074a49727f4c02707653f8e0148027059e0de216fc2df1fc60b9480442df85c20b7c7f44a49951225240e28a48853328bc10e8a8883db07b414c8220a4d7495411380e7015a04828c1c0e32305115622a837d07a9499e24184e8a48b180492246b78c1609f2023c2ed0232011c35b526581b60492930c29d044d497e07d8898a4bb010410945438cbe150c2a383851d61046617482ed0356046292dc54f22211b9e37384a0a4b31a1435085651083115c1fb461f8cc6197427443518c06444219dd0250965090e420861f0be9078e19d81e306a2090a8e4c5651255013602691c901c600aa92ac1ef0449492e12b825303ea17d2922c58f0bed03562a580d4a47f08742e146c98ee21d4a000c6c9000148ee3ef90ca90cf22643efcf7f228d00063ef80010d56219a916d06f02f148a632e8b84843f087c2df50d9829a4362911cdff001d036606c80d30939485e3438332a42b122c2b284eea40b0af435c52019c6216ec72d47fba28a1702000c7fb000144fe160834f05d143363c68215229249240fc823b04f93e0e30e86c290b3198418047fb90b20c7c3fd48c98c0a3e0a000c00111913b762ff8edc925b021449648ef8a9e23ba488c60d219905762a7815c8867152c89f4005808e0012218c4330d3610c2157c05712210aa615782a9016547ee3c685a88c5b1a0c31686a2a3f30f1480851f781f6432a863c0cb218d47c684e91eba0de432a8f4c6a3053602a41a580e902cd3e863128fa0a10f11ec07a849d210e42728f2c36506c60a5e14b91689203240466b85131a71478e87d8e60a3c317dc35985d4a3bf01740318436a3bb017c0318546a3b7047427591d19f1613a25f5d0eb17d51fae8e885130a2e1faa8e8c7fd0a32232a7a3c47b093d31e67a38c78a37f1214244816c835f02740d751bd836205b2085c03f02153b6e2c98edaa37712341c351b38d1a48128d7cb8301fe2e5a8d5c28105060aac12d51a991ca3ea61938fa890d321a45ce508f86422d527fcc24104cd21f6704887d1b853fb61208ed90ff31fe42f34fbb874a121c25c4edd8c3617da76dc6071fd93b2e031908e923f247c7fc8edd04c63f0a48fc91f04be099476d491f9d9609847dd42b7812e028c15b415d82ba247a149c29304ad1e162458784a32702dc1ff518f816e0fe28c4c29304a5461e04d9214a30706dc09150a9815a42a28adc1e704b14536189831f167544364158332a1f7373c0968deca187027405884750c8142ce303858f0c6a17da84fc241107922066a388811aad423e1bb802aa0f70ddc42083f6a0f344347db4f079e0e30ac2868c3c9e0f14247834ffd87fa16441bb85b69fdb00540148e8e9f933f246e74fe1843a34da7e7c2b105053f266f6812b825638527e0d18317f53ede19489709d9f3b3c5584f47a3be144c7a348d18cc619844684fa986420ca44b24f8b88b60f3a0aac155032a06cc0764f8587da10ba7aed119085d3d5675885469e9b05642a14f4797962f442848bd89a3b347470f49b3936646f27a1c1fd04653c1e2898c249db307f48644ed581ce1992767cb4b04822eba310c5fb0c42094a744c2c71d113b3605783ce89ab1354332492b891624aa724c9151ab9347668e8e489d5f114c23a4e89859200aa741c45108e9361e14e82229b07360c4d8851719a1360e2888509136935be2a984850a8e061c89a4d5da3d6477490b8d3a9a531ef43b8849b01fe11e46a14d1d845638c2652c46707c53246346848f0592199263cd1e917dd2eee57b8c751922141c6574af7a3c214342848c6c93af1d1c4eb4aef859e1992472c8e506320c7c4d74adf823e43ea569c0df01c21992498c2c905f524b62aa81ce9257153c2a04927857a0aec5d9492381ca13aa490c21d1ae5247e24985428faf0c443eb491d8c3a17da188d19306212466334886c922b2454286851112a52456571851912a9242e15d820511f7174416848f189d6112c27248ef82be151a472cb5f064a25e246ecb23040a2eb2468c387235122de1ba83d0911b) (ReplayFast.packedGroup 6 0x146c027904a943f153c91149778c16091a431d2cf001d218633c83c50b0e08742e046e797461b9c5ae47838ab20f147b246e78dce2e9c7f585dd175d1b9e7a28ba30f06176c5d58587155e287c5d1886110c625dc0e08b6f16722df40298b89072a03d4373830323c92d262bb832b2126136c98282c921e92ce623390bc955f3fac5d78b3917263d145a48aaf220a2dbc5d1931924a2119c9218b7ca6330e241ca924d17114c5e31188129e8b4c5c5b74b4990c6218459c8b9321ca1a1494e81cb0e7e054a59cc4bd10c2218c98c90e506ce0d9400782b516920a4c98d832b167225dc089874b00da42144438bab24c23e8410e81b91e894c6e3c18ba2a633072c5d1886110c61aac5d790851ec21cfa773c5691dcd401e30582b1200e3f3a85ec529072642f298bcba30a2a25da8cbd19720b54c560a38546a47f19e41e2923ea6270f1474053118b1a2442987c587246d4c362ee83aea6170e647139197a32e1dd2882c5dd174d1cee2429001220907ae0f585ad0e753d5e07d84a09bf303ec0bc46a98b4637e4983446f816615a431586a90d3611ba354c5410cb61aa22b3c5671d3d275e4eb84f919a2272c2818d269d4f15442594e3f807e38fa130cf5704c23a9a344c58d0d114c26964896281b713ac06d88f08283044c0a05307857a0b5a982c68121260cac2bb88130bb6438417e82f9058e361a981c2031e9e0b62980c5cf21093d9e56786af15cd0dee2c38f66809f120c86d84b3007e0ecc013837b06ea139427581bb0242013c363502d8c0640b281cd0390d493b563008ed4a5ff0b043d852fd877613aa846d08d0b451cae102878d21321cac2d1512389e6389a803c20d0422182c3a84ff58dd6448a7ead0071faa08ac7fa52fb89b6460a97cc4db110d28fe07980f7147d4bde345859d20ca0054082464f8b0e19d432748fb857a23ea8b8d27b1f41173e2e79260a0730d941b182970d453d9633a91710b8105ae0b2816b03721502739ce75080a39ca7abc06504c23d5c1328f64970f027481c4a6d96d62d841cc8b62939f29b44e780f501f625d24e7c9cf01e62e1a97ac0c301194bce21c854d07fe10c2978c61d1025113622683f683ab025c05081d4a5df181488852ed8c160bfa975c0c325d300dc044414181e60c240a0923911314b9e4b183d0a00b080c80250eb8c3a054a5f5cbeb21d62e92235c60308d54b7e10192df05b14b96341867b0bbd381e7018e07045638121dbc60b076d201640285a2a5c7154449452e197322aa48ca8b9a81c720ac8a580e322ee0c028a1d1430dfd0ea61d48072a5bf37e42d252dd8406035a940c611050549fe2b78adea46748cc53380f3170148ce07a80f7142d478e0dc92329bc306e40b64135a3c604d46f0812f1b853db632d866305f923b633488ec90ff0ac41b144d59bba3a02017c6670d02424c7b682fd06c600bc26a9182827b04f443f51ed857a08149478241099e05d416b51cf890649f287dc0fb10a612827acc60f0b6d3d3627b8e269e7f154c8e74e47828e391a79ec38903f2457a797c605049e17ea09dc0c7010d04d687d813502753cae32b869c80a301440598023079d3c760f782229dab163c2db446f8d4219642fa41a3834611ba366c5cf22ed110e22182910d99001600283c69d5345bc12d453b83721a921b9c53b06e64a021eac45d07a93a964b183ce9d2f039476a45cb8376048a2e2c5cb0b890ede30483b68d9f02cc7d086cf1dcd377673b83d71d1535766ae8d839b0647b428c8513139524fe49f89450a1225326dfc5110a2e34d265ac6ab24fd2a967f38cb490cb219458d417782ee3a5a501cf1d1e56097c797487f90fe38524fec5870b8125566df812f1bb90986130826304be3aa2130cea504c23d6249ac93512aa280c07b89fc92ab03cc07a8aa4926b255449a80fb129d3a7e2a78f4c9d373a6c79e4e9d9d3a3cfc2038e9e9d3b10242018e9ca5b700fc08650b580ba4b441404d818562199c19b91a91b01002e85a800500160f1a536c94914da03dc50e52d9818e109c741487d81d2059209bc87d026e36e40968dd6912f162c44b52d78386427296ac4830d1103f633980fca5a711e427b849c9d67183496948b18d5a22c2452c24100c60174030805f00de3b5c75983e7029a2292969c551074e477a896c05d00c244b2968c01100420842918c05d00c24162295c3e7246214aa78cc26304c23c62967c611205917f603180610bf93696037841084f70174030827f00ba004403080210c1e084413d47a99db21ea47fc4da3a19e43226d0cda3259e368412f8da4a59f09841318e1ca59b018402f912e9c7f12bc1da4e1ba38a00226d1cda31c36099471f52cb8916152216acd8905a94b260148027059d4b1e305911086e315441d3837112214b1601384910dee49742a052c380c2018c1ab47e98c1e0eb43f452c18502031404452bf8b26081c4884345868a199215fc565214103c615f80f105a54af63558c94a5631aac5e052afa55e4ac295dc9611307260c07d8938a55f4abc95a52b98d5625c295bc6ab16654ad61818362a567010410852b18cce46a2957c6350ca21a8a956cb9f03fe2aaa955c20303fa2c52395c64b05a11c7e38f872aa5533a1c00752a780520ed2360c2a90d8127364e6850913d1168682485a0a54b334407d8a56a54701fc1414425884a))) (q (q (ReplayFast.packedGroup 6 0x12042c4867724121122006d36d117e1d042f18ccf184a334c66b8589118215dc40985db0ab2184c66a852b0c8a0032460cbcb11773a8c5b145e380024db445f874123aa19ec1d78cf71176230446385e317af0cac81c45e3800222ec4608ceb0b1219ec46383990cce2f3c2ed8ce90b420874442847708f21e2c92a8cdb0f2e3fbc8b89237013a178c7548fd891830e649b188c117ae0cac84984f110fe489c0ff8aea918311ec2d088c099ef339c6168cf908f60f9c67b85591d42162c668852b08462f4a67bc7dd0aee33dc5e98cd18b16334245fc8bf1fc94cbe8ca81ff05464c7e9978794a2d7176c6634fe598ca1abc66148bf917e2b82668c2c10cee1e3c04987a322d52b8663386af19a122fe9b685610e8222ec45f8c6b19d60e6439687950e4e47ac5b348bf87324d8c63988bf1183176c67e48bf93720c9444287930f2a1ddc3938e7b0dcd22ee614936318611d0633d8e688ac331bc3578cee8a5f054498f891c89030af45b044498f1e1ae43d1878b2492464411d824103f23d1457043c78d56330a1cdc6ab19c90e369b78cd8847f17fc2ca8e710ac213b47f283f6801b000466b858907ce22ec46088bf0c26189411f888d071a0e6c3d1875f0f1245242de85bf03ba4d9423f8481199a00348b8874101360f1c224852f029a1cfc5285365a6ca14aa9b7c6ab19a116862c382c10cee16829b6c06d0bbd3f960148fe4847f0f9c11f5369a6d231d43558c6ca6d7196473453698d5e1ab467a5359a6b230ca9b3c00120714d963c78559058215dc5e5536387320f9c35f9211047d42ae06090aaa6c30c0c42a8b6aa45f0094917535f99ca1aac676535d99f64d6e3558ceea6b31aac615505f81ee1aa2797c24f20be3cba9abc08f029200e476a53558cc623ba236ccd908da33ea9a9c5ab0cc9254e5678953156a06fc50046eb8cca000437552a1a54233627efc54d1fbd11be1cc8c6687e70fcc2375351972617d298fc59910813d3e98f8f4ea37b0004835861d0bfe39a41b386410cb211ac3e047db8c521f6a74bd1bd033539ce74b81229b5739cc6d5534f857a01a29a6c43b001d4d2e30285f69b1b363434e51318a9644c213cc2791bb54d26180866309d54d1e30782469ea7044c7a94e7b81ee39ec1695345810a4a022ddc5bb1f8d4d0e1178e1c9f9b04c470645bb8b763f32795c6051e5643129a0c78b0f2a1cbc38b872723d94cfe8e29038a67b0f94810533b85820af45994445a2ee11127e1cfbd0d2a3f0a99cd2f90e954cde2a984baa6671a1c9994f8d9f1a0bb299ad2eb09d545c68b88152a66739a4007475d8eba2c1427b8afaa66335b41208c52a55b4aac95647d980be1f62997c7171ff13ae60378d9880b7064c007816c8017356c07f8d36800f3d5c07d9090800b002c003800480ab015402d8eb88927409425c44918cca124c248802aa65b0a2496d85b6a657093c82c457980c215e22d2c5870406169284dd09b0d21410e2e583009cff14e473f49c99392410a572c48b09d12ad65728953156a2a840a08a009e333c646cc42978d460a5c352531f897a26cc67a84ff1375433e8678238a5af0a8c0ff88049e9f26cc4ef8ce30a2a353a21ac435003a10ba364c2031e9e47aa1efc4f520ba1b241ef52138b1e177a294c5870a51483e93e865f122147ae18c88f4a3a347ac96b4a37927a28dc15e831b235946162c3920ea28326bc843c1c1063e4c7a43cc20300d515d60a686f123ee15d443c871c9eff3dfc8454f778382142c8434ec19eee3b049098b829eef259c4b8850712d5013e2ee804e9d8314542858b6286830d048c28ec087431abc4b2404f8cfe120c28d90ef2282412c7bb804f074247428e7d1cf0db54ca60dc8168a64f1abc62c532596d21abc5a653238d5e3392990c6af1ab14c7e07990cb263b48e498dc51502894c6635789e0a60b0cb482552eb8d0a0dd42e983cea5ab1ab460c52c580ca10da216ca3d01e6267205dc0bb08594a762c59236a46711641fb483787ce20da74ac1331b6937e60138017021927267c58e948de305348fb906f1bf110f691989c901f625ba216c405087a1ee20bcc1790de61bc43909081085a0b4a429c85321154a6694e929901ea03cc5c5529d93a6253407d897886830d3c1a0524f90fa41cc0b25223857a4b72907c2030d51479e17884eaa0eb41d45ac831f1351478e0e281bf1475465e2458565051a1a1416e84e8a28319fc7bb84ea909b21346568a8b037e27b2882c93d147a071452b50f589423dfc98350919efe0b5a822d0450abd41d6192831912e5411626d82dd228140b630e82bea033197432b86631d51174e2b685d282d705ac2a34feba38a41d2431d02d10c5038e16480e29f9f19ac96a4f8587da4b12760c30d1d81090e2ff82429eb702b4907438f84e60e3a296c5510a593d1615886b6923b17fc48e4e8f8c163f3a73fc54b2089062e0c592ea9ceb1a1494e4e718bfe3c0a212c0c7084918862ff86209bbb182c8d54baf8c0e3a3a095c12f02551d1e2a68f8489f31d1c27c48198b2220625d5c30b23cd2e9e2b58f5a8b2f0b1c2cb437f86ea0dfc25c4ba381861eb25c9c53f23c52e2601e909089ab13546ee83db07b239d226ac4d51ce20f7473f4b7d8b0e13dc8cb484d909a07040e28a4a909b21344d64b6f8aca152c1b58dfd20892d769279018955f) (ReplayFast.packedGroup 6 0x3392006c00d0336193c1c68cd3038e2d8c2ed8cd50b0e080c15e851f00d50e360cd876d001a15d41f9854d0e82308c2ba800d07e615340e3819b071a1d042ed876d08f219142798bd70b421bc21f9c57503360e343b681c70faa176c536818d184a2f5c1f98bcd19c23a8c5b243f39902296c5b68bd501f60fca640c6750b0e11e464082bd04064302640c58715422ca48ca82c12091309652b8cf319e22b9c5b49341232929b60cd876d0bb61f542ba8a6d1847294c6708cbf07323dcc5b24a6d88f21f540cd838d0aea071c32284f317ae29b467e8cc717aa16241cc82c119012f5e28f909294db16842ba464599e6330c322909309e23eaa3eac19b0cce10ea378cb6d14b61f5466345a188f2071c2c386750b420af44668efd07322f222d0c1c714da1684594464599ba406c5e88cf108f216822bac6f103350fce183923a871b2b84006819b0c9e15840e3819b071a308c00681c7033615841f9854d0e8215d41c643f38eda00343228561038e00340cd8bd7071a0fcc2ed8c2309e611e430486670d5e31cc63885891d760e244278acf048207fc8ca878b0f2a1e7c38b85eb04d20f9496243f3838e066c2b08bd707e60e322bac4f308f21abc2ba8c64871b176c1c64bd78ac2071c3b6800d033617542ed838d17ae308e3578c6897af13cc3578c65147a2d343eac39901f6080c87a438d871a31b23b6c19b001a153c3f291108de31bc40e3464f8aca1d2a1f9c6af18ca31a4639876d0fa90e3666e8b6908f2193a0cdc38d001a0fcc2a6819b0c8a00341f9819b0baa4da40e3935d17ae338c67a8d0114be2dc407d923b228e0c0c3ba876f0ef21c54397872723da21fc5764bd78d5633746798b6908f219c42c482bd254a1ebc51bc77725a5066e000936907e61824006854d205e477451b8565239245c43ee83ed227a11cc0e6807d1fe20dac71f819a946f00341f9854d0c121a744638cf7038e1d2428e935d17ae1aac6808b71146e2bb25ebccf315ce2da451bc241040a365c8ad8d948c8b15943ee88ba8bab18749b5846a87e70e3400683f30abf1a142b286a487e70fcc0e3874926ba157c6658ce30faa34022afc6ab1986406c66e8cf316fa11e47a686710b1219143b782c10d710fce2af9369075e003430e85ff1e1240b41f987490a3a4d742ea867917ae1aac665846d15da28dc52f4bd79986406c52b8ae7146f01bc775467986de023406286408bab3c2430e8e87230e46f2122cf030b2a09142ea455f801a153c33c848b0d0a15943ee857702ba3a7c090855e8cf300040069369118e153c0e3874926ba19e4343857710263b9c2b58ef10e7d19e65eb8ce31a0228dc5ec84790b121ddc16086790f5d2f5e355901b19ba33cc5e8915908f216241608efc918f153c463843a87e70004058809f015e0fca51bcccb19c6448c67a48bb8d0a41148cb484f8a9a40f2378ccdf0a3e26dc9b0903a8aeb3eac63944cd9f66213a0e3c00d26b2071c18dc54d1251071e9ac800d184a30b46118b3f040630ac1cc85a90f161e4c3cb87772246309c2b2857717623ba43ee8613261e30ba0c6c61122210036000800d0c12133418d9243112600242ed86f1031a333c6698a51179633540e3847f199a45c423982b50c82187445d8cd6831b1bc400684cd0636224c2ba818c8de31bc4612489386561b944094575a486176c2ba8a5516ce33a410180fb0b0e1aa22bad243112611ec51b81c716da33c418380fb0aea214a449d24317a2224c5124a379422233452d418da486339c5b58a59031a28dc18f89b6946f214c2ba8cee91273ddc4bf46f18002133433d831b112630b461485db08f630bc59f88cd17ae2ec218dc4cd0cf60c6c6128cd318ce2d8c15e82030632035c7348cd686371bc47f28f671fde28dc3578b69063626d251bca11146e295a7f7cc6d147a3ddc4ce477f8d5e295a0e3c587058219dc10e877f2422071a378c4cd0cce00349678fe50ac21bc47b3d32318d51bc69928f67040a176c378464f857a33c43278cdc8de30af47f786af133a142c3784fef99e226d42c3905e8c9f47ac393864e9fcb304467dc6af18551bc623d80f721223f5a266c38d00024da40068609099a1d2467d850911a61bc267dc0010e92182446586f1a2e211cc15a85e39d421902266d35f1fde13349ac86f1099a4d647f790391fca1aac57385e316d11bc667d8aed16e24a8410286f0a0732dac0c6832110a53fbe00693690c12155434e84cd26b23fbc67d8aed16e20814292820d1b293fbe30485550d3a19449ad86ab0002232c5738b69040a0af47f7864500d20c0c81c4fef8ce63dfe185909a8c8b33c498b8bd08bc7081407d8645211513361c6800d26d2178c67b9359099a4d7a2f1c0011bea1d248b884731efd13362668a5f16e203ec429830310fd13369ae847b082a3f943558cf316d2133407d8bd110a61a1c18185e2882b0ac4304861d118e190434e841526d617d27f2c6ab14ad3dfe7438ea18c46177a67cc3e51ce133de96786511b024d140d481e7197a330614d86a2997b4b3c463c6511cd1230673885de917f133c86b8e3886a315541a846f19efe4c1a322c7750ef21e44393908c8bc700044659038890309148f0431b863606fc3784449a63e4642006c00126da19ec45f8741001a332466088b9184632f4662844917ae2f22224c47b22d6)) (q (ReplayFast.packedGroup 6 0x176c97689b7119a1d0497186a923aa07e41cf83e9024a15840bc82c112fe0c1c16887250dea26e40a081c101e6427466d497f96ca2d9c4b391cd19a505e65948bcf12fe2f34079814d156a07040bc473ba2de0962187c00726da1f94123400da6da19ec003866b001a0bac18782c50aee42140368e690e76254c51e8483222d28f6162867b0cd6498c2428ff720ca048c18082f505f9254e16292788e770b143058977068e0d2417f9177085b23fc180430fa6da19ec003915d0a364db433d8007085a19ac006854b1bfe1cec66b8ba722ba049c4db84f1061d21de5128a111d462972216d36d000e4c1451e800d26da19ec003820d22ba13c499c8cd7136e0c3e4a9842d03a60cb418781ff1f2a44140e18876936f2f4c4db8a5919de2dac0a08cde947b4db400393051479171e4b185c6947b4db433d800d05d6001c2ed82270cd637fc2a8838d23aa25dc0e9874b22ba0cb444384ad0ac204dc617899c8ac3293c52a442d976e30a451e400da6da1584216800c80d7161c035400d8e82176c5758c11169a0034639899d057a0c7c06b4aeb99f61abc5738cf1265e33ca4dace830c811dfe550922315d51aa66618cf119ca2f4466e8cf307ce11fc668442d800e4db44bb85610bb63f943bf842d0d5e33c44da86a916d12cfe59f8bb11d4630c2634c56b0e9530be99c830f0d5e21da354c2030b0e1aa2216cb4d18e210b48c24c2998d22d346368141133923364668bb08eff1dfc51e4c2796ce488c67548cd984e30a459f8c2f08fe233243ccbb117aa2ca42c382bd10f1294e343857714a6204a73dc61d0bfe43ac734910b0cba19649a883489c7f0ad48444e278b121ccc39a875f0e2a1e942d384cf080e17aa52dd0e50c3a43ac88590411d0d294e943914a949f293c52d8a2514ba294c49e83e7022608747b14deb87ca4c526f4c6ab136936be3558cdc890317fc30e86830b2a12047384835848220d26d5c2bb00d1335e4bb866b0aa64d320a0c1c109fe0502669c14d24691aa607986a88ecb05343b24cc98f161e7c9244c7594be24f428b8a56861f0c64594830f12cd2f365e6855b179d21de4da8cdd17a206fc43b48bb8aca22ea1a7cc3318ea0d3c5ec4cc58366049a0c0c553039a072c662818110ea0d241a5865d0af21a8a662d0db096a196c4744c8f839a072c81f857902be0d2a2b6c56d016531be0fe81ff16d52e1693a8e02826726e46358b8518de04cc7088e0d0806384a637ce771d16100c7424c6b998a2f245b08ea3199126e64db896712fe3a8c4dc4b859bca37ac2018de8880b2e14635840508063b7a635d00d08123b821adcdab06b6100c2048dae970b3b8c8098407201d2ad618f83131651066674b81988e331a948e186a2834b12e40d2933689f30b143a68b8524c506962418522801b080c5a64007801a001c8e2936d0cf636541958e69034a334c5b18bcb1d46335a0d2c007001a47149b690850e963d8433d8e6902ae3654195806d24c20bac3338c6b18ca0694106905503724a1c327849306ce15940de876d09f2147c48f8ab4834b4714842874b1b2a3d8433d8e6902ae0424175832b0cce0d6419c825d0c1637fc15890e5206e06d4385876d016a3a3c803869507d2005c02086fb25e6155c2b2853709f23ce479a8f051dee069438c4c6b82123b04508896716522db407a821d0d2a3c9a0abd1c50e7e072c872815698cb071c7804ae18ad21a9a50fd1c5220e333c8e28367220e287c0e59229159f2f5c3514a1fa38a0d9c88381cb17ae23a490686a70cb2114412192a891d344e435248db8d562da23fac4d90d45124e0ce8167059a445a003c00715c1066e062808c820f01bc96b4007801a066c6378c6d26d2199c91e8b4d000e319443185db147a31c407d820322921e4c3ca87770e4e23a2003c399020e28f47ab87750f22080c2d3864b000d041e3338863020e287c92d410798ca0e64635936301fe31cc3ba8e3f0f22041c567419b801a4da4333819b09e240ec2ed83030926218c3578cef19e2295c5b480fb260515fe0ff8575a32a0a8c6474493a6d2066c278903b0606176c3578cef2036124c3c987950eee1c9c5b48e7b1369066e9b48667001a066c43186af19de2da4952857f0fea2da433d85750eea1e4473488db19e515fe66e8479040615fa3fac5650a9a40b4245929e8aeb2da467292a52115066e9b4800d0d5e33bc5b48cc3203615d40cd91ef0aca295c95285771eae2f443bc87270fe9066e6618cef0336339471f92ad244d15d666e8e270eea1e4444285749c7f1874127852f1dd1287e2ff8a1e8927406c4428cf08337066c66140018002124a2bcc0010af11f6600087d8892300042484d9780024cfa5c4c00117110a5e00082969b2b00048f24cfd80023fd2674c00120d9333e00091708d9f000436746c180021b02666c00120ad32fe00090088677000419d4c818002475a154c0010551308e00090c697af00047d048d1800223425c9c0011d9529b60008e888e7f000439f42e780020b9a4ccc00121ed232600091688fab0004815476d80022662385c0010e151bc600091008c9f000483540b3800202ca015c001005519160009024871b1874127838c8b43184c0a9457580da33c20a8c61d1192093c330865902a20d345c986a087e71e6491b438d8a5e1a820e3c0fb01ea259a0cdccf326c6) (q (ReplayFast.packedGroup 6 0x1a470c8e11c75331e10e8cc6800b06ac0024e2383fe388a811c09d015a0742692c26d1a49406e7128e2907ae388a727ce4f1c7508f611e91909c9f38d41eb8e369c9b39341eb8e4e9f9b3f346f25013a026145427d89dea02727bc2818d4ea01f183421443878cc20e1a806d15122ce3ba23b7c7970edd39e607a83951cf21cda53ec9df1a9e070453e500984822c0a7fac395244a20a27ddc6ff04710f7e1c883c507bd22366668a6d0d8d00061b88eb3074e15443068fbb120a00e400092bf010e027c06383ff0e891cb63c682150e5a480c4464fef890a3d541bb85469fcb0b1402b8a6c9f5731ec1cc8c88853b0a743514fa18b1648127cac5b70cbe12da24fc649093d3e163048f851f0f018402e82809f0b18243428e7524f60bac3ea92a301653df62a684629ef7182c03090b488df0e4c2374e9988f63a6248cc60f12313dd689687d5250602ca7b9c65d19813cd62c58f349edb1e742e04f67874e44c27b1c1f901ad3d562428f5501a931b60078c3c862332d435683110a2e1464636449989321cb23a3c60d07461d1a679c2031e290c461888cf29e370b44323869086230c4478d47a18f4214e251fc889147e268279cc21d1e6b0f142e04f1b8d1e0c546bf86730d221ef484c8a45061232d2784c41d24c2190271fc103020233324a5c41d044e498486143118d5a1a3c71f8311221219cc34887bd2132252a776c58b25fd38fe18886730d221ef484c8e3e9d57080c0ff8a9e9c7f1a3c6bf8fe704063aaa681d0651b59252e3558d9b1afe252c4d3456d8ade15b2632c1c718ca28424a5c2bb24ad1dae3558b9e8c2f3bb43b5421f8b16185c10f4155824a049c0728154928f08ec13447b7928e252c3db8ca889af174c26b4a598b1a2962618c60918612dae3048e3e91b34bac45b428b88ae0a2a254c4a916d50c2618488d897b7153c89245d38d0a174a02bc54d1f09015602b80548a5b121c296402f865600ba557c67f155d0e0e190900486e702b48f4428b87060dca0f1c28b03c501368e2804c937b47146404947948e251c0e28a868ed71dac50c49b9872a0e4c5ed89bd0226340a1aec0c306d1043e4dc83f9015e043c1ae415981360562782c12f05d93c0e160928c84eb09d48a741b3824e06cc1b2492392461992775c72723e52f965f28eeb17d12f9628484fd17c93c0627b8b8e9dfb19c43398bf481db197c330865901da06ec3524ef78ade4282604c6730cde3022775c4f717e515160b08ee30a8a198c93c4ee382c2151a574c60b15d23d12770c0f323e118c62c59198876f026c0e583b706ce06e43184edf9cea333c04d81cd05cd18c631886a69d330f9c41a41159d32045276ec6731e3536fe69b8a371a9533be3378cee939b36fc4e6415d8ace122c0ae8f869d97009c24688f09d2f14445344e89988614144c94e85802e021a67dc6ab145d33ce35692b0906b0b0441a4cef8ce219cc5fb4ceb8d5635c2673c2b1143d3386574827c99bb03ec7ba4cdb884a0a0a669c0fb243933463558ba099871aac6014c73818609fa638c3331b2d31be0a3817c98d726e489a4c698c2210a2249c1b9092530e6063827e986315448ec4c2f8d5e3002616c2411da530a60848d98946f47dc07d8a370e49309e0569136984b19c43378b908f9b19c433786ad19310f561ea87cd0d41304606292e8852b45dc14a4bd38d0e410c2bb4bcd805633348d94bb7891e29225d8c6271025118e2b28462974f0c8c07b85110f692dae070810a852b088c14a827c96cf19a42c78c90967f30e427e8c3c94931a348ed49eb949206fc0e189ea96533ac429c4aeba30e425a574ce8d04fd29761d68ccc94b316444e4447188e611c40594a558b1614aa2f2c4230bc9083e0148017041d293e009808a947b3db478e435d81aa115c4dc41598396153c0ac835c8acf122c2b345f9a49617e24dcc4850a9605ac06e8546936f24ac16e92ca92ff1aac95647f7905605843fb48cd8cd6199243cc66b090a199208ac1151a6921de01b8282826709f4099827e8fcb3b7425a47b38aee117c40947658eca432a3bfc2c51056460c180473b88be1b02187c47901f6424424e408994da1992006c0850aaa065a003d36d001a224c003936d001a0c3c04490850e7618be31782fe8e7719ec734908505d61a947b0866b02f2146c93d87e50c6a0d9c3b6873b09263faa39dc283200e1ecc02090f082f339a435288e9207e06e487290548113001c9b692e3000e4db4006867b061e05e40048ee718d2193c2428a3d01120834335873b0bb626e492a8ab51a391cee33d8c690a96121433585db0d2a493c8114179947a02249b6867b001a0834004830f000e19ac0bc904b0bb6120c0278ccf0606495439d8551013626e40b48c6b10f2233459f8c2710ee1dfc0a68c6f00de3df47bd9029043a44fa466cc2d15d2339c52c8b6b00de05348144879800e4db42ed851b10f22f4a0bcca3d01120c3c9b689b70bb623346128179137221dc527897e82f305e45124a4f9d4605046704a3d8e824db2354c5ff0851024e23f809281130034004936d0cf6001c335860b05621d040448483199e02747548f450ac309fc826813380720842044d36d000e003497692e3061e1d048ea866b1bfe19ec2b08e8f1e8a3d6c12d8ea9002a009488984a30112049406180c702651586003936d061e) (ReplayFast.packedGroup 6 0x3c42eb82b5162e333c10e804702b62c122b9c3bf01f20a7c0fe840f0d562f7c51785d700de170c744826a881f19cc3f991f2881b187492243bf81f21aac188885d16662da433986910f861eec2eb82b50f3a1dec6678ba1171e087491f815b878a184c3be8f6481f3341c07c86ab02b6175c1df86ab03fa10346788bd1043a36248f9440d877e03e42eb86ab0a02103c5ef8d191a1247cc20687231a361e742d0929c881f03e428083bf03fa175c35584f10cd2103c80e84831cea1a142069255180a463c5b78bfb07ce15cc7d6440f83fa175c8f987230e021c542078299046d103e2eb866900de09a411b821d1a9610346b8824118aa45ec82a43bf81f213c42eb86070cd22db45b091cb1542120c3558b3314322da473a8685043a01bc92a83bf0ec21e2420686e7231e2dbc94e8b970c260f9c33c8ed0881b181c76a861d0d8640b483d43bf80de13c41df86e716de2e5c1f3840e81f3175c20687110d56281455c883915ce2c5c2e182bb043a1a443de87c30f7642643ce877b061203c43f88f1501f207ec023861302a61a9c3c18b048e231aac555440d8bae10340fe86ab0b86426c34887bd0e2242648f990f917be28bc5d982b900de251c1a345c38cde19cc601440d91b6175c30386ab166628645bb8ba10ce601bc10e86910f7a1f0c3ac879d077e1b9c94e858b0c26170432083c508c22e3c20682bf07ce2e5a1dfced51bce0e248b84047843a1eec39487c30f3a170c91f83bf008d103e8b5840e95432a842898aaaa16f162c85b518986520c844b051858c1e0a0a8c1c68b021d45ee342917902a61594249517188c236928b5c3dd08192d865bb851316c12db65b685131741248e2478922a1eb187487a83770d8545a6356901e92471a1449150f58c3a43d436151398c3a44e28acc3f525d2027412d442d885a0d2216ec2dd0601453e8bb8346a27f3e6432051398d86180481986411f322052819c63320661b0a859d189216544de76d8258a2671aac3fe512d8c66135288bd22f03dd33366668490a1ef22c48bf50e98d0e137e26f8300a1af16b43634f758c6a3dd20fbc1f70cc943362a6912883ef07dc32250c18aae240a84ac09b237141e64f383e71389114e22984510d4d2b8632784e315c138de31a86a6908b211471b4f758c66033c5eb42458c3a1a0c122470d8a9a1c32664ccc923210e36127911707193a5e3558a049d13425434846d1a09a1b4257fc41d06cd057634291c90aca057213ac03904e92bf63058f7495f3168498742c395fa2be457f82c321ad379e2ff917a8ff719dc10e87fb232924fe8b78cc085531844154915500fe43a46604517927e145c74b4a67a1ee1a72532cde714ca11fc53344fd89fa3a221f9c589219a0fca7b3c6ab17d1394e3558d189bcf11ec23c8a72931f4c9c61044fd8a2e13f44c740019ece00026e8cdd11a71341e355907899d71a443de878d03fe46548c88cea89e713cc5f741f1844a07b40f8891c937f13549b4497da0460d9a282c97d23221e2c3cf8505132625644df91b113c114168608505160a310c8d88d4292fb353428289ec86bf40fc35241998332341c8e342e186be379c170897c86bf393446f835f10e539367268e52a24b0e548994eb7878a26ea6fec587100916f61e285bc88db34b469f83c519b10fc61f8846c9a07355469f84f31ae5229634382fd0b961a92421c933104a229c42188e7114a245a0aecdfd02b90a762478d0282e73adc0b98d9884530a7411451178cb2247265cd2971971441622586a4a203444c1bc859c9d3f2b1c3514a078a4644d226fc4df0d4914ee29d8168920b15ac74f413b920a00dc09d8087085e027c5034f179e323c5a7d5c69f108217d2315c3f724e218aa5bec6ad15ed2a9634786ab0d5a366c5528c951f562df465550f78a6a1a8287ac8410d4d2cfe59f84f70a12310a683c03b1a0d22ee2a588baa1af161c97f4a8d838a06fc54650c7a1ae40240e28a8ca01326bc86b8a4c9997340466583e719d934860588228951f431c4a64621a27a17e4014862094ef29dc1e28a8e83bf13c40ef8f4e9a0f0664045809b02d916f62c385bd228a168a538cd41201230fa1c3c663070d18862cc862085c321cc1708e4e87eb4b0413e43f187e20fd469e46539a66053453843f587220e5469043f187260e54683416b8a5a152c1fa816b07e2194a86bc1c1037e32ba863c9ef038626ba30fc3d11f16187a2fcc3cf102e44f405885f88c4317fc31085f487eb009c2a583f502d518ae31586a68f0f1a143158786a183141428b8d08a16b34d41c88d169a0b0e4c1ca8d049bcf379c439509d88e6030c218506d8b6a177a4e1d06d09d126064c0821d1385425e01491889c7738ec71e50918d562f7a846c9030bbd3cee3558b1887af0f5c7324cc7998e2f2274ec48b1b59252610e894890df21bc6e64e9b9d3a3a6c79d4fcf8b2a3f3a844cdbb045636f2836c0af214d41ae01383b4a0bf181c2db50578aa615541d75049831e0d9a822c4b11205404e30385930b6d0f5e73383d71cd537960f685cf24890b86170888b911637927e6c63b05fd379e46f8fcd0262222e4458de69e9f404c7a7503d9d4e3acc32250139366404a21bc551086d40e673b8db308123a2a71ace3707b238d271dce3b07ba38d2815c2ad205309541a348d59c7a2354715502589aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c82a814710b21f2445d8711108e1e2c355908116ee2e3c8d18b968f931c4442387930d561ddc5bb8b8f1e9a2e0a366c2c10b0e13da135c10f04d61b34978876b0d562c549568d17150e314c3e48ed88d9b15dc40986870d1e452c162882b250e19ac4e681090fde363c29084db0d9a0c02135c10f1106043c13586ab162a4ab468b8a870fe21f2699887c884d7043c30e85ff0cf21aac58a92ad1a2e2a1c037826b119743ac240426b980207c41358d6a91071a3c73d806d20aa302442c82cb1176220a165cc090ed61aac6b68c011ad635646a487f10576162c16548bb8cd647140b0854b15c2201a441c1150d221ef484c86ab0fe121663428c708f9301bc7cb44f789ee11e43e448518722329241cc68f0bbd1fc69568b9f1e2a30023f5ceeb0f291f3631d82468f070e4c00347619a0a42d20c5c02502cd058e964880c821f175c07cc163021e03e4347818b12ee149419b8d5d1cc1179684a85788317043c884818b021e003c07c868f1aba1a3c35586ad1afe3e246558c1903fa19bc84d42f58f9a1a42087c10f02c703e47d4409387ce024a087c10f0ec203e48b4410f83161d8417a80f9000a1a3c2f28523090a152c89a810f08661f940b181048ec31d8407c868f196a14649b4477d806e45623b0c00505ea18ac07c86dd0bcb17943acc6ab2441179634786ab0d5a1f4c6558c9f0cde162c1f386910f7a08542f246dd9176159473f462ba5863b545b385a082c7152c0b145cb8a4610ca0b1c1631fdd111634384452295110e23c920485eb03e434791a901f22df43478d7f148a087c6cd41df908a3892080c65f1c7e3c3a07cc0050d1e0bd427880f91aba1fac4d9855303be436c08085a081f3001440982f509e2062c07c86350b9503e62eb86071e8a439474780f90885172e2eb800510260bd4278818b0cd21a3c6ae87eb136614445b785c306c643c41b3830301de1a2c0de8817225a31d43558ce5185647c45b445c389060e9452485a1875a0e94446410f98d644d42198377021d0bd600282f50ae718d440942f58bae0bd223ed18322610d7e0da876c85eb0d8c002847d0f6615dc3438bb10c0e19a417f836706be120c17a88d50ae6136c42c905e8a03120c86d87e50a0115ce25589028a23294c41545018d16292408244438a02110c32c8f5917464392284c9310b960be2280cedb21ca408c12d447d8d1e00142928edb1762088c46a44698aca15da221d14b049a183c07192cd058a19a414a842d0602333403b81d921c9062e9788004816b1a1c9b34005800a462418a8004808f0d946cb81851c5900160029109000a011c18886690c0e3b6c43680b50562062c7a240b5808e02d433480050c0e21b47fe8edb001e09643558b33180a2f7c5fd8ab9236e2eca023c443000a153c47680470009110e87a8ed4863b3d6c12b415b987603dc4c840b5800a44240028edb016a056c18882b11e8a24640c5cf5b143e096a0adced5123243d205ac669000a011c188860710da003c00485d7016a062c0ad868f0e92333c15a910682b719cc348840f0f7a1aac57d8b17161a056c564418b800a011c05a8f3b1202103a023c6070cd23b54023886d2271056e23d8eec816b0014884868f0db60014303866910da19cc34887bd0ee21aac5c18b7716d20e448d740478b1e3b54300866910da187481985f51d0e02dc3154005808e46240024047862a001602380051ece0c440ad80470bae00140c580b50d1e39248f981fd0e461aac3808fe1046d09ae10e8ec283170c440c5815b8bae011c76d82b1044a056a0c5c0b50bae011c00288bd0d221ef484c91f30d562bea05ac0471b0a001605a8047000a1a3c63c40b5808e175c76d822506221a3c0c580b4843f03ec13540b5816a00142eb821f04d603ec5138391144909ae2bd88f30d21087e10f87bd0d22191c3378cdd1461087e84c87711eae126c18e89fe816b4adc002c047000a19cc08c86910f7a1dc405a8ed50712416c07f86ab171e40b45cb40b58ce6011c2eb800502321a443e1879d0f7a1dc437380b5143228745098a110b1648dc8ff839120ba09aa05ac311008e175c76d80050232181c05a82b10bae089410f40b58dce334433986910f761ca43e1879d0f7a1dc43ac821d0b1648dc2e08613009602d41c485b7077f196435142e98d562d1205ac61320b6054c05a8aa682331a3c36d40b5a0b6126c2508b7316ca2144326847d01ea369417682e9023211a40d586dd088500162eb80471db6089430383110d1e001476a858f0c3a17d41bb92590e9202d2002c0470bae3b6c1128311000a02d605a82b1043f347482388d4816b103c33986910f7a426492f8e96800b0aec33985d7008e1a3c28685090a2213dc480874914ae33c4465925f043a162c66787230e3a02d43ce8729043e4a742e08bab05da1854002426b8c26285415f8a16808f341c023420186660da20adc68f02b5011e3478311008e07ee7a281ed03170ac40adc3331a3903e65d1818b1f29011e68380f9053e0c4402386ab0bae0ad40ad820103f62b9c41d8501199e2c12100c6ab203a220c66741fb83fa47cc39187010e2a3d0c135821d053201bc68c415b8d56472c42e8cce808f15cc02380f18d562ae2023c573077e03e4188867305761a443de87c30f7642643ce877b0d563c54502883b10722b9c10081fb0612) (ReplayFast.packedGroup 6 0xaa467d438381e201a434792b70ce61aac1c188590a4d0e0e2cf86910f7a1e34956919081e301a40788ea3070510a615d86730b12497c10f87230e3a1e4424c86b8870703c40348cfb1ece1624154c0fb070503c607881a300d216242f092b70ce61aac42e8b83168a4cec27b82a9171d03c6034842909023a8c0784481a4821aac493446199f60aec9208e96885301a400185890346167c95b86730d562aac5c18b4504824cec27b8b8f199e2dac30982c3a55a3322034c1a300d2184421480690346118416186ab00da34e45458883043e07e47c28dd08553333c73a868501360aa2230c0690dce0b0e20a81a280d3068c0298068848b282410f8b0080d301a41228e7b1e760814355806d1105091673d86e680d3118426680690b3e1aac69c826b000d01a600181a30b3e14c4339861b00d218745b58ccf09021d7410f8691158a0b0c3de4069857619cc00186090e563f7410286ab0f7a1c8c03486910f22168c2c2861d123a2dac3598ccf048a36fc59f461b8baa068a298c003034618745b58ccf17ca087c7b344cd8006068c37392b70ce618745b58ccf09021aac5c18b45171e1b345d044618d7e33ec33986ab14d2281451d82051e26426a1c7c3ef1e5d068e2cf81a28647009c0b341a383461d6419181a3053a07e423082bb061601a4729838f0d56035c68d438f9d6a39c430d820d071e3a1c8038017089a0afc402446183464242191c1a30d562dda0d1c3111a0e0c8c14e81a3041a07e4355846125da133429888271e2914c60368c02899b1a3c2dc80692292193415d89270f162fec42c8151210214c41f3888288c31aac379868f17d231e410f41a3853a07e43558b33041a13349768b970efa2e8431186830c5a1f7474381a3000e118441b86e68efb161c10e9143046d133659986730d1e2e0c36d84cc8ed7184c11e43238d7e0c8c35f829d03f233ec15d876b01ae1aac545476b853a07e435f876b19f60aec034866b0d562a242ff861d0fba1a0c3168e7114ce068a3b5c76b06470c2c19189388ed733ec33986ab14d23c4c26646f39e2a1c8c3c887c90b511afe3558a18853b0a743b5810f1fcd150e3be91aa8a4f3c045c1429d853a1a3c3b591a8853b0a743b58758853b1fdc3b5810f0d1e1e0c16286870d7e19ac35686ab0aee204c22f884712a635fc522806d0a4e15c4838829d02ce1b4a293c66b0a96121443c85651bfe150c56c814700de1cac10287bd0a4e0bd437984f1200605f2423d2f10fed1afe3fb86870ed6043c34786ad0d5615dc2ac806d1cd2366c3e98aa50d7e159464f47838d5a1dac087868f1afe080c423878311f5211e3558c18904f1c8c3c887830b5120162ff8eb503da09123fbc3110ed71fdc087809306421daa3fbc805262e1fda402c093060621fc049810f0fee0c8440986130d564ab44138ba115562ddc50c878b0cde161c037879721462012413d2ad22920c845d047fb872623ea3fbcd0701251fc625a87e524de12ca0abc62502ad013e2ed804e8f93167c3c14711874e40f20f9c1f31ee51a662a58f548b9b0c1c679452f804e2eda282c66b23810a2e32f828a847f117c64741a38c3608fa0abc61d02ad02fe05f81a289fb189439f443d85622ba2207c35913d50ba61028e2683f705bc21e415986664d9a049c1fb01261ecc5d8815921ca072c57e4159821e07ec04987b310264bc40ab8613262e2b1c0ac83fb05d2103c39f81cb20cd103e207820311761aac46582bd113d103e41386e71092211a174c10f0a5d05660ac854f0e7e3bcc77840938d1e024c165c2b1100d024e0fd80930c3a188c27e82e90a0a003c20782ca8a0b187434c44fd8126187408781fb001e189c12b86250b9a0ba630e800f00121894347815905d22f5a049c10f03f613f4049440f801e080c35589270fe2035c6028505081d1a6600780030d1e0ccc76f45cd87f614be35592ad162a345c6ac8d6d266246d2174c64f039a0802165ccef256e1c443558b4517424cec3fd4093801e000c347880700da1a8c0a986a7053e194433685590a5e0b2c04982030d56249c46587f081271b9c2c482e9153a2a6c5518aa715520b0404942e983fe1124174452f82b2153c57044fd83f61a3c2ff88c7100e1a8c8858e7b0cb23eac84b852e86bf11a4216426b8a1a087a0fdc26b1d1e07ec2bb87b317620d7c87241fb8d1e07ec135445384924394944876d0c4a114c743426b84d61f242e692f1262e15dc2ac88130c261a6410186ab0fee232c325864d057a30d462b84fd0a56312a465d24100d235c227ec469262e4bc4621867109fa33aa3fbcac9269e2c5a34cc6e70e2207fc66486ab04822d122e6d31725e215dc4098687259a452c162882b12a6038c8a78bd7250e17340b387f70d32118a45dc8bb01ae08f415e8ac291772b2c9a78b20908f332411e824116820f9c5a147c984d61f2442382030d56249c06b806905a21c8c3c887150b46161445d806d11063464544891d00de08ec26748bb8fe2232c58b484784d61f2438886ab168a2ccc99d86730ff601b45d047fb8b0e465410e87fb0f161ca43cb86b905da2be42628b8e8f931f2473d9055028e01b4347885919de080c35587f10e561ef434888471176220c8c88ea30f163f045fd9081204e2f7a441cc051b5635c2423cdd11d462f923f8cab91d462c623e4ce7b0d1e)) (q (ReplayFast.packedGroup 6 0x1324093813d13750166734867b00da1a1c0ed804b94ba201c197404580960ddc1c28045240e14d448140458c0e16dc02c8207009615dc35385390c66116414d863507f6246430385dd017e1f5c19783110a722a340228873069d02fe4d590e4808b2a341eb86070b6e175c1cf8e33008a331a025c04b07f10166852918f00973ac430c404588022a34733804b1cca005c01486070b6e175c73785770d4e189c29c820b008a18cc22c829b0c6a38cc73583d707f6390c72582850812246402c80bf1b52382c54cc0c31d192a362eb913c94fb1a349a44a679d562d640fe8ada94bb08c468e4199808200ec8d5401b8aa644d400d933709120662529c4c9000d26764bb820c88a74b442294257801e095a382cd67043a2ffa0a7ca530c3a26742a78903133a1c1452985ff03ce053c01e803917b6094c8b190c2933b294c382820d0d8626743534a53801e456a524c205057a16240a391bf251e402c3994a3f92be09044cd463d8c7a0a0a4ffca5920c121162ee8006898748bc826422b93fe28fc11588450986376a51fce250986376251ec1b50e9504ae7e48a3d025604e46eb4a3d9d2a36e24ffc9ff0986377a513c24b0501289631b9084943b1a8450dd0951d0525264a48938942f39b46e2812f1bc52856009906a9427177419a4a09813a3daa322c645096d27fe4228fbe92030dfc1e848f3a2a2459c350485f9e9e148c42f868b07a2404242fcf4f0a46074c7cf900914fa2a3475b840e90030b2483943718d0e14242bb40f986e203e2293d29b12bd0ca631f89008147149c051832911e5028e2ee80a30a4e200418f885e92a3113c1e99167227d21a64a889c487bf119c1ef4327864e21a24f5cd872109211e42383649203240480d49cd8c1e164c10385b69393197c3f48644935b1a2c40d40ff904e03fa4d5cc7319c126862a6818c81131a1c33485ab0111267e33392ce8a57156c2954327864e423a4cec0b7108126464c8895e8daf33fc6aa8d3f0dae348a4c8c9c502124a640468eb91299209e1908fb68a4f149c413497f80723e3a4a8c31f16fd24ee242893a928f19c43378d4a927719ac80090be9263163c23545278a4e24c2080ca5d020124de2d581009263028c2ee9074923b380c1168e04920308b47274837844648bc78e453187460eac5364089875a12941d280888933079424c40a3814614c441b88f390d60c7c40448eba4562e7246dc241084633220bfd06f02fd232e54c80fb1a8122ee69f80fb152d222658180fb1415211e8798362906f028c413c527235120160de8efa89ef2dc418f89ba81ff2e9418f89ee8147167c07f92d1014600842ed82230ae608c2222c445063e0c644d2444596aa0c944b743a18d5e2d6a07fc82709ee182c29380ff106e149c18186810bb613dc41386971092182c07f88050b0e22ec27883a1064a2ce45a788470dce22242228b3c908f0c9473c8ef5108e11ec92d8b549113199c7ef924316aa3ddc50743a18a4e13dc41388490c160e8407fc3030d02176c34b84f1063e0c644ce89a113560e542d287930eee128407f888924b62692463cf71110920de41b8b4c91772d44192896a900b20141928974904f199c2cf8303000e412c05a88490bb622ec41388c7064a232c40248c79092167c00389750de6418c4b448bb8606176c825859f000e199c18f83191175220e03f80ce904f25b41928b52900b26ac18f8b5a8ed7080c0ff8aa889ef201444986810cce167c181820d10921a5c27885db118e147c44186af104e2ec493d8e75016613dc18f8b5116b60e548a492510f26119c3bb8b4f09423f1407f80f508ee2d5442391ef057e01f493986351b4113de4b289a109ee0e543c98e7d0eee28fc07f89a5239240b415f83e50ed626b2463c3030bb621242cf820d0cce412c003900d118e0c9418c896d12ea0f1471248c78b3e001c463831f16a62d6c465c6f320c62d3a463c59f000e22ee4d189ab0de6418c4cf4883910622961928319129d220e77c8a9e90f3145428389a090932124192831912e121265ab831f134d211e4238325063224da423c93b063e283a41bc32512cd209e5a6831f13392016449859f1d561abc95641318262380a17cc6810cce28f417c42659b323c641328f28846308c4402413182623762402d3431c3108c6118822d1c5d1fde0ff8203129d0dfe345837e8f93009416388a48f0705345ce41239ce64194091402f858a00bc415477d8d1614b23aec7b30ae215da2dec2050b791d363c691488e77143c47546f387262d7429443b3a2360ecc25b46cd89ea486235fc76d04fd1ace2cc89c88c3745bc1fa45a3858a3c92298c3291f52149e18180b489ef25448ca89aa899b083414e42e984820ba49474329865244ca24ccd8722ea1902144c3e9051112061ca839318ed118618882a99a0e1a3c16582a888bb1d3405486a50e761a8a154c06905521554347859f041a0ccc230869d12fe364a22dc45b08ba1a9a230c6090551114e5c483838052286a154c68f0b3e0b2c0d1c20d012501a66838069062104662cf883881e337ac71c406980d2014c0d1406980d203c41c1811905521aac5f4842905763d8a154cea3055104661c180f100d24adc339842903f246443c887c302321a42214cf4508a63a3a1c1c069070610a47b382bb0d56490457d4429855210a423042a98b12) (ReplayFast.packedGroup 6 0x8743ca8703046918e60518d0712f113164b286af12e10fae2ee87ee86bf176c245867f1e1a24aa1a7c6af05a9084e01080610022018c10986050bf50c368d2834e85ab03f45c141ffa402398a07ec0fd07d634d207ec20306be028c0ff866701fa2bec16a8c890bb634dc2628d3901ae4644364864d0f1630f48408dff105615dc0a38537061913161af80fd15f6168c3648c3c85ab080c1af80a301fa2bec0ff802f187a0af406b8d390c0a176c0ff835f01fa2bec19582b105aa09f48bb8a5c86bf2fa45c1830705760d7c69b83eb11ae34d21f5c5dd03fd0d7e2ed81fe867323cc98942d585aa07fc195836285ab34dc5f4839f0cee3f844e583131c622e0c15d823705aa1bf482387291e0a38f20ffcd3b03fe03f457d82cb062107fe0ff8d9a861b467c69741ff83fe30f4162914b01fa2bec98b868719ce45dc1af840883ff03f457d833903eb0ac430587b30aee1a1c5d892f121ca06d40fa86be81fb03f473d92f10c3a30f45f481ff0bae177469b8d3b0cde0c545c181fd07d6426a0ffc1ff191203f49788be904ba34d41548d3b0bb634dc5c187eb1ff503f669c830d1a762e0c0fe832101fa0af406b8d350bae34dc337858b21363fb430983eb82a61d2207ec30d1a72097461e8c6d20aa01b469b858b01fa2fa42bb868712a6038c204856502cd03f669d81ff191201b469b866f17060c840fe82db23e63f843fc80fd10b21c8c693879d098a1702186cd3903fe322412e867b170607f42ee8d351d462fa41958eff11b630f20ffc3591b360a8c31c8be9061a09742ee85db1a6a34dc7f081ff07d63fea31cc63925e234e231cc3591b3618e42ee85db1a6a4cbc69b46398bc209746368a69139606fc1ac81d3170604240798db88307153c0c1460392b607f44b943b78c1240bc2aa91df20fa0eda300cba5060e301a22fc45f016513762ef863f09b9171e2d58ad28b4f18fc52e41a58a4a154c0d240e18212041407084b289bb16d452e44d389ba134c2e344f588e20d52250c68720861d2a18bc0a305520c5a224c2bd040a112406b83bd853e4ad21dbcee70d46241439f418382be3caa0bfc333108d03c627a887a81bf11ec85d40759972037c03a82ca81bf037c07880531a4503c65d68075181a03c454b8b231ae601bc4fc80f3061207040bf40df975a34fc0788a97164601d460682bb01be355468183b681bf03c445d8d3f01be060c6bd8d73164601d4606892f199e33fc5b585070c26216418391f318c21c941de845483072c8c07888bb1a7e2a5c6b98d2300de33fc23385070722225425040df830635dc33480f111762a5c59186010b1e169c691935700de366499680df01c236b22d3c92f0b4d060e07888bb00ea303415d892f11ba060c16b8d230e461e448c88d7b0b4f333c30e8b6a8307100469f88bb03060b5c73e87250b4e127e3bb849e876f07f418740f181e218e46bb40f180ea30340788d3f16460edc6bd8bad0576180c0c192910dc118e60788d3f076e35ec6b986031a4619a4303886d1ace47fc67f43b781e22c8c5d6860300ea30348f987250eee43ac36b40f18cd6154c21d86031a462eb42a98d7b001e318403a8c0d1ae60aec123892f12060edc27e8d7702a616240788d550c72359a301c7130aaa180c83e8e688e2715545918d7b001e318412082e31aee237489486511d3e099e1068d9081e32c8c1208bad057612142c488dd20161ccc3d180f11e0501d65d68d7301461d6c03a8c6121961c943bb82671a7e27e4408882f0e26359a133c267125e204c574c247076e13f23add2911a7e1d6c5748267048e0edc3ae4ae984ce03bc9488d3f0aa624bc24184b91026236493f84fc8eb711a40779291140e34fa389c4691aa9099e5d68a971ae633fc03a8c61210e27e20ecc0c303b107d63ad8bb103e61ecc2bb8cc11d3e0c040dd81e721ca1db474741b7801e43940c28dfe80eb1a1c8a5823b25e20b1441580a308122eb403a81b721ca0d9c591829f2056099c0fa871320e21c845748d3e960b03cc91682d8836f0b148a5917710561a340718301036e42340c28b0188d2059a03ac1f903fa080c5918d7721ca3a3c47680c300e92ba694882d895cf1394273848f0df529462db912d0b2202aa0e3ca511422071c5b14a5198ca294407989b095c30e540034acb946603ec5f7422b84562352562c321165d2b0e1838315172914ae23f852a84cb099478b46ed802a1bb21edce0f1c260f6c70a48e191c238f2557c5251aba3cda444c88915612a9e67481cd01652a96552927704062ac2552d277163d2a86126800e953b19a45e649998aa62aba3fcc2bb043a3e348f947d7843a0c1618291f305464a2a22cd0990ee2116230cc32b0169172e07981c123e10e161c28cdf0bba36bc671445985a619347eb445584821fe48654409858a453c3bf43858b3e001a1bbce2b1c520f6c712434f92c2076e1868964827b028c19b8872817f0824103802a817b028c8d24059945e01bc55c4045808a103402c85b51cd219ec88584570d0e197405e8de7017e0cbc50487c11cf643948b040bf9bce39a433d8687221643ac05f83630fad02fe8c385710b9614743a48e60817b09b48b1910f029e02f41a44059808a163c734867b081a01b4343910b08ae43ac22a80630c0e16dc08788150ad6016432789990c7e1f5c19780c90a46))) (q (q (ReplayFast.packedGroup 6 0x11f45cb42918b0e22143c5879f25e2204c37386130bce08ec8a5804f03ea0904555428581460aa45f54175840a162415e8241219220f419887230e3a00d438a87a50e5e133c7fc85e70bd6447405c8175080e0a4422381a7217106b6051842308a906960ce8344833f06940e940f1a19e432204ac1fd219e43e2039d209246d013e5a28005800a028c1838bb2800b025462c80731e0e30ac2c68c550cde1a443dd877b0f861d5438087bd0ee20c5416a889b113a001462192d3078a03c482e819f07160e5c06981ad046e0f8411c8285043211048554005812a163462a8005012a31640398f07062a0b5444f8b45043e28ec93d8e75176202cc0278ba71325013e027860700e60b54615889f07120e4461a84711fe10c560fc8315009e0b8c08785dd18b10c5651d86fd00e60b54783821f168901ce027809518b22d1403981f903fa043c6348ac880e72d1404a8c5900e60c54051858d18aa19bc34887bd2132013c16c899301e6442451d458d8bae013a18ac09518b201cc0278bb30ce60c5434887bd21321c7c62a858d0e7e07e478a8b448e3f0254002c005168901ce03986fd98b202562ee804e80e730ac28c8992809f264c0278c5925aa013c62c8c2b0a32314c3f58b4500e607d4564407381461cac3de93170d2219bc62a404f812a01cc02746bd85aa0e5439d4073968a314c3ad80a30bb6080c4c98c550d7a1e343958db70b4a2b2407b838900e60b5235ecc530eb6176c62a8993168a080c84984f10656028c37186bd06a228ec07982d9028a1c8c0de87911062465456446bd98a61d6c4c98b450406028c62b91910f2a1c9c16c80f3248628ea027c5db1856314c5a280950eb6028c60c8c550b0e080c4c983531592267c51d91e301e64b7c1ca8db705aa1b8c2a8804f028a140c621407381de03cc039903114750d4e10182a30e563eea04ac09518b230ac6298c3507262d1444f83530d7a186460c80a3040616a43ca87030e4e0b644c980f704720b5415185530f411af66158c53186a1af45a243539856314c61a8b4506a61af65d985d18726080c2e885cc86a728ec6158c53186a0e4c5a280a3040616a43ca872705b203cc4c9409598a61fac05186ad0dfa3062002c7e118b22ecc10e8673060e249c44d889d06b20aa4629800517560bb40d582cb159247cc39187010f3a3d0c15282a106a61cf43fb809518ae185494e40058d7a1c7c3e381f90d220014278920f1e0d1fde5d9821d17660c1c6f28e31065e316433982cb159247cc39387c70d2213c430e8e6921d61b0c32d874924fa01123f5c2a925a91d6e5a2846118b2176c3ad8c548fc330643568c588f434b1c564475b9766249c18388d68e9b080c3a64325a34a0c941898b26814302843ae80088e871a1c20481f48bc3162c295c9c50bc2279c301847f0a564084309878124a6204c4c542d785b20b5c05182bb13151cfe488810e8d7f01843d044c59fc64052070d10901c1006e007801a81c319ac45084f1097612cc070865f0c0e202a250d20f0c1a0b8c1d385ad0976202c07040df8942037c4b944a192e217743a14235865a4c0411a40e79fee0b14874803301ce1282208c9130a51100648081d30c2e1a547ce40df81be13121b8c3710f92361a06fc59f01be25a44b9840108221afc4bc83ef0552024c8a5881325e207e411d861319921b9a35fc41112e600bc35f8960882325cc39f875b03f202a44b383931d1e176c4b8806512ea0cfe2338411067e14a22f4c5e90dcd1d6e4b98967072616a43c587970e7e1d6c4b087e110c22be44b647e18bb625d23adc7e10c311cfe4b9840112f20fbc15486fd812607d410646bf8d7e0e4c4b346bfa10a184c35f862312e91afe987914511091a2666283668caf18cc77445418146150437346558bae440c76d8d868c0741e44fd4579927a26c410f8966870f16d41c380be885b0b1421645458146341a2a0c307181d14fe5658b3a89eb30cc6808aed16e210d62c58fec885f16442db43ef8dfa1afa1c7c9c524da253217dc6690d1101862a6890300c102a63fb860280c318240308dfa80f30cdc17d406180c20fbc03c838f20a901e629f853880c318242a6869d00c218242a686550cae1944771807901520d5203cc6550a9a3b8c328865700c201e4054c0a908e101e632a88ef071e15343338609086a10bc04e8079118219ac9538254871f18242a6838f0a821514481869d1ef6360427a828304fa01fc124857908e2190227ac5410c12153434e89031ef615146d8824904e613d22a0c38f0c12153429f8870871f0e3c2a686090ffe15021c7c38f0a710d369aa834c82ab49949058154808f19a40238ebc8e5b0c4c4b84713a53230a237ec0a31a0e453236bc0a3063e2a6a07ac0f501e62cb2364c0a315690c36051830c8d7f028c6838979060e262a096c12d1b9116fe171810e83b709241a54187806e03740c3810481bf076c3438e690dce16fc4b385dd12e624a42a8854d12d625bc06f89708c7318cc40945bfa57225e20edc1db0b7e201c2df831112f116fe4b086090bb625d433b89670bba25cc10e8587210a184c319861d0b7e1b9c3cc878d0e5a1cdc2a8896a83b718d4842857312c2076c4bc846112e6175c20e833312ea08d610e8e3083b7028c4b081db0146258431c85db0bba25d44b992b5053e0ac44a787f7232a) (ReplayFast.packedGroup 6 0x2ac13b8e8680a319fc2ee90930cce008c01380171d960f2c1c1838112c64b24262869b00a2003c15890491d1d014689e8cfd0bea094431a8367220e072c02844c58cce10ec963800e803716e4344801b0d12005c84985b900520894011838524860f4c8b388b7089e027c19d8e871c76275c045821d20722f7200dd03b2126490c1c286670fc210ec48192c70f620ebc00d8693001e13123f0d093005208942a989d7261a1f1e26a85dd0c7e0e0c46a46898b72490c1c283d10f8e153c2ee903b0b72490c1c283d10f8e154c4eb90930cce415c26a86930c7e282434488370eb6087473b8ded13722fd23e3c6670876240c96387b1075e405400d47b1a23213523d0d09326011dee2278e3a8ecb08741838e308eb738d471e475987a20f4c0148d208eab07f458e4743883a0d8a263c4bd07a237b474884c71d011cf63c885a486ff0dfc1e64731938a2dfc68a8ee1186d1c7e96688908e3723dc38d45e58d0e20ac8a5857703721794351471ba09e001a36cd0cb009d04ee3be813a8d7b20fc72a4697819604aa13cc67d107e04bc13c467da11237022e9cddb045e377a207c313043a0eee34a8e3083430eec4fe40718906036a01ace3d1cee373c6f68db3006a068436c8071043a103a1a8c5d31d490d3654586af14950aae305809d0e960aac31389b480d71c6c1a6917d0d2e2fcc33e8c0300d6335c16a8ff517a10d361a88bdf069a0b541cc85a90f261ddc5e886bd13110d36181834d06a22f7c47d839317a10d4638d866710c6249c0358c030cfa1a5c18180d706a23012035c92700d61c6e5e8871b09e2262438f871b0b3e147c34a899d1c3d1cb6305820c8e3f146c39c82d48e370c7c4c4434d99ae013a0afc15f06991c560518ac517f11bf6010801104151b6e8e983f88d8b39d493d8bb101651b0636086bf13351b06360898d0d5e013a360c6c10bb6265a360c6c1132a1f9c06f820322921e5439385cd0c3225ea360c6bf0bba266a35fc6ab009d1ad62c385cd04063802359c6951f8d188607d849f84060b6496f849f0e49171e00385dd1bd226ea2cac20323f5163628a850f05a9159e01f868b020a171c80a4563a62e1d0a267ce7b001d12fe0fc810e89271afc59444418c0a289a211c5950d6505ae242816a88331d64722441781963a0a200c49326510fce28a8850872f198c874416b804e05aa1c5c5ff0c410bde07d847b23421d92161c6331439076e2b386c50ac6057c0ed86c0854f2b045008aed122a43ec57142918642177427b421b8656412a10cc921180d08562ee82ca81ff09ac16a40d9842e090418d82cb01830c6c12080c1173e0a4416192f100a601843739269172d03062118813042e090418d8ba516d2182c47680c1021e3a3c807842b0a4a2942060c21704820c6c4b88ba5262e2da428c8633174219bc07f86910f861c043de82150ee219a41ac825d10ae216c0fc85b5047208dc10d821907e60b542928e8b225a398473b80c1102e0bdc1cb838b054e37b438d80d90d690fce98b8ba1042e4bb48078b9716ee225c97886e687c312ac1d7431b842e0904305885d0bb62e8430c8b330bba2e7c33d82b11cd21b9c90483f2848335fc11a85db174108d65b48d7f048235fc11a92e306360b541ca8b9708f619ec73486e71d823aea11acd7f0cf639a41f08b331afe212411a43e19afe17743738b771afe2e7c1f082d526c62e5c5b482d5042e182c92d80df1d8239e450c43e19afe028c2dc8b57042e25dc30b8b6903a60f8436e854b090a2e3c3f883c508010f863738b77172e47541f38e10842f053c5d285dd173e0f845d08aab232a1e5438192ad0832085c5ab82a30471085e1f0814f174a177420c8b9f17422aac20b8441053e0f840a78ba50bba08345d08217043a2ccc1958a5c8883053c5d285dd173e0f845d08aab232a1e5438192ad04721066051872d16650f860a785db174909062ee8b9e829f1a3c267814f04822e7c034868708320f842bb89531afe0a4482a80e300c2059a20cc14f04822e7c1a2d2f100d1090612083438c3a39ec3618045062b19a430e840d12061b0c53584191bce458c76a42418d1e35fc22084cf17421b9c2c58669104e053c50c866f0d1e2aac1a18b69062a1a443de87c304821e74288885916663ce45c7434388821b9c413814f1432133c5d0866f0d1e2aac1a182410f7a1a4427891cf23950d0e5b48669029e133c5d0868f0a22014c42c8b33214a0e7c36d8b8f0a3a0f4410e84be84830854398858b0cde013c1a2933b04820d0c3d885eb028e053423b83e50dee2e5a220caab0dce209c0a78a19099e2e843478b77021e3ab40378d7f088213641a2833289b319a42888332888311041b18d971a4a1362220c04f22b630b20a7c4cf17421a3c2c6814f001e35fc1a28440829f10340a785be8b1b1a3c5cf8d7f05524ccc16144cf8d1e175c5cf9317055235fa220caab001e013c2308b9f16661b9c22085d71741110633486730b16181c171910910da2ddc16a8e99172d0f865cf80690d1e0b0c6bf4345809e07d455588130c2619bc05192f10dce09042c585e70f461efc34880df0a322da218ac4f10d1e043c90786da8587013c2cf88130c2607d455592f10dce0904161429196ee2e9442e92f10dce204c98b861317420a441c4839905aa2ba414e81f9199208f411d83e72296)) (q (ReplayFast.packedGroup 6 0x13602680b903b20d9a026c01d0cfe02e43d080ef00e209e44e780df009a1e643a687ef0c1e296447685b706ce10ac5d1404d8cfe03bc03889cf21261e8413c80df130619dc10e83670cfe02e40778071139e030c2ee82e503421fba00ed03b01721e840779093003a23540888935010e09e40264087860602ec0438e06822343c46ce8148810f273c043893481773e3c00986fa810f045c088813901be07f46f98171127219dc3fc401da076019407790930cce0a7c1b080c50336021c00e8d9d139e071c05d812503c2135205dc0ef1b3a24d409589ff015237f43f740b9a07602e484981e281733a3c3d080ef0cfe424c05c807104f224d4026c0df009a1c8c8f989828173424c0908667212619fc3d080b90176045c0728348817703bc05d9105004a009c24780e104a6096449a81c7016223541e7866503be163c1ec87ef0786388a05cc67f212602e408b834b01760484077867f01c2368449a40e1891e009c009813f21e102ee33180e5259202ec47840b981de19fc81d830300e224d448f8261025e037c07086c1068e0ae405c90f881c33b6405cc723009b1e44026407189064cd4878404d939e46541f54019a1264c04028867f0036424c33380e1009a006413b82d300e223c427580e5017101c686a867f0cce198c247848302fa424c8888121212619fc03884e725b221bc2e390e3025509de00c90930cfe01c433e80c50562177431f801d20490066849903b0032078e3f087e68033424c33f80710cce19f400c82e504ee139c272866303c509de33f909300e20d7c13d910f11e2112c0ce827684f719fc2d690931d96199c13d8923017d0d7e872820c85cb19fc849903715cd0b4e2d9872c84ef04ac128c8cf1291078e333867f212602e424781218df60d9a05cc0b911e10066038867d01360064090848f01ca02e688f83e88033026c33e8d9909d6198c245848301d605f400c85c70172252200cc6971b8e37246e780191b9905f62da9126817321bc06588ce809b014433f801b212601343458109079e3e2c24189c2809b014433f80b909c2424c026817d004e09420bed0930df64392026c125022e44f4333804d02421bec05680af079e0e0498483671fd618d48b2404d8cce0094013910f01ca19f433285dd0c7601342fc859c824b004c00b80bb9d9a048205cc0510036236487880e1009240ec181909306b204940958361142e19f435e82871b9e36d417281ab017200e47c78a990ed209744d0895503c616347608bd1179646b45e740b9a27a372c6e38d99017200c420380bb214a09dc2188dcd07ba2f2205dc25d0f7202ec2238dcd0c66374a092c01b11b244f4070903b0606424c06f8949024a0d8433e81f905b21c9437a880502fa051613b85dd0705049681d80df2126006c070894900a2236433f83030cce04941af8023091a0f2c4b184e905720b4c39286f507160194637814506cd0e2e8498949119e06e4674435f8cce424c81d83030cfe23644a48125079e3e2c30f80af09d22b940758348824b44f40928065261209dc0bece9b086226020a2c0c506920d2c30f826f1d09049606f86c121961c9437a93091f162b940be814d13ca08744c340e180a219fc00d909301c236f4038c0710211038607083cf1f1602bc6de8109214e499a070c68b1b790146849838500a204944c2821d2602038445b877a81c3424c092898500a2087498083850eb640ec181812501be006c8498985028a2264391879100a208741c485a513b24c0481d835f1b7a042425880e086bf199c79381090d260e9c2b34145824a006c4a080df01de03ec4e3814507a222dc40d4145803604944a080ef01be03ec4e3913500a2424c4c2821d06be0514820874a86bf424c1c2930111c105161c2894101de037c07d89c72126051446184250eb63afc5048226828b250407780df01f6271c0a2818d83721d2a0a2d13502ce03ac00980270bba0eca09fc8cd0b560eca092c0510036424c0a2818d043a03bc849835f044a089c0128125027d0d7e71e8139025e38146628dda831b2cbc0798a2a828b0e14028801b20760c0c84981450d160f443768225031a08745978a2b17e614540e080f11c2a1b8c1b0909921da23520c6c6ed02120e14333875b1c7a1a4c6f785150ace386406c920f215d05163338dcf0a2a1a4c5f9821d1b7a089c935813fa04604aa078c1c1263501461c280511722424c5fb80f11a15014681d83030036424c5fb838500a2199c2a889010f6215445c88a7913b603cc1818389074e35443e2818d161101465c889db14f20c2439286bb01e60e14695850f028a07046a5401ba126006c2ed805117222fdc9218d0b070a03c62ee85d11aa1014600d903b212617749218999075e131409f8051000e135431f868880a3424c26285dd1332176c028913d04a20f3c7c5838b041a02c404f80af06be095c11380f111aa3b04224858d19e2142c66a40f1a076176c1819093053e0d842dc80f1166e2dec5cd8b470dce3f6c55640f1841a03c43cb82030ea9112636089f113ee11244ae47979c561634003427984f22352394c50f243d0bb615d86770e521e5c7a582ed0b8211dc08892fc8fc3471409f401b8fc2006a3f3c2b5199d1f86849903b098a04fc471868986ce073466740f1815203c436045b9822e429c0908a4f0325131667384ce84a3) (q (ReplayFast.packedGroup 6 0x43c01380a30bae04e429283370991016e05c80bb00a201e4362927b0d0e19a414b80c50b5632442d090c10216016a03cce75205a20547c14051a5e2204c31a80270172011409085770aca204c30980bb1762175c31c85dd016a01e4303927b0cd216b4648805102ce02fc01c803d10663dd489790c1097a028c16d90f103a643841ac81111c9a0f5c445886f050e034c0d5811a822304e41ad83c6816b177405d80271cea2ec431c927b022202ec05a80a310e64da2090c59123750446553833680f32ec42eb810d0c72009c05c86070b6e177408886871daa181c2db86610bba043c5d885d7021a028c4098577060201e430984db03ea135409c41118cc21a1c234830100f21b4c47f842926650436111916d2025021e4198687230a27341048cc1058a15dc4158a9d06024bec297402781761b142eb86071cea1a1c33488d9079e2a3401480170b22258c2db82c50416009c31980870bea07ca013c0bb0bae39d41e78029002e181c46c85910b6e082c47686870cd2258c162927b0faa009c05c8a8d0d8a19046f3829b1ef201ec0b2918b0aae1a941e79153135902e605d86c50bae181c93d8bb11cea11c405c88d9079e44f401480170b2210c42db807f041502e693d80bb0d8a02e40628e7517621db41b38bb1017649ec23880b90cd217743a7813d26d103fe3be83fe81730b8c97880bb176249ec23886071cea049c2ee80bb176249ec23880ff017239d4343866901460e241d583a70b6a16ac2988c910f0a04340b3812f022204843278297119e3942090c6871d3e4a641324111959a282c5588b031c9243ea07fce750d0e19a4162857700c2203c218882b229616ac0d240b98d0e044409280bb176249ec2388e7502420e9c2da9185014603fc74b813f03fa02e209fce1f208e0dda07fc0a301721aac07f41258bba02ec5d8927b08e21b142eb86071cea1a1c33480a3024a032473486410242184c1c483ab074e16d42d58531230a32443c2810d02ce20ac56381390172028c15381c704c904e627a8074824b02ec092412f8faa4612093d2f3086204843ea80b6824b2ec493d84710d8a15cc06741218c0e2ec4343866925e610c440680b7058a045e80c827e822318d435140bb8222025c08b88130aee0b8c31a80ba822f04448c692cd0d0e028c45885dd1d6621ac48b88a711fa0bdc17188248223463404b8e7508ea177487b8bb10042175c11185dd2586018c4098df50c6a1bf40878925122e24cc47388d307ce119c7ea40c380c601742028873117102e635580c0810f18fc61c40518cd232443438a6d005619940f284de806b063c1b4401d836a117a00cc5db0bba015402883af00aa014400c84bd2126021c05c8a09230e113c113801d01860fa410692d122ae4b1c01a812b1846421201ac20d04ba01541f49157212601445048227003212f48c389d7098e105c228857125b238542a780348187424c00c84bd00a2021c05c844f1412089c31f822a803b006425e903b00aa275c6be83830f8e00742e340b9a30e049a043d03b0d26006425e800711e6135202ac019097a021c05c843300aa072c93140558bb6021c2a986670876030c04380b9103e4cdc08187cb0676424c57f882d1542030c04380b9103e4cdc08187cb0676424c57f882d048e121c32d8019097a154c0aa805504e20f5411540b9810e02e42d882468173424c0888051222602e2088c5db0186021c8498019097a154c0aa88b70f9a08aa061c0c3010e03962d982468187267404340a983d2079c1a34099a55a02a40e08098810f021c3a540bba06e0d9a043c087003212f42a59095206e02464718366810f199c2ae8019097a021c2428c27090e424c04884650175024604384870912030c96380908187006425e91212126221c11540bb803212f4849888722424c041154091841a439c2da84ba810f12d425980510cce19ec2b34051803212f481d90930e96221c06180df01ca014409580872222183410693010039021e2aa854d212a40da028c0510aaa154408440518032030c06f80d9097a424c3a580e500a242540439243041a12f444390370221021e17184a10211014602886670122218c043409181ca083400c84bd21261d2c44380c301b2037c34586ed01760442043c0c301b2006425e90930e96221c072820d01be13fc333886d076e12a420d854701222e140438aba822313fc5c28099157607047a940c381ca490c0618053003212f484989d7222a176c0888f23009a273c0e383c5043a3f4c3ac8fb0822307f449a8dce81eb071c6e740e59342490c00c84bd0e96425481b90e481c307b420e827c8187014c92181088177006425e903b21260d8481186df04420f3411540b98bb60892043c1131bd901c65eb908480ab0a4c1b340518c1a4442018c48311e201c427540198bb6006200ec12b06c209e200dc49706b60074028801b038200c2028c0d90406345a018c0551c1a38146f88e131b3e3844018804903ba1b541b6814b0d61007606f82031381006e508820314c1006600d909300a2006407787a1003a021c05c90f1139e071c026821d1c7605143ad40b98b6a0104803820c810f00740778039010e16d41c183c0810f007416987a101de424c87889cf038e013410e8e3b018e3a342139110809b4aec07a8a2901ee283200ec01d05620132038c0e501c1) (ReplayFast.packedGroup 6 0x1a7400d80550d0a00340ac401b8022006a061c56104f9015628d903b00aa0034196405d801a010c28d80552161010e00684830d0a01741888c6912ee19ac199804280bb25dc006833300b902fe4de83230695017602e8c690d0a120c33580439b2e24fc3058042814b182c73a87d5050501de3c18b4a80bb003405d81d3066a46a47044043856226ac418403f8ea20a0a01dc26d12fa096a016c88f0eca21aa00ed1a9065e01d42028b7f0eca2f8a00dc021258600b2006c01b001a120c33585c50d1a1a8a00dc01b003a177a01bc68d0cd64404363401b801a006c346866b0c1e1b1c2c98591007600fc7c38043023a0bcc446810100ba00dc8d588f90859017600686c7007e183c7c38043023a16842c8888d020200ec179811f0b26007400d868d226210b48d5807703a20172021c00d09060bec363803f0c1e164c3468295060100fe00690d6807700343638591003a1a3405182fd023a23b42a88553007602fc43f813c8077183c0088097014a3e1c40c84750b5e030a00ec03b0c1e007428d800d09061b1c17d85af1f0e170a01dd2c7003a146c006801b0d1a120c335869b0aa2154c2a584b10d8e0de401f8597007606641d9403f8b3a1b4400a861a80771a3401d401d8a36003400d868d090643bc9268ea721e210cc34d86c70dda07ac2a1801d25ee00ee2e4842c803b1a3417d829508590036013801d001a00ec16482c7058a006c241851b00862084878401d801a25dc00e400d80760b2416382c5003600fc006401d858e006c241801d04224b447ff869b01a30b1c162868d0d8a3304159813280bb439419b401d858a006c01d82c70906007425c860b0a85007605182c500360a7400e82c70d3646ac02e826f018a034421e833681a3382441880ba80bb1a6c16382c500361a34241866b02663aa414d90c2807f154430891df01a20f24015810506fa24b2006c03b003a0b2416382c50cc2006c24185510c22477c06883c9005604148dd800d07da042a01dc66b0c161c2430582ff00760b1c164803f00ba00ac1ba801d0906042c08185530329040e305803b058e0b2401f805d00560dd42d084830cd610943f1868d014613ac1788a52807f006c16282c71bba16d4163801b058a3774108803b858e0b1400d80410076377200ec01b058a0b1c00e80d10086146c33087e90c1606640818ddd007a067c158803e820700dc03b8081033e408c80c843c81a3120c3088083075200f48d5404389061f9434d8553033243c43838542803b182c00e824703a5007663482c7058a006c00e860b048e408c80c821107e900fe16382c500361a34241866b048e04cc8118ea8803b007463482c9058a198400d860f268e16842db8a9910fe0d848118116803b37d400e402d8d3608447c3401d83ae075200dc02d00360b24302801d048e0412016c01d0c0a19ac01f803d006e00b42a8863d087100b600e801b007a1814330803702360a0c016851b20960bc41778a7d09da18d42fa402d803a00f4081829d014600dc7478126803b181417f801d0c0a006c330848301a20ea427685f5002e02aa00ec01b01a219843f484830752005c302813f0236010c00e826d1182090c1fb401d8c0a006c33080d1002e120c1d4811b0086092c09f82c502220044051829d005a01dc01d812104de05142fa8eaf0d1a028c43982f109de007446f8367017505160518841089a13041788872808717dc91985fa805b120c06883a90036044414e811b027e18142208283005a010c00882c50d1a028c24184ab02420cf4275811f05e21bc4264411b8c0a0bfa088c605048d0346302824701a1042e16482c51bc22b7c0b640d180360b1c164860501a23e1c015810b06ea04fc3308b930bea14b416280a3053a05ac08d81d3024202ec088413f8d1a120c28d91e72095046e00d82c7059203440858b930c56086c46041118c0a044431b8cda822319ac83484ab07b5042e00d82c70c0a03447c3862b0c8a146c9b640dd8e62298a068c01b0cc20344961821281a3006c0688051058e0842068c01b058e0b242d08210805b19ac1dc401b8036146c016401b80361b1c2cc858f0b36181487880d1023a047c9598f87005600ec14187870fa9034621186c6805b3f3c90986c680371b1c7e7801b0a36484a00dc11b0d1a1b1c2cd85990222042c06e80ef0b1e16147e786050146120c12e866b08a60a547c386eb005a00fc01b81030502074c16e85ef0be618fc00d87b7200a012606080df0c2e0704507401b9c06384c2418ea7009238ec00d40498092367c70b8df106b6382c14781a701a104f614e812783a60cdc092c0bb1c11042e241866b24621bac081810a8237044434686c70b1e046a090cced0b8e2dc46198cf50b96297a08dc605090619ac2298f870dd600dc74741118d8e163c2cd8fcf0c0a1a3408e830120a60a5206ec605090619ac8ce90c5049e03740c38b890501042e30292310d162e2443b810481a74a6478540bba18e2a3a05ac2410113432402740798aca26dc90a402788d21a1c013805b8c661a8a013c051017202ec2eb927b176239d42da802711da2bf42ab80890b85009e05c80bb00a216d408786c50c0e19a402d86410bba16ac64885a10caa009c883810b253219f2013c66900a2016c2d58c91017201e45d880bb0b6a168476d82552296181c32086130bba))))) (q (q (q (ReplayFast.packedGroup 6 0x19e400b80ab0b8e07f480d40b78c0e20cc156897c811727bc4a68085071e037c4af89c5006a0e241d283ad0b8e119c6d287670e2e44ec09889fb101208ec6408a3e810b014c01ac0df010a4a6405b895f006a1de439381fd05ad00d64f7808b010a042494c803507ca274c404914713be333c2398f7d13ce3d1c84583890b0215f484e8f10816f27bc042929913a6037c05b81f905ae1c943bb914713be022c308803507ca2024667807f08e60d5421889e707123d1a05bc08b010a4a644e989ef01a626bc06f88091d1e21fc214807f06061b04667923b13bd022e05b80d3135e022c4af842910fe07d419940b7826200d430180df010a4a644e989ef03f20b5c3928777228e157c4ef408b938a02140849299129a00d4098825d00de2644389809d018a05241b78ead011e005412a8a0308063c84799825f1e59021601a89d3026227ec06f808512be003c36082bd01162714301854f120627d4293839905d204b437081471045022e042813113f6003c51f85550c1241f474f91291206149c1334085806a04c404282e31232180a042c9f501a626bc01a83e50262037c30582b101161e543938085047606a435b860303f221b40af86c1255e4322042c9f501161e4c3bb878b0e5e034c4d7803507ca274c4f7813101be202404289c50c06448c2a789df03b6460472386c0810b0ac43058555010a4d140e7803f2565022e06989af056200d41f289d3026227ec7b789c50aaa02149a28f3d039d00d64e9813113f6034c4d7808b006a08ec06b80b719ce27d467b8e39138a1e8c3af8f6e81af00d411d808b13a604c44fd80d3135e037c404894d2532035c4fa85d707de01d42c585eb0f461c8492f8101010e262a06bc9ef006a08ec04589d3026227ec06989af01be202471c87a30e421d7c3b982d71ede451c0fc89c513be3a3c03f8cce816f27bc09889fb12320b8c4f389c523fe26ea01ac0d3135e022c01a81f91e8900d604589d313de037c05b803525320b5c3928777228e277c06989af0c1e20241588027199e09fc199835c806b034c4d7860f0562240c50f81f504fe0ccc01a40b7811627d406989af026227ec06f860b1e8a0ac41f7813301ae07a415e83470d81022e4e989ef026227ec06989af01be257c04580b7047628fc131914b001e4a6416b87250eee451c42c89de816f257c06f81fd01be257c09889fb01a626bc05b86c1057a05944fa81591c7105960b280b782d604c44fd80df001e4a640848f1f05ae1c8c3d28e39016e27d20b5c13113f6037c4e981f902d6003c94c82d70e461c943d287770bd619246ae849c82d707e4106816581be1b0415e813113f6257c06989af0bae01d42c585eb02b31e8c3d387210e2e0b441de8ff88117257c09889fb01be022c0fc8159147e22fc09f89f482b304c406989af001e1c4c4bf90d506cd04fe09889fb04d21c3c3cf85eb0b160512045c1590116037c09889fb12be003c51f88bf05c627d2045c13113f605644e989c502ca05ac04583fd0a9e240c4fa85271cb1022e09889fb001e2714360895f01be005c6be808b013e0fec2a791f5028e0ba409f416b826205ac4fd800f147e257c06f81fd1d8905ae007825704b202c42c14165826227ec0ac800f147e05947648ed7226e149a0b2c13113f605640078a3f02d605947dc416b801e095c12c809d233505664af813125320424389816b02b22644047819b013e005c1fc8f1f04be3cc20acc10925320564210841f1b1a1be4293416ba532257c06f81651f2e0b5a0b2c95f03fa037a0acc1092532257c06f81fd1e3d052e7638393137505162eb8074827f240c4fa413181be4bc403681f113160ccc3b2807481a71abc4f740bb8212074c05d80d2825b257c51f92470391049e29a8538816f02dc24940878cd220ac97881b70c0e452c158824921ca06c436f90510eda190474785d7220616d4043856282431abc06c411f8ab6408423f8675078a13ec265411d905614dc2bb411b997a0e3208cc6810811045e3578d1882231aac034c1110552167c034868f050a0364102872b0f7a042c4d9927b1026045c28c8006822f25143fe84fc82231184347828500d21a1c3568a451cd222b445780d904ba003c656804f0b1205d40d6406982de01a498b81188217028c3488f1b0c863802081c4f10a023d3a06ec29d01b90136364831f009a03641f78303207613c418980a30216147c2a9810302222cac2ee8b35217a0e4c2c492510dce4bbc36b4111809a490c1f7410b863e013406c83ef060640ec27883130146146c596810b16560b8c59a81032249042e1f987531f66177459a410388ce490c595404d860604441b286c901460c4c1f78303022240ec08186df0216146c02690230bb6089c08b8dbd056208bc6e0410b86260c7c1f781110606028c6628b2f0216176c1588743166e0f4c2e983c50259045e08180a306260fbc181903b0dbe042c28d804d1b7a08b488a8dba82170c4c18f83ef01462cbc2ed85dd166e2aec10683c507a63892081c3ef060640ec05186ed021212bc25681032096042c81186df0d921e6c110837f065208c2088c0a30649042e084810b07dd040e081810b895a4b1a081c51b01464994376879b0262028c18f8313042e283455d81c10bb2089448e410181be432c360405d8db2036202ad0eb00b9006e02e866b0c0a) (ReplayFast.packedGroup 6 0x1c48a487950e4e0b4415c808f05b2432434a8fc7078a0292055c2a319250296004803b014a146c0ad81fb25e2003c09140a581563102048c0910d2a00ec0048ad7114a1dac2cf8097841a387a048c03b01221dac2cf820d1c5502460bd89570a2a2c32047c67b0cce0d4480640718bb62e6c004803b19462c4418c8352807f19d42de4009801228f40484009807e01c400c86950012027c04b82e680e3386c03840098cf600ec2cf820d007e4c040cd8d9700120a5c52e403f96921d7201dc67b0c1602944cf808f00320ac46fa8415210a189431380af01961b3c3b6869522aa3a3c01f8d97007502be51e90e4811f19ec73480a5133e048c05280af133e063c0738a3d0bb605ec04788d9084a02fc07f81719c121a541ed40ff81fe07040df8c9e81ff26940e189e0811f0294971818f01ce28f40bd80bf011e0e5407f862101b103fe0bd83950a0e03fc0e1862116a903fe7cd86951f4502be052899f031e039c0c68a3d015e182c0bd859f02e203fc091819502e60e5404741958c16267c07f8df925e62894144828281ff03fc21b4171814a267c0c780e7031a28f42cf8053142a4b6c467812394fe1abc52140e7814a167c7b080c6819b1a5443940c7933e19ec06380cb0cf6027456740cb8faa11c444180b2818f1f543058b870eda11c4734805305060e0c7da92f2814b029493180a502f619ec51e806d0196048c222832d1cd2031c0558203032e1e5439390c9182e1abc00240cb833620c2063cb8d04822e6c3798b74814b029402a92c70556155c2cf8f7b00aa39d4063809b199d031e305859f1ef6176c33d8acf0faa2bf403d8de709320e0c067803f04fe42b42ce81cd01ce0652052c60b02f619ec2cf81ab075e461c50481a9012e033406385db02e2029413f80cb1cd242b2065c1ab02f6167c1d791870352182c04b85db02e2031c05280cb019a282433d866706ce4cac0ca916d01a20e0c1cb86d082e3113c0b841ad9d5248bc12d41ab80aa286c32b41a988ea3a0c4624171813e15c428f912d1dd1048e09186332109048e0bd85db0cf6048c05f81a9260238c451e809b2076199c3a5908524f6454c0dc81bb0c6a05c44bb82e10ace1eb409b82508353176c93d81648247048c4718de6824705ec2cf80bf02460ebc0b88e75035206520b8c17b0b3e0ebc2ed900d10e5048e0bd85db0cf602fc81d86670a3625dc091900d03a621cc7f4856702ce370c09b8e091bee05c44a141a9a076182c3338f7b10e603442694197a292065c1c98d12832f457c8a48d64832b023c0ca85db1ab61abc6514195832a065c11a419582f606541ca867b034e13c446341a7803245720d2c50f243506860268738817b269405e8f8083371a5400c419987c616543a9417b873605ec00341978d5e2d520cad3191349063e45586af1219061e5ce8075065e1d945ff417d90aa00d20bdc5dd19d9021e04381f482eb35640348b0c82df1ab4650416d87d2059a0b5c687058a11720b4d3330a21059633d86a50f9227ac284415f90260cac1b840f781ee11620acc5f10861053634280c8829703ec91d9147176a1fb43bc40c98d0e19ec1998084812715a42b5864e810b1a1c70d86510cb60d941b180c9008e0214156814d0a9a01140a586a70a9218943ec4085808e034c34186870e8638c433d8651010a056434e854d10fe0834049821d00e9056631d8362829b0ab427186a7029715a4464413380ea302c59d8bb50263080c9a74085808e034c34186870e8638c41b1867b026208646058b3b17f2080c7e6808482631a1c34182a90d5601666b5821d1801011e02383630ab238da023c6830d0e19ec06987431c62011c10c836510fe04c4099821d16762af40fe808500b208347e5903f0d3e116c2dd408596762fbc042808d8fbe0b6202cc67b008e1a1c1b283630d061d0c43f8abd01a606f40988e310e0a11fc064900f17c64424519808d00de3b940bd903f0d3e115c0a3814d0d8641545da40478d56034c1b186830d0e1d0c43f86590cf604c40998e31043a0aa406c8ab9180207f4023900f0e7e2f7c13a910900b2369a023c6870552300406c86830cda0b545f2821f21360a64023804e826719ec343868300ea330c099813f8d56085a099c6830cf601d415d86ab162e3d0467841318e8604c4080c10100e904c6718812d043a1aac5f9412d97f21d945ca41018d56352a069c0d307dd035e0518bff060e2e72069c0a3060642142e785dd0c6a02fc43f80c5841a297205fc04d061902de5618714815715dc4a99262811f0d3c643408b8d4a49e4474408581ee00d2032c16902ce004c05f4035811627d401a813113f6037c0478527010a01942919135086603bc1c48d0f05ad019601a80850a96118c1f28064810b04c44fd808b13ea16244f7808501be180c295806513bd023e09889fb011627d42c489ef010a00d406f92ed008614ac4ef4065826227ec04589f50b1202144e280351012010c66785270296026c4af808b13ea04c44fd8085006a034c4d780df00ca0e3c66b8553039a1b045248196811727bc042813113f600d406f910901164bb42eb804300ea17844ef408b81a626bc09889fb011602dc0478a3f20aa13646ea81b9108d023e06f80d3135e00d4042895f0116023c09880b7071e0fbc0fe8ed3027e136423e8602811f181c1b78ead011e)) (q (ReplayFast.packedGroup 6 0x18d4319856b036a06e40dd8837006623542da90bf007a135406e80390256064c2bc4103816219a4007851081ff1aac05a40ef8062009c29040dd8c2644b409c40dba3520cdc05d40b7806217743a491a90cd20c4403487bd213202dc07782c50aee199429e912e816f191c1688c24813b027401885dd0bae3b6c11187490a3a46a446a8e610c6a204c19740318096037401383110bba45fc30380ff00620e942174031817a037424180270bae03fc2ee80531cea012c1e7803101b617748d48607095e16dc49b813c8063037473a85d7079e009c05e803101ba009c025832f062202f424186690bae495407f8103016e06bc83f8a5c82074be435240ff809603740138311090602f4334904d221e00f465f90f11e1e146c0cf91a9066a049206ec0ff0bba014c05e804b0c0e175c4a880dd020624ec1618641020a4da2088c3110039040e30385d70096014c06e85dd021e16dc291865f1e7e46a425b833710bd0376058804b00a63a4c2ee80ff017a0374081814922e635bc84a86a48207175c303895120da043c03a810322ee36844324103821e4da40818b95161632740fe82a31c39040e1e281de81ff02f402586070c6a3e6485486a105fe15c205ec0530c0e1a0c025868512a202c434383110cf6196c74980bd0a96151c094894b065e46a403a812d1c62086407f83c5043a2f6207fcf6905be4a5205ec0b100963a4c34186850d0e19ec3038951065e46a4188808b9cba01d44408ccb078a396a025c04b074e0eb43038247016219a42eb85dd0b5641b439f80ff0206196c3318483090a129404580ad063a210c0fb82270aee1ecc3ae903f037602f2085c10b0d45040e07f85dd0bae181c12380b102061b7450341038bba012c2d585d720da1cfc01a80ff11b20e941d68607048e19a448184ab02061a1c01385110cca02845364103866604d40d98685006103fe822804b8c0e091c05885d700961b7421980dd8bba148a025c607016202b4419804b0c4a040c07f91930222009c0018ccf0136048c06e8483004e02c431286130bae181c33485dd0c6600f42db810f0b22034c09c83cf066621ca01ec03d217d037605680b1009618948c986071066040c08880270006333c04d8123090603fc123866921e2146c09f81bd25ea1f041f78333080a03742d6904d221e0b3c282413f822243c428d8607015a02c402586251066040c0138003199e0ad4100412388e21d12088c04b01fe042e38c906681ff181c05880ad1066012c31281030c26175c32c866d0cf61a1482f80d322ce07e407f8139020b148c896410380ca0d1c32e8178809702c430380ad10661fd402540ff9366042a025c607077e417c2ee810300961a8c32d8247221e041407f404b8206204c00185dd015a175c08686070cd21a1473a8ef70906193c85f85b70b5a012a081c3bf0205042e2a280ee8207181c40588130bba005400982cf0a0a1a8c32d80ff8a4612da077c13f21361afa058c58f081a02c473d80ef20be1b2c8b090011eb503be0588f83074e0112058cf830c3a10342c78e7b0162417c8b08f5b12620112058c5dd1f0639ec20685d70c0e19a483680b11bce42cc40e8eda8163104c50483b104a502b605680b10c4e4832073d0a5221e1252071d0770efd038656a85a3182901a605186ad0d5603845d880d901c6009c73a927b195201a456c805505aa039c085821f03f22bf452240e78d561ab40138ca900d22b6402a8af681c71aac05180e10d5a3254338901f0d21038635580a3262e03844d989470d21038607081f5102615dc355856f004e039c27e80e281cf20ec088891a81c7009c07081f5262e038435f86ab0aee036415e856502ea1a1c34780a303464aac16887250eee038c2a881032136042c3378d6a81c7036434782d508f61f4417b85170939038616286870aee1a8c070834912a601b40ab80e316021022070c6ab0d5a1a3c051806d01c2009c7f38cab022219bc56c869100aa2eea070c9b305e9032e6cd90eb04ba35040328c3f14e2032c39a87a502a601b4309839d00e9032e5c588fd199e026c04e8e75251e157c553865280cb1a148bc90550abe003c1b9856f02ce3e4403240bd825600d205bc137006902ae291800d0a490296481811d0bc90246096807480e32c2c30786690bae353c0488c491bfe01c408e86af05963272038c07500e21794197812d073e0382048cd4f161602dc5ca80a51a8e01c404891d1193902965ca82bd016e19a4976884f1a5a0e143a48cd31a1902465ca80f3006901c65ca890914b6355c0388d531d46158c5fc4071810e0b2a01dc1fd213d00de430876f1051002647180090076167c2ed803716aa2aa40388b3101461dac970879505461c0c11c407180761dac01d8037155200245aa857500e100de01b803b0ed601c404891490f2a1c9c2cf820d001211141968fdd1f7a0a8c5df403780761dac038817b012245243ca87270b3e08342ed800901460b4415c808f014a00dc055850306a6324a055c9a513aa0a8c1e28fbe806f029427885db00761dac038809122921e5439380a305a20ae416c80ef00120d4c01b40a582f6176c01d876b00e202448a487950e4e028c16882b9011e0b64077859f041a00247e180a51fa60f1405582a3006f05ec2cf80bd190e4bc48788d9d006d029601d859f041a028c3b5817b0bb6) (q (ReplayFast.packedGroup 6 0x10c05584cc816f30047bf804e8157153405b80ab0c261a9a05bc5770552010c06a828d13661aac0a78a87180203f4185821e81571f742bb80710552010c0a386ab014b35ac58a8d6d009e4cec318407f8ad6058443a4071a38a157c34780c900e21a8c199807ba5e2452c162877f01c6093487f407181924d9a02bc6852392462c03c887d09ae3a72028c6ab029e0b5441380052676087c5028a571e8229d2021c66900ae010c2d9886c80870144347852500a2042434780711b0601ec2a28f37066601a408e804280f7014404b805c80e30144476805d00a21a3c6ae88ed00ae07e4355814f05aa0c8416c857b0fe50176355814f0fa20b5202bc6690e1a043a028c54b11da012a022c46902b9010e3de90990d560172016c2d5004f1abc01940218cea110a00ec0970c1e19a42eb85dd003a16d48d48057008a009c0318dff073e0cbc1888e31005a246409382ff0086157c28e80211f3e2bac54c8110805b1774022802700c600742eb839f012e0cbc1888075235238c404f8051005a08643348dff00ae16d4307818700e2008c02a927b0d0a39d42ab87d505d60fec367807b00b60442038c21d17c62f641f3811e80a31d9460740278bba025c00e91a903f2009c18880690f7a426407f4027808a015c2ee8097003a46a40fc85d700ea014488489191afe4da420c87d31b36420c2c5847b072247fc02780b5057a1c743668f4b1a9e009c6034051808a17742eb807500ae025c00e91a90b6a07e412e807f00a235fc3e98e510b1601c433a80a5009e02d415e871d0d7211e423f82d508fa357a052d3690d5e4504610407f80ea46a41cf832f014a38c2022c057008a3e0a02bc057003a16d4307866900fe09b413980ab0d8629ac32040ab8c66056203fc057003a16b4334934b06ae18d4834841f20b1015e02b85dd012e00748d481f9015601a43de909901fe018c055405785c600742da85dd012e183c334807f00ae177400e809716be2dc417180d910d6175c03a80ab0b6a16b4103820900a21a1c4799293078a02dc1648fe5070e2e741f2811e816f02dc1718a2110d619a424886650a7601dc4e4851d1f25015e04b85dd131e177405582e3012e00748d485b50b5a081c10481f90c1e0974864871d210202e46578a4d0cd2014403890d900ae329a05cc5dd012e00748d481f921921c742eb807501560b8c2da85ad040e082430786690d5e35d42c58051252619d402b920508fe357a02bc54d00ae477c5368687092102de27887110e9102ae2ee8097003a46a42eb839f065e38c41888075014b086410e9294813f087459d407f81b61df42a884931eb9007603f80630039022e15992a280ff022c00ec5dd003a01fc907809705c60c4406d407f803a177430785230d0a3e1c04f807f24f62b3a04fc60f1f0e39d48c2812f0c6a3bda045c5dd0156177400e80b9241e1a1c2eb88f31762025c30786690e1a0c540d686ef050218fc3d589be803b022c00e85d70bba043c03a80970cd21a1c5d8881300c623cc73486130c6a029433a809f046a33d40278d75078a0af42c590fd08ee3c740ef409f8bba025c9b485dd021e022c0528097013e119c20c40a5812e4a4c64e409f803a204c31986870bae022c47985dd021e01d41e284fb0156405a045c0270039020600687850aad00762ee8097066a0072021c075043208745e381c31465007630785d71296007408785dd0bae010c71882191c6201d410e84dd17b22f8c2338e5e8087177404b88e4803b175c2ee810f00ea025c4e6822523520cbc045801d227a07fa00ec5d7139a08942ee809723520cbc00e810f0102169c0458e3100ea183c021864118220bfc10e8b3b1596370a045c63514b9010e2ee85d7021e025c82f91a9065e020432c86611daa183c334869d0aae010c973808a810300742eb85dd021e01d44e68225012e417c2c8832f005a196403d8903010206240c8802b01da2b3a00ec60f139a3b54141863f20be16442eb8225021e177404b801d092646aa04ec5130a0e34ca04bcdf5010e0852039c07319321abc6a5407380e60402048c0d31b4608da043c087002101ce00c89070d2a3652031c027014900ce6cd806d006500f63de80688073161c3a6879900e500ce33d80331152319c2ee8b511916080c01c8c7705aa21e493d805f041a00f434a8e2a80bf39d4063403d96a2322c10180d3012d00e663382d510f2119c5a880390bba322a01cc46f033100ce16a8c6710f23234642851f0671008e1978090804301d410c821d09e62fe200fc0d91aea2c6c3d4804e8023177407780270022007c88785d7176245b45e9401f804e2ec401887490bae004400f803301621a1c0818e9f0cd200842bb875d004616ac33285331205008e08688d48043181c01c809f1762009c34380b10cd218d431f864f21be1a8404e85710e8e0d54979828b26a5007e010801f04462f4a008c687004e175c47980230b6a19a4331803d03f200cc0188749020619845d88f1d002200e404f80b11d3e028c02f88130aee037405b857080bf1a1c479881309fa44b407a40238066009c01887490206198c33086690bae1a1c5d88f1d002200e482f8531013a0ad446a40118062017c008802300c61bf45d786f711aa028415b403997621ecc059403382061a1c01385d711e600c43a48bb1014602c433488130aee) (ReplayFast.packedGroup 6 0xfc203fc0632531012e980840e800f211404280070022012c003801d26d202c4046807f012300c40328021021502360468aed000e025c9b4408d84ba02340088006811b2dc427b8c3304ba01fc6768bd9000e175c1a1803100ea34040108cd90b1619dc17b847b106a297c1718cca80ff2dc40038f4911a602340309369000601fc1b3814d1ebe193a046c08d14be001c67a8291010a00c466c855f02960e12046c0070022021600e800680e30eec7f940699692147a016c0d3005a167c00383950dce434424f402d805a29bc86982d513a2018c6a080190b3e001c28f804d00c635043738b4917da173491c80f0805b00b4373859f069a02fc570862080c71a3c00080710fa6018c02580690f7a1e34000868f2322080c6bf406380c601ee025801d002101c61a180011fce01441a2406380023f9a028c051009501760c1811a80a3008473480690f7a1e34000868f1b361f4c0288fe70e6e4da2028c0010d5601a43de90990146018c17184bf0169008601086870097000418840378cba3c92010c67b00422e2c0258037003a2ea201bc67b0d0e1a0c03a8685172a2cec01b8b7080971a1433d8b9508f20364341807500962dfc1ef8b70809719ec55886870d0601d404f8685172a19b4025875f0f1246545d480b10dce3cd45b8404b8cf62ac43438b3b01b21a0c03a866d0cb61ccc3c0804b0dce162c0288b4b058220d478186b907ca051c3c586f7232a01dc5d482e314410146342867b172a197403088eb0691012e30486850cf62e5432c861d08d617d499e8b9c808f303c6ab88cb10cd00860238021068619ec34180750d0e2fbc10e86850cda00746a08b030b1647cc391846d1ed90086023867b0d0601d434386850cda012c1a1801d004208740288c49161607f40484051857611e40288acd18c642dc8f9405188f208740288aed164a0f142c592ff0f321702028c479043a034c0fe8ed9060a1c8c38e8701240a08cc2c5829f100e32ea010cbf9176a034c607801d0b162af4010871d1db1012e023801d0162003c34280c90cf6036a023c67b008e012c69e867b00a21a146a984790d0e302c15d868300ea19b402e81511af2162c3d78777087e00d202ec67b0d0e302c15d86851aa62a9418784cf1525014633d80d30d0a354c0be8c5e8097012c33d86830d6a01d2025c67b0d0601d42c380470d0e1a143288bef180e2fe4069820326162f8c02588630265012e5f7853f0119011e33d86850e91010e88b82288007002c00180470096014402186a5047e1a8a028c003008e012c33592890016211c02888e925da05a41994051a42e211a025c05500c9011e00592890006011c34280650abe365c025855711da0294214404b808e000c8e28685052e0194005816b100d011e00580470aee012c3524047808e1a1c03d8812808f002c023823f0d46012e0428806808f4a240bf400b8cf61a8c00c86950dc9000e00186830c5217f414b87db0c5a002a021d2290a460602001c7410006177a005c70b1bcd000e04b80b08003000404b80928003024c008804700b6010c02380930cd202ac063805100e2012c005800100061a3c66786a30c6a4274100400b8126012c00080ab0006031c1718043008e19a402880710e8a3a7c306838907460eac02e8303016e175c78486a3017216ac2da86130d221ef43e190990ee21e7405e82b90d56036400590f9048a4a7455c40bd8cd219948d3848f00550176049804b0156031c1718043008e19a402880710e8a017205bcf070d560b5428680bc80bb1a3c02e83ef02122aba028ce750003024c00880930086012c17180c7000202dc05589b300a102de30693110e7e154407c83a702750006063809300960b8c88780b721ce000205bc6fd0156024c0238669008603542d680b681ab021c04940c78162024a05cc6730cde22f476e8a3104d62f52025c0930172010c334804b0aae3af205ec0d902f60bdc52b404b8096024a05cc093021e1bf40438093021e16b405c40b7a21e02da05cc093021e039434783330086024c08780ab221e1bf402386691dbe02de26180e715dd02ae0238d97012619a40b490dc808f024c05886830d0a19b40498043136602f435580d9008e013c413909b015607e42df40ab85aa26cc348821f0f7629945448fa11515011e04980bd0d560b5402180ad0c0e1a144d9866d0cba011c1a3830310661a441c48d28810b1a141b0808481134ab404480d8808f011c6cb40a582da4432049c06d107101c60b183fe80871a3c0218ea1014a1594021881305521c6c05280930aca010c40982a91dfa4bb403886ab255a02da049c09301560a740fc80a50aca01c402180b90c4626cc35580d9009e251c18b909a8173010c04980ab053a07e4052856500e2204c1548efd022a1aac05bc0b701b102ae052854d0126010c038856b0baa02ac2b289b30d1e4334084852100ba363a055c6091ef641f43518bd70c4e4554856808a8127024c883809300ce02942b585690d1e02cc5d888068127019c04980a5a21615dc15480710086029435580d9180235b402792ed0fba0c2c07e8d6b0b1602ac543925f146e087c38e8d4909e21a1402c82ec8157182c2a786e8814b15dc03880ab0172051c15480430d56053c6008b151ada013c3ee830b0ce64a3c05287330c261efc85089b30d2102e62a78f508157)))) (q (q (ReplayFast.packedGroup 6 0x8e0358022819701ac065410d80d621a205dc06b017501de0358076821701ac300410580d6222203ac06b00e9040e0358ece820301ac23640ff80d62e5207ec06b17c503ee0358af481f301ac5bf40f780d6320a07ac06b141503ce0358b4a81e301ac59d40ef80d62fba076c06b1605031e0358b1a816f01ac60340ab80d630da049c06b159902460358bb4810f01ac55e407b80d62c2a032c06b1561011e0358a20806b01ac3738035100632ec6ba807b18c6021c6a080910606024c03280b7008d024e035936d1006025c65d408780d6200c65d936d012e01f6018936c80f701ac03d8d7526da200c65d86e7006a025c01880071a82232c283854110a6157c000407b80d64db44018cbb015601ac03d86e7006a35d46a08541008d01ee035936d100632ec4998086808b1a1c2bb895300da0b141a4801d013a067408e80c702cd00d603580931a8201ac6ba80c900fa1b9c03d8c63057a00d48d68eef000201146ab4093a2124db203ec06b0a8101ee0078ce70fa501ae03d809280b301f4618404d8bba4ab4013820d01a619ec02c88f3009a352407383c50d663f4a026c2d50bba4ab418d802701a6013202cc2d50bba4ab418d802701a60164026c04d072a188418d8959128a242c47d806b2666013a02cc2d50bba4ab418d802701a62c544f480f70dfe08dc11c805905462d2465440278bba13c4013831b0032163406980ec804f13c400c802681db25644d3835313d1009e283802680e319ec25e83c509f623cc03840e78bba35aa072cad923e62f02071c0312531038603686a50d4601d42ac861314a9021600190e4805f182c05c401789aa001a00ac0d30199004e00a8013002e00bc1678495009501ce069808501ca326c2ed807316a6039c0718c9704061ad47208bbd0f2a1c9c86480e081cb2d4c0718c97010a039403986b524462ef408c8c1481cf02142ed825d01c6325c042807301ce2ef45a98a67232a1e5439390c905b2305427c8a4101e6268a073c0e3192e01cc2c380e3192e2d4c1028e011fb903962ed808481c71774042d2bd19390206042808080af021402b4043810a010a06ec08502c5036e04290cc81af02140b440c3810a030a06ac0852611031e04288008183021478e40bf810a24fa05ec0850da102e6042886c816f021428840ad810a1002052c0851fc502760428dfe811b02140f74069810a1f3a028c0852099012e0428664807b021434e402f802a005c2ce4009810a4b3a000c0010bba0004004803d016d00260698069000e000400c80090a36014401785dd011a34c405c872917310026028808500020024025802f0032147c2a981550bba37fc05c80a517322c3c106811303fa3762034c0c7000200242ee8d10805f00042ee8069009600040039243015a2e645ba85290f261d5c0178b8101be0fcc18d402f800e02b45cc80690002012c04e924316ea14a43ca8727065600bc051904b12ee02243798b8c815b000404e802f015a002462640ad815a0274000890f0c3102b603480a3026101a602580012486000404e8069005e028c00385db1ac22e6c6278d1304061fea04ec03d0002002405f409b8182141c24d408d8012000201ec001001200f2034c5dd000101460008009017900f600085dd26410006025809b00020144884816f01360234025805112ee000404e806915ae2d545df872b0079023604d808d0003000404d409d81360004193409b813a026c6b182031739027604d8d6302f602b45ce804b12ee357c699809d034200d2056c0ad17fe035c5ce809b1ac62c4c10280c700964ccc62890c90e464bc498b817b0f22065a056c17b01ae2e7404d8d631626081478a87230ec61e4415d8d5f018e34541c984670a520cc4205807519f235a204dc01d0096026c1a1800e8137051462880c71abe345448b804b210605ec8848011068602b404e8d33173a2ffc6b48391057a19dc2c591fd1a8e333c73a809b154d0326042912a818f0214895804a817f177465040a781e6080c0788db70dc5012e02580a70bba4c8400480a68097029c2ee804b016f002465040a7809601a464f86ab194d01a635786ad1abd012e0258001014d012e05b801900d2012a05bc04b0436176c0af40a7816e029c0fa804a816f029c5428b9d009620ac0a380a3012e43946b18035037a080c58240a7810a012c0b489170096314405380871ac5029e053807516262e7402580a3016b08149a740a7a62e012a048c0211b2d012e04880a7009602dc0008a8517fe358c69982bb1abe05ec04e8395016902de0008091014e012c5ff8d631d4635a4354817b0ba23452048c0a70002025c018804b150a34cc07d8097162600841a185d71ad2024403a8c510b161a8c06b861308a902d606b8cdc8157025c01840a7809600045ce404d84060682025c0a7001202ac05e8009016e0064004851b000e13c40268a2d1502012c2ec8a82809b01340fd80f10dc6426407b889917cd02ae00c800917f627846ac85d90096356a053c01909e202ac0538009016a02f62ee89e2816b002405a80b98bba2ff205ac009016a02de2ee8b98816b00240a085dd150102ae0038b8d17e2350c53989d506120704079804d2639029e18d8a7f17f62784079804d0612044c39286bb028502962ee8d44811b0b6c1884085810a029c6c540858cce19ac6ae406380c6) (ReplayFast.packedGroup 6 0x6600c85dd00ea03ec3eb80fc8033347c57887d717c1005607b85dd18f90046006800500260184001800b00da167c2ef8011002a007c00c8c7f00722ee200fcaf300722ada00cc06d0016003400180050026018400880150406034c39582a30dfe08cc00c821d022d00663578bde802b2d3c5bd8b2b0afe2a8a008c007001a002c001806d002a036400c8a0f153e00445ad4019800e01b4005800d0006048400ac39301a6080c2e885a90f2a1c9c168864b002a1abc55c8107145d00565e280e51566004451140138016004c352874b00fa0082009c00d000a39ec009800d000a38b4009800d000a002c1758fea8027000c005806d0372006400a801f0026177401880d30175007e00c800d000a06e40b382cd004a002c3428c27205100662ff861d1cd243ac32c9350802b00640dc806d00261a7c00a4019800600345094015801a000c842832e80070034002800b1cf6415400a800306ce18d431d803d0d461a9c29b865d0372062c8154015801a001473d800b20aa0184029802100c500461c9806f067d0036005800d00da00442ef8695002a0592006c68700da0054479800b0022204c31980070bbe00640e9820d001a0f6a00ac813003e005431a806d1cea0f3c246800b0022083c81a800717621a1c2ef80c1135a009a00fc06d002a454c2bb4015801600440368577002a136c2ef8bb100da1a5417c4015802a204a00ec01126d90056005801100da001c31985df001600440518893041a074c0b8800d81320dda005c00b1cd21a1c01b80048017007497286a3001a001400a800b013a182c03686330c6a00ac7c29281011610ac041841f003e23cc4684015801a01b400282eb044e002c04e80150aae3b9c042802d0d461a9431986350ad614dc059834b019e09cc1968a5c805b0034002808503a50056305805505fe010400a80af11d10056305800d05fe015402082c3000e01b4806809d003a00541f0915c801b00749b6802d008a010c02281f5003a182c036800d24f64b1c7bd80d100be023c2ab808106d60afc2f68056808707d40e980070146007403688f300861b0406f82bd244601944f489f100962762021c06d11e607d40e9800701460074021851500d201240238051074101a6003806d003a028c0fa88f3008614540e9806900e601dc3db806b18b501de00381f503a6028c0538a350c7207140b840739472029c62240698a2a074c15e806500d2011a028c3c500a101a615e92dd210e29da021c1d301b2013c15e804300ca01cc96e8d4880cb4b743db4043a446039a016c04503ea028c00e806d006a1b9c0038043005a015447981d3109a01940348d711a9a01ce281806b878a011a034c0350a2a01a402383c5188e421c53d4069814e2a52032c03513da27dc4ee804b878a13ec023cf9d0d2a3e92021cc5d1ada2a4484389f280772b7465b80b5183d00a68d686af057a306a00fc6a524f22f5a00bc55f2019004e0b380eb01d2011a005c01d1ef50016002867b0052005c842806d0bba002c00f8013008601ac003900d0c66012c01d912c80a31abc0394029800a19ec0d3802909a245e2014ce75000a19ec2ee927b0052182c7bd87d521d602fc0614029800a19ec0d3806d0052177434a806b0189002e00580050cf6014428d915c80a3005c002867b0e32001400f806d0cf61774032903b26024ce40358069026e129c0288a5c80d3001433d806b00da4c040698e312076005c2ee8a5d041a01444bb84a7094614ec4a4806902ed01461c183e9017a0144167406b91c60012032c00b0659012e05283b48017002c0024047a0ca012a00bc0050cf6069c00290850c5e005a014c08d0451005e03680050cf6007c06d8029002e147a01dce4d019a08bc7274017857e005c03c40298cf6037436d4027804e235200bc0d5102d005600a8016803f1d04002c041000a02c49b64005800a01b403a80350b16007c07880f300ca040c33b82c10192011c02980211cae1a8c30991990bce01dc3d1855f0f1e11e407f401f806a01f4010800501a6007c04980c7010e032435280ed0042041407a886705ee01ec2b28000803f034c03680750b16007c0148090803f01b403a91f30e461e747109236800b01b403a800501f2043405580fd003e1d94197801b01f64db41a18031006a0084014ce210869007e00280fd0156043407c806d00ea10749308227044a07c4012802902a61a8c3538035184e008434c814724ba00ec1a08977100e2b42002c06d26da181c4a5807f26da0d0c00e80070062008474f806d00ea025c1c88005013e040c7ec85b51f4d00169b68343003a001c0368031012e0e4403f8075006a162c035810b016e001449380c7003e19dc36681a5250a00ec15282a10ff21854157406b80da4db41a1801d0062025c003803523fe01ac0004097804201d407680ef0196087447981010a3a1d247f9406b800e141c9b6801d000e0e4403f86070172034c03587b480ff01b403a936d003a00c40fc8edb044a0ccc0698e31013e07f43b2808680c71a9405686a2808300749b6402b803a3dec1f483830152124c0158083008210c200dc01b0a4a3574031807f0212373a031c60b00363574292803d012e002482b80631ced006e15880970c16178c9768097003631a450d87dd0bbd01ae03580e281c301ac070409f80d6027a00fc06b003d)) (q (ReplayFast.packedGroup 4 0x5e23d8fd121761dd439e8cb6802b036485d86e68027000c00689770012001c00884810c1602e4000803308f601b4002801316b62d3c208809a8027004c7e2873b134d004e3ba87790f221c9c47a8c1d06f6304a008c003001a25dc019860b017200042ee8009000e2d64654801523fe034c659811b005226a2006c00b01ae004400680a30cf617744098e690c26004c60d8b5915b610d465940138016035c00885dd0cf639a44098613001a299c8a4878b0f3e004c59e85e9153d004e00580d7014617740088a67001a19ec73491490f2a1c9c04487930eee004c40986130aee2ec4003800300da00ec86482d1047a2afc32683e5007e3f1460a80330ada01644cc401381461c7c45a88b32446212a008c0030c322d2403380a0801b002c06b80a30cf617740368e6916b632c460e9223196d002e00184cf0009000e036800b001a0014001801300c2001c0088019003e17749808017041a32c45338ca9148e2f0c56d846700de08747d7836f1d85007e00380d3001a004c001800b00da01d42ef832f0062008417582270abe008c479851d0e9247e200bc011000e004c005800d00da17749808017024230bc00f86af01cd007e069821d0eca1f5c34a8b1506d601c4583401980220034002801300c2000c005806d002a006407c85dd16f1) (q (ReplayFast.packedGroup 3 0x3c2ee800d00060044305800924b6000423d8015092e028c00386af01b21d8402782bd0026228c4f44015801e000c2ee8f7b258e20ac2bb8953030a06247ba908480270364051820311f5004624b800f000e003403686af0099003e007800500820072007c041001e000a006c003001a004c008800f801e0d0c9b64011801a0044001801319ae00cc01080c901ee00bc02e8001006a11ec0704013801a0104002800d00390046001801b099e0074002400d800617740068f7b0022339c30c8004802300343058003017200044bb8009000e01b401980110902005408d80050146004a00ac47b002a005c63d93631959) (ReplayFast.packedGroup 2 0x1e001c33d85dd001a0d64001806d000200140648cd705d60ebc00580d3065a069c28f8e7524f62bf41c183cf00b621ca000c00f0bba0034001806d0146000400480d905aa335c4bb804f255a022415e87230f22004458a82a3012900468a48353162d0026357800c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32373 : (runProg 6 (evenMask 217) (s32373,get4 s32373 0) p32373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h4 h20 h64 h68 h76 h84 h90 h94 h95 h100 h112 h116 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32373 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4028 u76 76),Z7661,(R u1 Z4 1)⟩,⟨(R u20 Z878 20),(R Z4925 u100 100),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1924,(R Z5488 u112 112),Z1924,Z1924⟩,⟨(R u126 Z2803 126),(R (R Z6775 u4 4) u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z290,(R Z4342 u112 112),Z290,Z290⟩,⟨(R Z1127 u94 94),Z5030,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),Z5604,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),(R (R Z6865 u4 4) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,(R Z4594 u112 112),Z473,Z473⟩,⟨(R Z1393 u95 95),Z5273,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2250,(R Z5703 u100 100),Z2250,Z2250⟩,⟨Z3512,Z7058,Z3512,Z3512⟩⟩,⟨⟨Z679,(R Z4802 u76 76),Z679,Z679⟩,⟨(R u65 Z1701 65),(R Z5374 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2473 64),(R (R Z5990 u4 4) u68 68),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3737,Z7317,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4100,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R Z4950 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1960,Z5519,Z1960,Z1960⟩,⟨(R u120 Z2855 120),(R (R (R Z6797 u4 4) u68 68) u95 95),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4400,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1183 20),(R (R Z5196 u90 90) u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5626,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6901,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4660 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u20 Z1409 20),Z5303,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2291 u76 76) u112 112),Z5741,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3566,Z7090,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R Z4828 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R (R Z5398 u90 90) u112 112),Z1743,Z1743⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6717 u4 4) u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7455 u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z4982,Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5551,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R Z6819 u4 4) u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4476 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5223 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z5655 u100 100),Z2196,Z2196⟩,⟨Z3372,Z6938,Z3372,Z3372⟩⟩,⟨⟨Z569,(R Z4742 u76 76),Z569,Z569⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5329 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),Z5784,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3613,Z7173,Z3613,Z3613⟩⟩,⟨⟨Z771,(R Z4853 u76 76),Z771,Z771⟩,⟨Z1770,(R Z5436 u112 112),Z1770,Z1770⟩,⟨(R Z2637 u52 52),(R (R Z6737 u4 4) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3861,Z7516,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4298 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z5006,Z1079,Z1079⟩,⟨Z2030,Z5579,Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R (R Z6844 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4536,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R Z5247 u100 100),Z1349,Z1349⟩,⟨Z2230,(R Z5676 u100 100),Z2230,Z2230⟩,⟨Z3428,Z6995,Z3428,Z3428⟩⟩,⟨⟨Z641,(R (R Z4784 u76 76) u90 90),Z641,Z641⟩,⟨Z1649,(R (R Z5352 u90 90) u100 100),Z1649,Z1649⟩,⟨Z2412,Z5823,Z2412,Z2412⟩,⟨Z3674,(R Z7218 u95 95),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4876 u76 76) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1843 u4 4) u52 52),Z5458,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2719,(R (R Z6754 u4 4) u68 68),Z2719,Z2719⟩,⟨(R (R Z3988 u76 76) u90 90),Z7589,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4044 u76 76),(R Z7734 u95 95),(R u1 Z15 1)⟩,⟨Z909,Z4933,Z909,Z909⟩,⟨Z1937,Z5494,Z1937,Z1937⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6783 u4 4) u68 68),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z295,Z4350,Z295,Z295⟩,⟨(R u7 Z1141 7),(R Z5037 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z5610 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R (R Z6873 u4 4) u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4616,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1397,Z5280,Z1397,Z1397⟩,⟨Z2254,(R Z5718 u112 112),Z2254,Z2254⟩,⟨Z3521,Z7070,Z3521,Z3521⟩⟩,⟨⟨Z687,(R (R Z4806 u76 76) u112 112),Z687,Z687⟩,⟨Z1712,(R Z5378 u90 90),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R (R Z6010 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z7338,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4196,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z4956,Z969,Z969⟩,⟨Z1966,(R Z5524 u100 100),Z1966,Z1966⟩,⟨(R u127 Z2862 127),(R (R Z6801 u4 4) u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4432,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,(R Z5200 u90 90),Z1210,Z1210⟩,⟨Z2171,(R Z5632 u112 112),Z2171,Z2171⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z6906,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z545,Z4676,Z545,Z545⟩,⟨(R u20 Z1414 20),(R (R Z5315 u90 90) u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2310,Z5755,Z2310,Z2310⟩,⟨Z3572,Z7107,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R Z4832 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5406 u90 90),Z1756,Z1756⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z6722 u4 4) u68 68) u95 95),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3823,Z7491,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,Z4986,Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z5557,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R (R Z6829 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4486 u100 100) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R Z5228 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,(R Z5659 u100 100),Z2209,Z2209⟩,⟨Z3382,Z6953,Z3382,Z3382⟩⟩,⟨⟨Z605,(R Z4746 u76 76),Z605,Z605⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5336 u90 90),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2347 u125 125),(R Z5796 u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3635,Z7185,Z3635,Z3635⟩⟩,⟨⟨Z780,(R Z4860 u76 76),Z780,Z780⟩,⟨Z1791,(R Z5443 u100 100),Z1791,Z1791⟩,⟨(R u116 Z2643 116),(R (R Z6741 u4 4) u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3866,Z7525,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z263,(R Z4307 u90 90),Z263,Z263⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5014 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2043,(R Z5589 u100 100),Z2043,Z2043⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z6850 u4 4) u68 68) u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4554,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,(R Z5252 u100 100),Z1363,Z1363⟩,⟨Z2238,(R Z5682 u100 100),Z2238,Z2238⟩,⟨Z3441,Z7011,Z3441,Z3441⟩⟩,⟨⟨Z649,(R (R Z4788 u76 76) u90 90),Z649,Z649⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5356 u90 90) u100 100) u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 Z2441 127),Z5833,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3689,Z7250,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4883 u76 76) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z5466 u112 112),Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6758 u4 4) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7598 u95 95),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,Z7750,(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4940 u90 90) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5509 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),(R (R Z6787 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4372,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5043,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z5615,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3095 u52 52) u58 58),(R (R Z6878 u4 4) u68 68),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z493,Z4632,Z493,Z493⟩,⟨Z1401,Z5287,Z1401,Z1401⟩,⟨Z2258,Z5726,Z2258,Z2258⟩,⟨Z3528,Z7077,Z3528,Z3528⟩⟩,⟨⟨Z696,(R Z4818 u76 76),Z696,Z696⟩,⟨Z1723,(R Z5385 u90 90),Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z6354,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,Z7372,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4216,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z981 20),Z4961,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1972,(R Z5528 u100 100),Z1972,Z1972⟩,⟨(R u120 Z2908 120),(R (R Z6808 u4 4) u68 68),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4444 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1223 120),(R Z5206 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,Z5638,Z2180,Z2180⟩,⟨Z3317,Z6919,Z3317,Z3317⟩⟩,⟨⟨Z552,Z4714,Z552,Z552⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5319 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5762,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3591,Z7122,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4839 u76 76) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1760 u100 100),(R Z5419 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2598 116),(R (R Z6726 u4 4) u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3835,Z7497,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4279 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,(R Z4992 u100 100),Z1064,Z1064⟩,⟨(R u71 Z2012 71),Z5564,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),(R (R Z6833 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R Z4506 u100 100),Z387,Z387⟩,⟨(R (R Z1310 u30 30) u58 58),Z5236,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2216,(R (R Z5665 u100 100) u112 112),Z2216,Z2216⟩,⟨Z3388,Z6965,Z3388,Z3388⟩⟩,⟨⟨Z623,(R Z4771 u76 76),Z623,Z623⟩,⟨Z1574,(R Z5342 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2391 126),Z5802,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3651,Z7196,Z3651,Z3651⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4864 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1815 u100 100),(R (R Z5447 u100 100) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2647 116),(R (R Z6745 u4 4) u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R Z3895 u76 76),Z7541,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z268,(R Z4324 u100 100),Z268,Z268⟩,⟨Z1106,Z5019,Z1106,Z1106⟩,⟨(R u120 Z2059 120),(R Z5593 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3021 57),(R (R Z6856 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z446,(R Z4564 u112 112),Z446,Z446⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,⟨Z2242,(R (R Z5688 u100 100) u112 112),Z2242,Z2242⟩,⟨Z3451,Z7039,Z3451,Z3451⟩⟩,⟨⟨Z653,(R (R (R Z4792 u76 76) u90 90) u112 112),Z653,Z653⟩,⟨(R u1 Z1674 1),(R (R Z5361 u90 90) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2449 u112 112),(R Z5843 u112 112),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3708,Z7293,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),(R Z4889 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,Z5473,Z1908,Z1908⟩,⟨Z2761,(R (R Z6764 u4 4) u68 68),Z2761,Z2761⟩,⟨(R Z4010 u76 76),Z7607,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z921 20),(R (R Z4945 u90 90) u112 112),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1955,(R Z5514 u112 112),Z1955,Z1955⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z6793 u4 4) u68 68),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4392,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5052,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,Z5620,Z2138,Z2138⟩,⟨(R u126 Z3205 126),Z6891,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z515,(R Z4650 u112 112),Z515,Z515⟩,⟨(R u20 Z1405 20),(R Z5294 u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2262,(R Z5733 u112 112),Z2262,Z2262⟩,⟨Z3545,Z7084,Z3545,Z3545⟩⟩,⟨⟨(R Z703 u94 94),(R Z4822 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,(R Z5391 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2550 121),(R (R Z6713 u4 4) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3786,Z7429,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4227 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u52 52),Z4970,(R (R u20 (R Z996 u4 4) 20) u52 52),(R (R u20 (R Z996 u4 4) 20) u52 52)⟩,⟨Z1976,Z5542,Z1976,Z1976⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R Z6812 u4 4) u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4472 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5215 u112 112),Z1235,Z1235⟩,⟨Z2187,Z5645,Z2187,Z2187⟩,⟨Z3327,Z6926,Z3327,Z3327⟩⟩,⟨⟨Z559,(R Z4736 u76 76),Z559,Z559⟩,⟨Z1447,(R Z5323 u90 90),Z1447,Z1447⟩,⟨Z2330,(R Z5770 u112 112),Z2330,Z2330⟩,⟨Z3606,(R Z7141 u95 95),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4845 u76 76) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u100 100),Z5432,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2613,(R (R Z6733 u4 4) u68 68),Z2613,Z2613⟩,⟨Z3854,Z7506,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4286 u90 90) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,(R Z4996 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2019 71),(R Z5570 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R (R Z6840 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4524,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5240 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2221,(R Z5670 u100 100),Z2221,Z2221⟩,⟨Z3422,Z6977,Z3422,Z3422⟩⟩,⟨⟨Z629,(R (R Z4777 u76 76) u112 112),Z629,Z629⟩,⟨Z1606,(R Z5346 u90 90),Z1606,Z1606⟩,⟨Z2401,(R Z5817 u112 112),Z2401,Z2401⟩,⟨Z3661,Z7204,Z3661,Z3661⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4870 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1820,(R Z5452 u100 100),Z1820,Z1820⟩,⟨(R u116 Z2694 116),(R (R Z6750 u4 4) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z3974 u76 76),Z7570,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z286,Z4332,Z286,Z286⟩,⟨Z1121,Z5024,Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z5600,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R (R Z6860 u4 4) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z457,Z4576,Z457,Z457⟩,⟨(R Z1388 u95 95),Z5269,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2246,(R Z5694 u100 100),Z2246,Z2246⟩,⟨Z3471,Z7053,Z3471,Z3471⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4797 u76 76) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5367 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z5858,Z2463,Z2463⟩,⟨Z3715,Z7299,Z3715,Z3715⟩⟩,⟨⟨Z864,(R Z4896 u76 76),Z864,Z864⟩,⟨Z1920,Z5479,Z1920,Z1920⟩,⟨(R Z2769 u125 125),(R (R (R Z6770 u4 4) u68 68) u95 95),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨(R Z4020 u76 76),Z7639,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4030 u76 76),Z7662,(R u1 Z5 1)⟩,⟨(R u20 Z879 20),Z4927,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1925,(R Z5489 u112 112),Z1925,Z1925⟩,⟨(R u126 Z2806 126),(R (R Z6779 u4 4) u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z292,(R Z4344 u112 112),Z292,Z292⟩,⟨(R Z1128 u94 94),Z5031,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z5606,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6869 u4 4) u68 68),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z484,(R Z4596 u112 112),Z484,Z484⟩,⟨Z1394,Z5275,Z1394,Z1394⟩,⟨Z2251,Z5708,Z2251,Z2251⟩,⟨Z3515,Z7060,Z3515,Z3515⟩⟩,⟨⟨Z680,(R Z4803 u76 76),Z680,Z680⟩,⟨(R u65 Z1703 65),(R (R Z5375 u90 90) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2474 64),(R (R Z5998 u4 4) u68 68),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3738,Z7326,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4108,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),Z4953,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1961,(R Z5521 u100 100),Z1961,Z1961⟩,⟨(R u127 (R u120 Z2856 120) 127),(R (R Z6798 u4 4) u68 68),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4404,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1193 20),(R Z5197 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2163,Z5627,Z2163,Z2163⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z6902,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4666 u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1410,Z5305,Z1410,Z1410⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z5745,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3568,Z7091,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z714 7),(R Z4829 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R (R Z5399 u90 90) u112 112),Z1744,Z1744⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6719 u4 4) u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3805,Z7464,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4248,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1044,Z4983,Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z5552 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R (R (R Z6820 u4 4) u68 68) u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),Z5224,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,(R (R Z5656 u100 100) u112 112),Z2198,Z2198⟩,⟨Z3373,Z6946,Z3373,Z3373⟩⟩,⟨⟨(R Z570 u4 4),(R Z4743 u76 76),(R Z570 u4 4),(R Z570 u4 4)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5332 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),(R Z5789 u112 112),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3620,Z7174,Z3620,Z3620⟩⟩,⟨⟨Z774,(R Z4854 u76 76),Z774,Z774⟩,⟨Z1771,Z5437,Z1771,Z1771⟩,⟨(R Z2638 u52 52),(R (R Z6738 u4 4) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3862,Z7518,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4300 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z5010,Z1082,Z1082⟩,⟨Z2032,Z5582,Z2032,Z2032⟩,⟨(R u121 Z2963 121),(R (R Z6847 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4540,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5248 u100 100),Z1355,Z1355⟩,⟨Z2233,(R Z5678 u100 100),Z2233,Z2233⟩,⟨Z3433,Z6996,Z3433,Z3433⟩⟩,⟨⟨Z644,(R (R Z4785 u76 76) u90 90),Z644,Z644⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5353 u90 90) u100 100),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2438,Z5826,Z2438,Z2438⟩,⟨Z3675,Z7221,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z828 1),(R Z4877 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5462,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2735,(R (R (R Z6755 u4 4) u68 68) u95 95),Z2735,Z2735⟩,⟨(R Z3990 u76 76),Z7590,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4056,(R Z7738 u95 95),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4935,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5497,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R (R Z6784 u4 4) u68 68) u95 95),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z296,Z4356,Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z5038 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z5611,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),(R (R Z6874 u4 4) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4622 u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1398,Z5283,Z1398,Z1398⟩,⟨Z2255,Z5720,Z2255,Z2255⟩,⟨Z3522,Z7072,Z3522,Z3522⟩⟩,⟨⟨Z689,(R Z4811 u76 76),Z689,Z689⟩,⟨Z1714,(R Z5380 u90 90),Z1714,Z1714⟩,⟨(R u57 Z2518 57),(R (R Z6014 u4 4) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,Z7340,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4200,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z971 20),Z4957,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1968,(R (R Z5525 u100 100) u112 112),Z1968,Z1968⟩,⟨(R u127 Z2865 127),(R (R Z6802 u4 4) u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4440,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R (R Z5201 u90 90) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,(R Z5633 u112 112),Z2173,Z2173⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6909,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z547,Z4686,Z547,Z547⟩,⟨Z1427,(R Z5316 u90 90),Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z5756,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3574,Z7110,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),(R Z4833 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5408 u90 90),Z1757,Z1757⟩,⟨(R u116 Z2589 116),(R (R Z6723 u4 4) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3824,Z7493,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4264 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,Z4987,Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z5559 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R (R (R Z6830 u4 4) u68 68) u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4488 u100 100) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),Z5231,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z5661 u100 100),Z2210,Z2210⟩,⟨Z3384,Z6955,Z3384,Z3384⟩⟩,⟨⟨Z606,(R Z4747 u76 76),Z606,Z606⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5338 u90 90),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u126 Z2380 126),(R Z5797 u112 112),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3644,Z7190,Z3644,Z3644⟩⟩,⟨⟨Z787,(R (R Z4861 u76 76) u112 112),Z787,Z787⟩,⟨Z1802,(R Z5444 u100 100),Z1802,Z1802⟩,⟨(R u116 Z2644 116),(R (R Z6742 u4 4) u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3868,Z7528,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z264,(R Z4308 u90 90),Z264,Z264⟩,⟨(R (R Z1102 u30 30) u54 54),Z5015,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2048,(R Z5590 u100 100),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z6851 u4 4) u68 68) u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4556,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,(R Z5254 u100 100),Z1364,Z1364⟩,⟨Z2239,(R Z5683 u100 100),Z2239,Z2239⟩,⟨Z3443,Z7012,Z3443,Z3443⟩⟩,⟨⟨Z650,(R (R Z4789 u76 76) u90 90),Z650,Z650⟩,⟨(R u1 Z1663 1),(R (R Z5357 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2443 127),(R Z5838 u112 112),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3690,Z7251,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4884 u76 76) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z5468,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6759 u4 4) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z7602 u95 95),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4076 u100 100),Z7754,(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R Z4941 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1951,Z5510,Z1951,Z1951⟩,⟨Z2825,(R (R Z6788 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4376 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z5045,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z5617,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3106 116),(R (R Z6880 u4 4) u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z503,Z4636,Z503,Z503⟩,⟨(R u20 Z1402 20),Z5290,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2259,Z5727,Z2259,Z2259⟩,⟨Z3530,Z7078,Z3530,Z3530⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4819 u76 76) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1724,(R Z5386 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z6362,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,Z7379,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4220,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u20 Z992 20) u52 52),Z4964,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1973,(R Z5530 u100 100),Z1973,Z1973⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R (R Z6809 u4 4) u68 68) u95 95),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4448,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),Z5209,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,Z5639,Z2183,Z2183⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩,⟨⟨Z553,Z4716,Z553,Z553⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5320 u90 90) u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2322,Z5766,Z2322,Z2322⟩,⟨Z3593,Z7123,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4840 u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1761 u100 100),(R Z5424 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2599 116),(R (R Z6727 u4 4) u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3837,Z7502,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z194,(R Z4280 u90 90),Z194,Z194⟩,⟨Z1070,(R Z4993 u100 100),Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R Z5566 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),(R (R Z6834 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4508 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5237,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2217,(R Z5666 u100 100),Z2217,Z2217⟩,⟨Z3390,Z6972,Z3390,Z3390⟩⟩,⟨⟨Z625,(R (R Z4772 u76 76) u100 100),Z625,Z625⟩,⟨(R Z1577 u63 63),(R Z5343 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2393 126),Z5805,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3653,Z7198,Z3653,Z3653⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4866 u76 76),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R Z1816 u100 100),(R Z5448 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2651,(R (R Z6747 u4 4) u68 68),Z2651,Z2651⟩,⟨Z3931,Z7548,Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z269,Z4326,Z269,Z269⟩,⟨Z1108,Z5021,Z1108,Z1108⟩,⟨(R u120 Z2072 120),(R Z5594 u100 100),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3022 57),(R (R Z6857 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z452,Z4568,Z452,Z452⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨Z2243,(R (R Z5689 u100 100) u112 112),Z2243,Z2243⟩,⟨Z3454,Z7041,Z3454,Z3454⟩⟩,⟨⟨Z654,(R (R Z4793 u76 76) u90 90),Z654,Z654⟩,⟨(R u1 Z1675 1),(R Z5364 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,(R Z5845 u112 112),Z2459,Z2459⟩,⟨Z3710,Z7294,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z854 65),(R Z4890 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,(R Z5474 u112 112),Z1911,Z1911⟩,⟨Z2764,(R (R Z6765 u4 4) u68 68),Z2764,Z2764⟩,⟨(R Z4012 u76 76),Z7614,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z924 20),(R Z4946 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1956,Z5515,Z1956,Z1956⟩,⟨(R u120 Z2852 120),(R (R Z6794 u4 4) u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4393 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5193 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5621,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6893,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z519,(R Z4652 u112 112),Z519,Z519⟩,⟨Z1406,(R Z5296 u112 112),Z1406,Z1406⟩,⟨Z2271,(R Z5734 u112 112),Z2271,Z2271⟩,⟨Z3547,(R Z7086 u95 95),Z3547,Z3547⟩⟩,⟨⟨(R Z704 u94 94),(R Z4824 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1731,(R Z5392 u90 90),Z1731,Z1731⟩,⟨(R u121 Z2551 121),(R (R Z6714 u4 4) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3787,Z7445,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4228 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z4972 u112 112),Z1023,Z1023⟩,⟨Z1977,Z5543,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z6813 u4 4) u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4473 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),Z5216,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,Z5648,Z2188,Z2188⟩,⟨Z3337,Z6929,Z3337,Z3337⟩⟩,⟨⟨Z562,(R Z4738 u76 76),Z562,Z562⟩,⟨Z1458,(R Z5325 u90 90),Z1458,Z1458⟩,⟨Z2332,(R Z5772 u112 112),Z2332,Z2332⟩,⟨Z3608,Z7146,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4847 u76 76) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨Z2632,(R (R Z6734 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3858,Z7508,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4287 u90 90) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,(R Z4997 u100 100),Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z5572,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R (R Z6841 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4526 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨Z2222,(R Z5672 u100 100),Z2222,Z2222⟩,⟨Z3424,Z6978,Z3424,Z3424⟩⟩,⟨⟨Z631,(R Z4778 u76 76),Z631,Z631⟩,⟨Z1614,(R Z5347 u90 90),Z1614,Z1614⟩,⟨Z2402,(R Z5818 u112 112),Z2402,Z2402⟩,⟨Z3663,Z7207,Z3663,Z3663⟩⟩,⟨⟨Z811,(R Z4871 u76 76),Z811,Z811⟩,⟨Z1823,Z5454,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6751 u4 4) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨(R Z3976 u76 76),Z7572,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z287,Z4334,Z287,Z287⟩,⟨(R Z1123 u94 94),Z5025,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5601 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6862 u4 4) u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z459,Z4582,Z459,Z459⟩,⟨(R Z1389 u95 95),(R Z5270 u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2247,(R Z5696 u100 100),Z2247,Z2247⟩,⟨Z3472,Z7054,Z3472,Z3472⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4799 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5368 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2464 64),Z5864,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3716,Z7307,Z3716,Z3716⟩⟩,⟨⟨(R u20 Z866 20),(R Z4899 u76 76),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1921,(R Z5481 u112 112),Z1921,Z1921⟩,⟨(R Z2770 u125 125),(R (R Z6771 u4 4) u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨(R (R Z4022 u76 76) u112 112),Z7646,(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4036 u76 76),(R Z7699 u95 95),(R u1 Z12 1)⟩,⟨Z882,(R Z4930 u112 112),Z882,Z882⟩,⟨Z1928,(R Z5490 u112 112),Z1928,Z1928⟩,⟨(R u126 Z2807 126),(R (R Z6780 u4 4) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z293,Z4346,Z293,Z293⟩,⟨(R u7 Z1135 7),Z5034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z5608,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z6870 u4 4) u68 68),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4602,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1395,(R Z5278 u112 112),Z1395,Z1395⟩,⟨Z2252,(R Z5710 u112 112),Z2252,Z2252⟩,⟨Z3517,Z7064,Z3517,Z3517⟩⟩,⟨⟨Z682,(R Z4804 u76 76),Z682,Z682⟩,⟨(R u65 Z1704 65),(R Z5376 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R (R Z6002 u4 4) u68 68),Z2507,Z2507⟩,⟨Z3739,Z7329,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z4954 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,(R Z5522 u100 100),Z1963,Z1963⟩,⟨(R u127 (R u120 Z2859 120) 127),(R (R Z6799 u4 4) u68 68),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4408,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1194 20),(R Z5198 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2164,Z5628,Z2164,Z2164⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z6903,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4668 u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u20 Z1411 20),Z5308,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z5748,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3569,Z7101,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),(R Z4830 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R (R Z5401 u90 90) u112 112),Z1746,Z1746⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6720 u4 4) u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3806,Z7470,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,(R Z4254 u90 90),Z88,Z88⟩,⟨Z1047,(R Z4984 u112 112),Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z5553,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R (R Z6822 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4480 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z5225,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,(R Z5657 u100 100),Z2204,Z2204⟩,⟨Z3375,Z6947,Z3375,Z3375⟩⟩,⟨⟨(R Z572 u4 4),(R (R Z4744 u76 76) u112 112),(R Z572 u4 4),(R Z572 u4 4)⟩,⟨Z1490,(R (R Z5333 u90 90) u112 112),Z1490,Z1490⟩,⟨(R Z2345 u125 125),Z5790,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3632,Z7175,Z3632,Z3632⟩⟩,⟨⟨Z777,(R Z4857 u76 76),Z777,Z777⟩,⟨Z1773,Z5438,Z1773,Z1773⟩,⟨(R u116 Z2640 116),(R (R (R Z6739 u4 4) u68 68) u95 95),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3863,Z7523,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z247,(R Z4305 u90 90),Z247,Z247⟩,⟨Z1088,Z5012,Z1088,Z1088⟩,⟨Z2035,(R Z5587 u100 100),Z2035,Z2035⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z6848 u4 4) u68 68) u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4546,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5249 u100 100),Z1358,Z1358⟩,⟨Z2236,(R (R Z5680 u100 100) u112 112),Z2236,Z2236⟩,⟨Z3437,Z6998,Z3437,Z3437⟩⟩,⟨⟨Z646,(R (R Z4786 u76 76) u90 90),Z646,Z646⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5354 u90 90) u100 100),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u127 Z2439 127),Z5828,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3677,Z7227,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z840 65),(R Z4878 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5464,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6756 u4 4) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3992 u76 76),Z7591,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4060 u90 90),Z7742,(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4937 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5501,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),(R (R Z6785 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z297,Z4362,Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z5040 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z5612,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),(R (R Z6875 u4 4) u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4624 u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u20 Z1399 20),(R Z5285 u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2256,Z5723,Z2256,Z2256⟩,⟨Z3524,(R Z7073 u95 95),Z3524,Z3524⟩⟩,⟨⟨Z691,(R Z4813 u76 76),Z691,Z691⟩,⟨Z1718,(R Z5382 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2535 121),Z6114,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,Z7347,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,(R Z4208 u100 100),Z35,Z35⟩,⟨(R u20 Z972 20),Z4958,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1969,(R Z5526 u100 100),Z1969,Z1969⟩,⟨(R u127 Z2869 127),(R (R Z6806 u4 4) u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4441 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),(R Z5203 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2175,(R Z5634 u112 112),Z2175,Z2175⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6912,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z549,Z4688,Z549,Z549⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5317 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5759,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3579,Z7113,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z723 7),(R Z4834 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R Z5410 u90 90),Z1758,Z1758⟩,⟨(R u116 Z2590 116),(R (R Z6724 u4 4) u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3830,Z7495,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4272 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z4989,Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z5560,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R (R Z6831 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4492 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),Z5233,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z5663 u100 100),Z2212,Z2212⟩,⟨Z3385,Z6961,Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4749 u76 76),Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5340 u90 90) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R Z5798 u112 112),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,Z7192,Z3645,Z3645⟩⟩,⟨⟨Z798,(R Z4862 u76 76),Z798,Z798⟩,⟨(R Z1813 u100 100),(R Z5445 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2645 116),(R (R Z6743 u4 4) u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3875,Z7530,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z266,Z4316,Z266,Z266⟩,⟨Z1103,Z5016,Z1103,Z1103⟩,⟨Z2052,(R (R Z5591 u100 100) u112 112),Z2052,Z2052⟩,⟨Z3018,(R (R (R Z6852 u4 4) u68 68) u95 95),Z3018,Z3018⟩⟩,⟨⟨Z436,Z4560,Z436,Z436⟩,⟨Z1365,(R Z5256 u100 100),Z1365,Z1365⟩,⟨Z2240,(R Z5685 u100 100),Z2240,Z2240⟩,⟨Z3445,Z7037,Z3445,Z3445⟩⟩,⟨⟨Z651,(R (R Z4790 u76 76) u90 90),Z651,Z651⟩,⟨(R u1 Z1666 1),(R (R Z5358 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2444 127),(R Z5839 u112 112),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3691,(R Z7262 u95 95),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4885 u76 76) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5469,Z1902,Z1902⟩,⟨Z2757,(R (R Z6760 u4 4) u68 68),Z2757,Z2757⟩,⟨(R Z4006 u76 76),Z7605,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,Z7798,(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4943 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1952,Z5512,Z1952,Z1952⟩,⟨Z2837,(R (R Z6789 u4 4) u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z317 7),Z4380,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5047,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R Z5618 u112 112),Z2131,Z2131⟩,⟨(R u116 Z3117 116),Z6887,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z509,Z4642,Z509,Z509⟩,⟨(R u20 Z1403 20),(R Z5292 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2260,Z5730,Z2260,Z2260⟩,⟨Z3531,Z7082,Z3531,Z3531⟩⟩,⟨⟨(R Z701 u94 94),(R Z4820 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1726,(R Z5388 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z6386,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3783,Z7401,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4224,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 (R Z993 u4 4) 20) u52 52),Z4966,(R (R u20 (R Z993 u4 4) 20) u52 52),(R (R u20 (R Z993 u4 4) 20) u52 52)⟩,⟨Z1974,(R Z5535 u112 112),Z1974,Z1974⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6810 u4 4) u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z334,Z4456,Z334,Z334⟩,⟨(R u120 Z1228 120),(R Z5210 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2185,Z5641,Z2185,Z2185⟩,⟨Z3321,Z6922,Z3321,Z3321⟩⟩,⟨⟨Z556,(R Z4734 u76 76),Z556,Z556⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5321 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2323,(R Z5768 u112 112),Z2323,Z2323⟩,⟨Z3594,Z7124,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1762 u100 100),Z5429,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2602 116),(R (R Z6731 u4 4) u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3840,(R Z7503 u95 95),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R Z4994 u100 100),Z1072,Z1072⟩,⟨(R u71 Z2016 71),(R Z5567 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R (R Z6835 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4516,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u58 58),Z5238,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2219,(R Z5667 u100 100),Z2219,Z2219⟩,⟨Z3413,Z6974,Z3413,Z3413⟩⟩,⟨⟨Z626,(R Z4774 u76 76),Z626,Z626⟩,⟨(R Z1578 u63 63),(R Z5344 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2394 126),Z5809,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3656,Z7202,Z3656,Z3656⟩⟩,⟨⟨(R Z808 u112 112),(R Z4868 u76 76),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1817,(R Z5449 u100 100),Z1817,Z1817⟩,⟨Z2665,(R (R Z6748 u4 4) u68 68),Z2665,Z2665⟩,⟨Z3942,Z7552,Z3942,Z3942⟩⟩⟩,⟨⟨⟨Z270,Z4328,Z270,Z270⟩,⟨Z1114,(R Z5022 u112 112),Z1114,Z1114⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5596 u100 100),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z3032 57),(R (R Z6858 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,Z4570,Z453,Z453⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2244,(R (R Z5691 u100 100) u112 112),Z2244,Z2244⟩,⟨Z3456,(R Z7044 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z657,(R (R Z4794 u76 76) u90 90),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5365 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,(R Z5848 u112 112),Z2461,Z2461⟩,⟨Z3712,Z7295,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z856 65),(R Z4892 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z5475,Z1914,Z1914⟩,⟨(R Z2766 u125 125),(R (R Z6766 u4 4) u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨(R Z4014 u76 76),Z7618,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4094 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z926 20),(R Z4947 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1957,Z5516,Z1957,Z1957⟩,⟨(R u127 (R u120 Z2853 120) 127),(R (R Z6795 u4 4) u68 68),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4395 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5194 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5623,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6895,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z535,(R Z4654 u112 112),Z535,Z535⟩,⟨Z1407,Z5298,Z1407,Z1407⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z5736 u112 112),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3563,Z7087,Z3563,Z3563⟩⟩,⟨⟨Z705,(R (R Z4826 u76 76) u100 100),Z705,Z705⟩,⟨Z1732,(R Z5395 u90 90),Z1732,Z1732⟩,⟨Z2556,(R (R Z6715 u4 4) u68 68),Z2556,Z2556⟩,⟨Z3789,Z7446,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z4979 u100 100),Z1025,Z1025⟩,⟨(R u7 Z1981 7),(R Z5544 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2920 120),(R (R Z6814 u4 4) u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4474 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5220,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z5653 u100 100),Z2189,Z2189⟩,⟨Z3339,Z6934,Z3339,Z3339⟩⟩,⟨⟨Z565,(R (R Z4739 u76 76) u100 100),Z565,Z565⟩,⟨Z1461,(R Z5327 u90 90),Z1461,Z1461⟩,⟨Z2334,Z5777,Z2334,Z2334⟩,⟨Z3610,Z7147,Z3610,Z3610⟩⟩,⟨⟨Z758,(R Z4849 u76 76),Z758,Z758⟩,⟨Z1767,Z5434,Z1767,Z1767⟩,⟨(R Z2634 u52 52),(R (R Z6735 u4 4) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3859,Z7512,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4288 u90 90) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z4998 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5573,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R (R Z6842 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4528 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z5243,Z1346,Z1346⟩,⟨Z2223,(R (R Z5673 u100 100) u112 112),Z2223,Z2223⟩,⟨Z3425,Z6988,Z3425,Z3425⟩⟩,⟨⟨Z632,(R Z4779 u76 76),Z632,Z632⟩,⟨(R u64 Z1616 64),(R Z5348 u90 90),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2403,(R Z5819 u112 112),Z2403,Z2403⟩,⟨Z3665,Z7208,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z814 1),(R Z4872 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z5455,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6752 u4 4) u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨(R Z3984 u76 76),Z7578,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z288,Z4336,Z288,Z288⟩,⟨(R Z1124 u94 94),Z5027,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2093 57),Z5602,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),(R (R Z6863 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z461,Z4584,Z461,Z461⟩,⟨(R Z1390 u95 95),Z5271,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2248,(R Z5698 u100 100),Z2248,Z2248⟩,⟨Z3508,Z7055,Z3508,Z3508⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4800 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5369 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2471 64),(R (R Z5958 u4 4) u68 68),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3719,Z7308,Z3719,Z3719⟩⟩,⟨⟨(R u20 Z875 20),(R Z4921 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1922,Z5482,Z1922,Z1922⟩,⟨(R Z2771 u125 125),(R (R Z6772 u4 4) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R (R Z4024 u76 76) u112 112),Z7649,(R (R Z4024 u76 76) u112 112),(R (R Z4024 u76 76) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4042 u76 76),Z7718,(R u1 Z14 1)⟩,⟨Z897,Z4931,Z897,Z897⟩,⟨Z1931,(R Z5492 u112 112),Z1931,Z1931⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6782 u4 4) u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z294,Z4348,Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5036 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5609,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z6871 u4 4) u68 68),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z488 u76 76),Z4604,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u20 Z1396 20),Z5279,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2253,Z5715,Z2253,Z2253⟩,⟨Z3519,Z7069,Z3519,Z3519⟩⟩,⟨⟨Z683,(R Z4805 u76 76),Z683,Z683⟩,⟨Z1706,(R Z5377 u90 90),Z1706,Z1706⟩,⟨(R u57 Z2509 57),(R (R Z6006 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z7333,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4192 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),Z4955,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1965,(R Z5523 u100 100),Z1965,Z1965⟩,⟨(R u127 (R u120 Z2860 120) 127),(R (R Z6800 u4 4) u68 68),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4416,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),(R Z5199 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2166,Z5630,Z2166,Z2166⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z6905,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),Z4674,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u20 Z1412 20),(R Z5314 u90 90),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2295,(R Z5754 u112 112),Z2295,Z2295⟩,⟨Z3570,Z7103,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4831 u76 76) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,(R Z5404 u90 90),Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6721 u4 4) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3809,Z7489,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4256 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z4985,Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z5555,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R (R Z6823 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4484 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z5227,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z5658 u100 100),Z2207,Z2207⟩,⟨Z3378,Z6951,Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4745 u76 76),Z599,Z599⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5335 u90 90),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R Z2346 u125 125),Z5794,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3633,Z7176,Z3633,Z3633⟩⟩,⟨⟨Z779,(R Z4859 u76 76),Z779,Z779⟩,⟨Z1787,Z5441,Z1787,Z1787⟩,⟨(R u116 Z2642 116),(R (R Z6740 u4 4) u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3864,Z7524,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z261,(R Z4306 u90 90),Z261,Z261⟩,⟨(R (R Z1098 u30 30) u54 54),Z5013,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2041,(R Z5588 u100 100),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6849 u4 4) u68 68) u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R (R Z5251 u100 100) u112 112),Z1361,Z1361⟩,⟨Z2237,(R Z5681 u100 100),Z2237,Z2237⟩,⟨Z3439,(R Z7003 u95 95),Z3439,Z3439⟩⟩,⟨⟨Z647,(R (R (R Z4787 u76 76) u90 90) u100 100),Z647,Z647⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5355 u90 90) u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2440,Z5830,Z2440,Z2440⟩,⟨Z3679,Z7232,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z843 65),(R Z4881 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5465,Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6757 u4 4) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3996 u76 76),Z7592,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,Z7743,(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z4939 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5504,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R (R Z6786 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z298,Z4364,Z298,Z298⟩,⟨(R u7 Z1148 7),Z5042,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z5613,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R (R Z6877 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4628,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1400,Z5286,Z1400,Z1400⟩,⟨Z2257,(R Z5725 u112 112),Z2257,Z2257⟩,⟨Z3527,Z7074,Z3527,Z3527⟩⟩,⟨⟨Z693,(R Z4817 u76 76),Z693,Z693⟩,⟨Z1720,(R (R Z5383 u90 90) u112 112),Z1720,Z1720⟩,⟨(R u121 Z2538 121),Z6154,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3778,Z7359,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4212,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z975 20),(R Z4959 u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1971,(R Z5527 u100 100),Z1971,Z1971⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6807 u4 4) u68 68),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4443 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R Z5204 u90 90),Z1222,Z1222⟩,⟨Z2177,(R Z5636 u112 112),Z2177,Z2177⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6918,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z550,Z4704,Z550,Z550⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5318 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5761 u112 112),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3589,Z7120,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R Z4836 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1759 u100 100),(R Z5413 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2596,(R (R Z6725 u4 4) u68 68),Z2596,Z2596⟩,⟨Z3833,Z7496,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R Z4991 u100 100),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z5561,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6832 u4 4) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4494 u100 100),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1282 u90 90),(R Z5235 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2213,(R Z5664 u100 100),Z2213,Z2213⟩,⟨Z3386,Z6963,Z3386,Z3386⟩⟩,⟨⟨Z620,(R (R Z4768 u76 76) u90 90),Z620,Z620⟩,⟨Z1554,(R Z5341 u90 90),Z1554,Z1554⟩,⟨(R u126 Z2384 126),(R Z5800 u112 112),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,Z7195,Z3647,Z3647⟩⟩,⟨⟨(R Z805 u76 76),(R Z4863 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1814 u100 100),(R Z5446 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2646 116),(R (R Z6744 u4 4) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3881,Z7540,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z267,(R Z4322 u100 100),Z267,Z267⟩,⟨Z1105,Z5017,Z1105,Z1105⟩,⟨(R Z2055 u56 56),(R Z5592 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),(R (R (R Z6853 u4 4) u68 68) u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4562 u112 112),Z440,Z440⟩,⟨Z1369,(R Z5261 u112 112),Z1369,Z1369⟩,⟨Z2241,(R (R Z5687 u100 100) u112 112),Z2241,Z2241⟩,⟨Z3446,Z7038,Z3446,Z3446⟩⟩,⟨⟨Z652,(R (R Z4791 u76 76) u90 90),Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5359 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2446 127),(R Z5841 u112 112),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3707,Z7267,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4887 u76 76) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5471,Z1905,Z1905⟩,⟨Z2758,(R (R Z6761 u4 4) u68 68),Z2758,Z2758⟩,⟨(R Z4008 u76 76),Z7606,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,Z7823,(R u65 Z23 65)⟩,⟨Z917,(R Z4944 u90 90),Z917,Z917⟩,⟨Z1954,Z5513,Z1954,Z1954⟩,⟨Z2838,(R (R Z6792 u4 4) u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),Z4384,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5049,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5619,Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z6889,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z514,Z4644,Z514,Z514⟩,⟨Z1404,(R Z5293 u112 112),Z1404,Z1404⟩,⟨Z2261,(R Z5732 u112 112),Z2261,Z2261⟩,⟨Z3534,Z7083,Z3534,Z3534⟩⟩,⟨⟨(R Z702 u94 94),(R Z4821 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1727,(R (R Z5390 u90 90) u112 112),Z1727,Z1727⟩,⟨(R u121 Z2548 121),Z6478,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,Z7417,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4226 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u52 52),(R Z4967 u100 100),(R (R u20 (R Z994 u4 4) 20) u52 52),(R (R u20 (R Z994 u4 4) 20) u52 52)⟩,⟨Z1975,Z5540,Z1975,Z1975⟩,⟨(R u120 Z2914 120),(R (R Z6811 u4 4) u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4464,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5211,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,Z5643,Z2186,Z2186⟩,⟨Z3323,Z6924,Z3323,Z3323⟩⟩,⟨⟨Z558,(R (R Z4735 u76 76) u90 90),Z558,Z558⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5322 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2325,(R Z5769 u112 112),Z2325,Z2325⟩,⟨Z3595,Z7133,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4843 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R Z5431 u100 100),Z1763,Z1763⟩,⟨Z2611,(R (R Z6732 u4 4) u68 68),Z2611,Z2611⟩,⟨Z3841,Z7504,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4285 u90 90) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,(R (R Z4995 u100 100) u112 112),Z1073,Z1073⟩,⟨(R u71 Z2018 71),(R Z5568 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R (R (R Z6839 u4 4) u68 68) u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4520,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5239,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2220,(R Z5668 u100 100),Z2220,Z2220⟩,⟨Z3417,Z6976,Z3417,Z3417⟩⟩,⟨⟨Z628,(R Z4776 u76 76),Z628,Z628⟩,⟨(R Z1579 u63 63),(R (R Z5345 u90 90) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2396 u112 112),Z5812,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3658,Z7203,Z3658,Z3658⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4869 u76 76) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1819,(R Z5450 u100 100),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6749 u4 4) u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨(R Z3947 u112 112),Z7568,(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨Z285,Z4330,Z285,Z285⟩,⟨Z1118,Z5023,Z1118,Z1118⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R (R Z6859 u4 4) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,Z4572,Z456,Z456⟩,⟨Z1377,Z5268,Z1377,Z1377⟩,⟨Z2245,(R Z5693 u100 100),Z2245,Z2245⟩,⟨Z3470,Z7049,Z3470,Z3470⟩⟩,⟨⟨Z663,(R (R Z4795 u76 76) u90 90),Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5366 u90 90) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2462 64),Z5855,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3713,Z7297,Z3713,Z3713⟩⟩,⟨⟨Z859,(R Z4894 u76 76),Z859,Z859⟩,⟨Z1919,Z5476,Z1919,Z1919⟩,⟨(R Z2767 u125 125),(R (R Z6769 u4 4) u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨(R Z4016 u76 76),Z7637,(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4096 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z4948 u90 90),Z935,Z935⟩,⟨Z1959,Z5517,Z1959,Z1959⟩,⟨(R u120 Z2854 120),(R (R Z6796 u4 4) u68 68),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4396 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5195 u90 90),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5625 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 Z3254 127),Z6896,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z538,(R Z4658 u112 112),Z538,Z538⟩,⟨(R u20 Z1408 20),Z5301,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5738,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3564,Z7089,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R Z4827 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R (R Z5397 u90 90) u112 112),Z1734,Z1734⟩,⟨Z2560,(R (R Z6716 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3801,Z7449,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z4981,Z1028,Z1028⟩,⟨(R u7 Z1984 7),Z5549,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z6818 u4 4) u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4475 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),Z5222,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2194,(R Z5654 u100 100),Z2194,Z2194⟩,⟨Z3341,Z6936,Z3341,Z3341⟩⟩,⟨⟨(R Z567 u4 4),(R Z4741 u76 76),(R Z567 u4 4),(R Z567 u4 4)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5328 u90 90) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z5781,Z2336,Z2336⟩,⟨Z3611,Z7158,Z3611,Z3611⟩⟩,⟨⟨Z770,(R (R Z4852 u76 76) u112 112),Z770,Z770⟩,⟨Z1768,Z5435,Z1768,Z1768⟩,⟨(R Z2635 u52 52),(R (R Z6736 u4 4) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3860,Z7515,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z5000 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z5575,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R (R Z6843 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4532,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,Z5245,Z1347,Z1347⟩,⟨Z2228,(R Z5674 u100 100),Z2228,Z2228⟩,⟨Z3427,Z6993,Z3427,Z3427⟩⟩,⟨⟨Z635,(R Z4782 u76 76),Z635,Z635⟩,⟨Z1623,(R Z5350 u90 90),Z1623,Z1623⟩,⟨Z2406,(R Z5821 u112 112),Z2406,Z2406⟩,⟨Z3672,Z7215,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z817 1),(R Z4874 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u52 52),(R Z5457 u112 112),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z6753 u4 4) u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7582,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z289,Z4340,Z289,Z289⟩,⟨(R Z1126 u94 94),(R Z5029 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z5603,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R (R Z6864 u4 4) u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z462,Z4592,Z462,Z462⟩,⟨(R Z1392 u95 95),Z5272,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2249,(R Z5700 u100 100),Z2249,Z2249⟩,⟨Z3509,Z7056,Z3509,Z3509⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4801 u76 76) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5371 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R (R Z5962 u4 4) u68 68),Z2472,Z2472⟩,⟨Z3733,Z7309,Z3733,Z3733⟩⟩,⟨⟨(R u20 Z877 20),Z4922,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1923,Z5486,Z1923,Z1923⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z6773 u4 4) u68 68),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨(R Z4026 u76 76),(R Z7654 u95 95),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32373 ok32373)
