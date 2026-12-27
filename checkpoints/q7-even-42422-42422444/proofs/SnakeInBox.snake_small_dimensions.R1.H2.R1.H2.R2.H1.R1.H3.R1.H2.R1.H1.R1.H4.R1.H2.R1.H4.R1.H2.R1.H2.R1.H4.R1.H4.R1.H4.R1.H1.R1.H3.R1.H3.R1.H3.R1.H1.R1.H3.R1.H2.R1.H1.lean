import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s40415 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 7231790286609372577804) (lf 90117)) (node (lf 125905692565637) (lf 918820090991345692) (lf 7453367402570055188518) (lf 125905692565637)) (node (lf 13624729795) (lf 126450951569472) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 1130500274499485732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42333143932933) (lf 85769020735499) (lf 909804097522712588) (lf 42333143932933)) (node (lf 26941055131661) (lf 8412634126500250615852) (lf 891817186803892286) (lf 26941055131661)) (node (lf 112163810721930) (lf 9150621006130030886998) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007219) (lf 1103489673193881656) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 1116994971498381370) (lf 972874282441244694) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 98964503085108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002017000365523092) (lf 138003608223752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 925761) (lf 909804095508938760) (lf 925761) (lf 925761))) (node (node (lf 121506572181645) (lf 1117010364661170262) (lf 8191183119025716002848) (lf 121506572181645)) (node (lf 8120639541) (lf 918836585679126586) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451407) (lf 138000520839190) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 765703198936973320) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138823) (lf 3408231) (lf 7453178237092054122508) (lf 1138823)) (node (lf 127005875298467) (lf 9150539909450900865052) (lf 7010555475006696325162) (lf 127005875298467)) (node (lf 125907840311429) (lf 116556688949320) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 1130534359360454692) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139275) (lf 94565113888779) (lf 6789122476433113088020) (lf 139275)) (node (lf 130303739125901) (lf 9150620983040286703660) (lf 8191264204709729747014) (lf 130303739125901)) (node (lf 130305886871693) (lf 9150621013826612281444) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523817079) (lf 134702925938750) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279781031942) (lf 126452897726528) (lf 118754235842582) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 100060390490166) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962176198) (lf 1103475376589717516) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211529) (lf 81370839941128) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 125352782102539) (lf 747687705076613156) (lf 6375596055)) (node (lf 105015911211163) (lf 102263037968442) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777825) (lf 1103469879971020826) (lf 1777825) (lf 1777825)) (node (lf 3359031) (lf 93465468026888) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3424627) (lf 7453223273088327909388) (lf 1409392645)) (node (lf 7046750217) (lf 810742495222071340) (lf 7969876242132420296752) (lf 7046750217)) (node (lf 98531217821735768226848774) (lf 131949851967560) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574799) (lf 134701315325990) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433759) (lf 98963160465419) (lf 7969822183543728963604) (lf 1433759)) (node (lf 3288719399) (lf 98960878862388) (lf 3288719399) (lf 3288719399)) (node (lf 1679505) (lf 1117024657439916144) (lf 1679505) (lf 1679505)) (node (lf 1117028512710705334) (lf 1130522267014070342) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85232590831888008332066826) (lf 7114129419) (lf 7453232287984164061210) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 9150548930943806783542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777879) (lf 1103512759985618956) (lf 1777879) (lf 1777879)) (node (lf 3195157) (lf 720660604922314760) (lf 3195157) (lf 3195157))) (node (node (lf 10805829789) (lf 1117024658312331376) (lf 7453367401470543560740) (lf 10805829789)) (node (lf 69823350956091) (lf 1026932871938015296) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134550210374361710628) (lf 1103500666297057306) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211591) (lf 891817184522125320) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 116557292929035) (lf 7969786150348663422988) (lf 581639)) (node (lf 58827831894059) (lf 918828887084367916) (lf 7453376419664914595896) (lf 58827831894059)) (node (lf 57730333745161) (lf 1117004866230616140) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 1130534359763107882) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 102258876825611) (lf 747682203089190934) (lf 1543675923)) (node (lf 12819226791) (lf 9150503893848021368884) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 138000118136840) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 1130534362850115672) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 981901276059746388) (lf 909811794104107034) (lf 15944730714125)) (node (lf 135802505322663) (lf 963872580610555962) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 1103489670777962516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 882793492458504200) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 810733701947621404) (lf 7305703377987562766374) (lf 12013854883)) (node (lf 860289795624386718) (lf 1035945568885194816) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214755541699262988326) (lf 1130507970812559392) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440973) (lf 972888576092618760) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548871) (lf 3244383) (lf 666609717644263436) (lf 548871)) (node (lf 1026915284114751620) (lf 1026906483658850332) (lf 7453376409769309945894) (lf 1026915284114751620)) (node (lf 15235375299) (lf 131948912394304) (lf 15235375299) (lf 15235375299)) (node (lf 7047274569) (lf 1130507971080994852) (lf 7047274569) (lf 7047274569))) (node (node (lf 81000834017446539126980612) (lf 1116978478555529244) (lf 81370839957524) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 954857687458938924) (lf 972881980096708670) (lf 1351106279510458404)) (node (lf 1679437) (lf 1117010363788755030) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 1130514569493037112) (lf 2023603) (lf 2023603))) (node (node (lf 14295474325) (lf 9060286528) (lf 101162049536022) (lf 14295474325)) (node (lf 3691421747) (lf 837769590544482358) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 138004682096648) (lf 52232775721031) (lf 52232775721031)) (node (lf 3219847) (lf 81365337014280) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939724) (lf 1035947770391609434) (lf 7969876233336327274528) (lf 8117414157133615939724)) (node (lf 16711622839) (lf 954865384040333370) (lf 16711622839) (lf 16711622839)) (node (lf 12913288357382309134366) (lf 138001460477974) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440941) (lf 882796790993436680) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3441003) (lf 6125039685380314759180) (lf 1204363)) (node (lf 1035927981061849222) (lf 9150566931048665137180) (lf 891806191687614506) (lf 1035927981061849222)) (node (lf 1026932878448541828) (lf 1117012562409111624) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177957) (lf 1130504672680280102) (lf 16175177957) (lf 16175177957))) (node (node (lf 647179) (lf 837768490630152203) (lf 7453205263087864905748) (lf 647179)) (node (lf 103915728511117) (lf 9150666019036560490540) (lf 972886378143219782) (lf 103915728511117)) (node (lf 14832738445) (lf 125352782151780) (lf 14832738445) (lf 14832738445)) (node (lf 8523800679) (lf 1130512371275055172) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139169) (lf 9329000512) (lf 6789122479731647971354) (lf 14564139169)) (node (lf 1387139475112869908) (lf 981884780365217846) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108007568553951430) (lf 1103486371706159116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178765) (lf 90162369576968) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 7010555471708161441828) (lf 14966595743)) (node (lf 9224218816401005428890) (lf 116553870278720) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181475939) (lf 1103473178505953306) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 891809487940616200) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 6789149493632830849036) (lf 4630683653)) (node (lf 3825508361) (lf 9150395803058917769260) (lf 7969903263730184568880) (lf 3825508361)) (node (lf 126457193447558) (lf 9150548943038434689100) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438324271) (lf 1130500274902138922) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2214731789) (lf 98964502642699) (lf 855765300040679444) (lf 2214731789)) (node (lf 4228243499) (lf 981883680853590068) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 137998641561608) (lf 1728595) (lf 1728595)) (node (lf 13872496543862660726840) (lf 1103512763877933126) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 102815008792731) (lf 8456306699) (lf 7969759136447480545306) (lf 102815008792731)) (node (lf 34638441930791) (lf 9150566945342316298294) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885013) (lf 1103466581033435156) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 855768595756695560) (lf 3227927) (lf 3227927))) (node (node (lf 1319057) (lf 136348502573176) (lf 891802893152731172) (lf 1319057)) (node (lf 69823216672799) (lf 1117004865827602496) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307497435301) (lf 137999044902938) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 104460584468488) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 810733704162213916) (lf 828739304229896204) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 1026915279751872556) (lf 8781541992974418231352) (lf 90068884532267570048622602)) (node (lf 50033081294923) (lf 981901275455766612) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177905) (lf 1130511270421233712) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013707411) (lf 954865384644313146) (lf 972865486348091414) (lf 12013707411)) (node (lf 4362477615) (lf 9150539922645040398388) (lf 4362477615) (lf 4362477615)) (node (lf 1531272257522516036) (lf 138001057775624) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1810621) (lf 134706147213416) (lf 1810621) (lf 1810621))) (node (node (lf 1279038238836817932) (lf 116555346771979) (lf 738678306798600224) (lf 1279038238836817932)) (node (lf 1107986675685277862) (lf 102261695447098) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224362949183415074970) (lf 1130525562193559572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 999887084514967560) (lf 3244321) (lf 3244321))) (node (node (lf 8338730055520019054755) (lf 819740898383806492) (lf 7010591501604692099110) (lf 8338730055520019054755)) (node (lf 4362592289) (lf 117656200593472) (lf 4362592289) (lf 4362592289)) (node (lf 127008828350631) (lf 1103492970118201376) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375445) (lf 118754235842568) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 6051225687487578062860) (lf 548883)) (node (lf 1368103) (lf 1116978477548437532) (lf 7969903258232626429990) (lf 1368103)) (node (lf 55530505183301) (lf 131949851967552) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032805) (lf 1130512369127571492) (lf 8121032805) (lf 8121032805))) (node (node (lf 112710479126669) (lf 94562295316491) (lf 7010456383720266088468) (lf 112710479126669)) (node (lf 97318390292645) (lf 963864886713696300) (lf 8191246189211708604484) (lf 97318390292645)) (node (lf 1495237412451287052) (lf 9150621008329054142554) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 138001058168888) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626117) (lf 116553870213127) (lf 104460584468502) (lf 99516339626117)) (node (lf 12282405043) (lf 7896044233139708969014) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 137998104707084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 792714901499052040) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 1117012563684425818) (lf 7969903254934091546656) (lf 2214846491)) (node (lf 34638576050203) (lf 981886980462428218) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038111) (lf 138002265882646) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 91266444738568) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3162479) (lf 7305631306099873546252) (lf 1597587)) (node (lf 3825524773) (lf 1035913683316555804) (lf 972870984980430890) (lf 3825524773)) (node (lf 1630279) (lf 1080989262411497544) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1103490771497566246) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 98960878764043) (lf 7453223277486374420500) (lf 1187979)) (node (lf 6936768500368374268044) (lf 7527091336166825705524) (lf 8191327257303536304202) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1117019159479009382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 1130522266879852612) (lf 7986798647) (lf 7986798647))) (node (node (lf 14497022112) (lf 136348770959424) (lf 7453205266386399789082) (lf 14497022112)) (node (lf 103915996995749) (lf 1080963973643763766) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882121) (lf 1130512367516958732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 101158828032008) (lf 3293453) (lf 3293453))) (node (node (lf 999903581619609754) (lf 131948912394251) (lf 7969786163542802956324) (lf 999903581619609754)) (node (lf 12685107357) (lf 126450682888256) (lf 12685107357) (lf 12685107357)) (node (lf 15369789603) (lf 1103483074110750746) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 855785088431357960) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 7969741114352389636108) (lf 13221601413)) (node (lf 7046897713) (lf 8412535047308448284716) (lf 1071953475720249392) (lf 7046897713)) (node (lf 57729259987013) (lf 1026932872340865100) (lf 57729259987013) (lf 57729259987013)) (node (lf 110621361578709332299202606) (lf 1130511270018580522) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288604689) (lf 954863182198259723) (lf 882786897804951572) (lf 3288604689)) (node (lf 7449600047) (lf 1080962874132135988) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 137999044263944) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521802424) (lf 1130525565817438282) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6862900449933387776138) (lf 1026932871938015243) (lf 828747000811290650) (lf 6862900449933387776138)) (node (lf 34638307581975) (lf 1035927978309894198) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1130493676355878932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 972862187813158920) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 774704902110019612) (lf 972867686445547556) (lf 2886000675)) (node (lf 96114251522628260181950494) (lf 1026937269984591936) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003074083391570215076) (lf 1103473178908606496) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 972885277557686280) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 85771235622940) (lf 855760901994168332) (lf 352267)) (node (lf 102815948431523) (lf 1116987273641459756) (lf 8191327247407931654200) (lf 102815948431523)) (node (lf 58829979623499) (lf 1035944470984310868) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 1103500667773452336) (lf 811091) (lf 811091))) (node (node (lf 945853788618653843) (lf 963872580610506763) (lf 909817289648668694) (lf 945853788618653843)) (node (lf 4362477585) (lf 963869284760207412) (lf 4362477585) (lf 4362477585)) (node (lf 119311307530437) (lf 138001863180296) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523604031) (lf 693631310173929480) (lf 8523604031) (lf 8523604031))) (node (node (lf 103914654638235) (lf 116557293273172) (lf 7305658338692754096160) (lf 103914654638235)) (node (lf 35737953558581) (lf 954865381221662778) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810645) (lf 137999044263958) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 792723697592205320) (lf 3260711) (lf 3260711))) (node (node (lf 6778363941) (lf 819740902544556060) (lf 7969822193439333613606) (lf 6778363941)) (node (lf 1597507) (lf 1080983764853276736) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846534) (lf 134700912672800) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490133) (lf 5682263784414951669772) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 6789095450437302304780) (lf 1138821)) (node (lf 30239724199971) (lf 1116978477548503068) (lf 8191327237512327004198) (lf 30239724199971)) (node (lf 125907840311491) (lf 112158642372680) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584161865) (lf 1130525563267301412) (lf 7584161865) (lf 7584161865))) (node (node (lf 7526974222789667537028) (lf 1026915279751708683) (lf 7969687075554907602964) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 981879285223211052) (lf 972885278631592004) (lf 103915460059301)) (node (lf 15906480331) (lf 1080983765792981082) (lf 15906480331) (lf 15906480331)) (node (lf 2040053) (lf 1130514569895690302) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 119852807749643) (lf 108858631045142) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 837769593363054646) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 1130491476795719692) (lf 135804250415303) (lf 135804250415303)) (node (lf 3514795) (lf 891794094777597960) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 1035953267949748324) (lf 6789149506826970382372) (lf 2080595991)) (node (lf 1414162721943142426) (lf 1035930175990972474) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967054497) (lf 16442523670) (lf 14967054497) (lf 14967054497)) (node (lf 3424565) (lf 891806189405683720) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3342703) (lf 6493992581253686394892) (lf 872488965)) (node (lf 3288653833) (lf 9150666010240467468316) (lf 828759095439196208) (lf 3288653833)) (node (lf 56630687899719) (lf 126452293746760) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 1103500667102363686) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 981883684142137396) (lf 7453232284685629177876) (lf 1302667)) (node (lf 8707709974640019669132) (lf 819754096684089396) (lf 999917871512141912) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1117019159881777254) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 1103512763743715396) (lf 16712130743) (lf 16712130743))) (node (node (lf 50029725442067) (lf 112159246352456) (lf 6272640667264605274138) (lf 50029725442067)) (node (lf 101716973625493) (lf 100064014434358) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384981) (lf 1103503963892465676) (lf 14564384981) (lf 14564384981)) (node (lf 3260687) (lf 111055640641544) (lf 3260687) (lf 3260687))) (node (node (lf 1297054836638056464) (lf 8456585227) (lf 828752498369429540) (lf 1297054836638056464)) (node (lf 851282596235411612) (lf 8456306752) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 57731139264581) (lf 1130511268944838682) (lf 57731139264581) (lf 57731139264581)) (node (lf 3350935) (lf 972878680487821320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3359103) (lf 7453250294686092181516) (lf 1105927)) (node (lf 10920940896786177097736) (lf 8043618180232095678508) (lf 7305793459875714990136) (lf 10920940896786177097736)) (node (lf 57729259986953) (lf 1117004865827848268) (lf 57729259986953) (lf 57729259986953)) (node (lf 16108085422) (lf 1130522265135022122) (lf 16108085422) (lf 16108085422))) (node (node (lf 11879587985) (lf 100064887128118) (lf 909808495569223700) (lf 11879587985)) (node (lf 16040468655) (lf 1026919677798449204) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 137999715434504) (lf 14698602707) (lf 14698602707)) (node (lf 2056429) (lf 1130534361910591562) (lf 2056429) (lf 2056429))) (node (node (lf 8043618172539877081226) (lf 1117004866834595916) (lf 882790196339834906) (lf 8043618172539877081226)) (node (lf 105015777091763) (lf 1116992771602710582) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287405265141786) (lf 1130496974890811412) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 747685501624123400) (lf 3293467) (lf 3293467))) (node (node (lf 11476967587) (lf 9150359765465805717532) (lf 7453250308979743342630) (lf 11476967587)) (node (lf 105015844192430) (lf 1117009263874179136) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029942616103) (lf 1130500274231050272) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 972886377069330440) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1400971) (lf 963856091224653852) (lf 7969885229540465754124) (lf 1400971)) (node (lf 837764100167843978) (lf 963864884029227052) (lf 7305793463174249873470) (lf 837764100167843978)) (node (lf 99740291179273090748661770) (lf 1117009264277127252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 138000521297968) (lf 2023669) (lf 2023669))) (node (node (lf 10182981046450943836164) (lf 1035930178205564986) (lf 891803990382395414) (lf 10182981046450943836164)) (node (lf 132503030833297) (lf 1026919679543509044) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330671253) (lf 138002265882632) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040497) (lf 792710503452475400) (lf 1040497) (lf 1040497))) (node (node (lf 88521223348365) (lf 1035945568885194763) (lf 7453250305681208459296) (lf 88521223348365)) (node (lf 66524816023607) (lf 1080966172667084858) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832803997) (lf 137999715434518) (lf 14832803997) (lf 14832803997)) (node (lf 3522857) (lf 891802890870751240) (lf 3522857) (lf 3522857))) (node (node (lf 125905692565667) (lf 837755299711893532) (lf 7305766428382346068006) (lf 125905692565667)) (node (lf 13356277955) (lf 125351439925312) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 1103473179177041956) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277145) (lf 6272559594774731063308) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7305577262904345001996) (lf 155653)) (node (lf 125906229436549) (lf 954848888547180572) (lf 7969876236634862157862) (lf 125906229436549)) (node (lf 14161600707) (lf 1080990361923141696) (lf 14161600707) (lf 14161600707)) (node (lf 7047274597) (lf 1103483074781839396) (lf 7047274597) (lf 7047274597))) (node (node (lf 42334217805837) (lf 85771235967004) (lf 8191327223218675843084) (lf 42334217805837)) (node (lf 24741897609229) (lf 8486421102795223040044) (lf 7969903271426765963326) (lf 24741897609229)) (node (lf 119860459298954) (lf 1035945570495938646) (lf 119860459298954) (lf 119860459298954)) (node (lf 2056439) (lf 1103490772705525816) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283283) (lf 102263642112058) (lf 909828284765110294) (lf 117110136283283)) (node (lf 131953275027600) (lf 9150666023434607001652) (lf 131953275027600) (lf 131953275027600)) (node (lf 9003002018649834291348) (lf 16442523656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 972854491231649800) (lf 3162371) (lf 3162371))) (node (node (lf 6936696433977169445004) (lf 117656200593419) (lf 828750299346173984) (lf 6936696433977169445004)) (node (lf 8120705081) (lf 9150503897146556252218) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451359) (lf 134702522892310) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309867) (lf 792724797103849480) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3457383) (lf 7969687071156861091852) (lf 1204359)) (node (lf 127005875364007) (lf 954848891365916700) (lf 7969786166841337839658) (lf 127005875364007)) (node (lf 125908377182341) (lf 1035945568885194824) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 1130496976098770982) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 1080958476085461003) (lf 7010483405318030360596) (lf 253969)) (node (lf 103915728511141) (lf 1035922480751755308) (lf 909835983359918150) (lf 103915728511141)) (node (lf 14832738501) (lf 1035953267077333092) (lf 14832738501) (lf 14832738501)) (node (lf 8121147495) (lf 138001460822078) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458901) (lf 126450682822667) (lf 122052770775062) (lf 12416458901)) (node (lf 6863008549520194945170) (lf 918834384642506806) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568621101266) (lf 1130496974353940492) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3227913) (lf 1071938082556772360) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 125353654730852) (lf 8781397866791225835556) (lf 6375858207)) (node (lf 9224227824150620029098) (lf 1080966173606936634) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122060556402848) (lf 1130491477735243802) (lf 122060556402848) (lf 122060556402848)) (node (lf 3408183) (lf 828759092217905160) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 7969732107153134878732) (lf 2483134469)) (node (lf 3825606693) (lf 810742495758942252) (lf 8191237171017337569328) (lf 3825606693)) (node (lf 98531217821735768159698950) (lf 136347898544200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 137999850209318) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 783713206245867654) (lf 98965375500340) (lf 828743702276407316) (lf 783713206245867654)) (node (lf 4228259887) (lf 918833285130879028) (lf 4228259887) (lf 4228259887)) (node (lf 16174915729) (lf 134699569741832) (lf 16174915729) (lf 16174915729)) (node (lf 2039929) (lf 1130525565549002822) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 131948912115723) (lf 7969741122048971030554) (lf 85232590957989897477251082)) (node (lf 9002857884217955877012) (lf 963870384271835190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885015) (lf 1130534357749841932) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 765696601867108360) (lf 3227925) (lf 3227925))) (node (node (lf 1319071) (lf 131950456062064) (lf 7969876235535350530084) (lf 1319071)) (node (lf 35738356211759) (lf 1035940071326974016) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603336999258325028) (lf 1130522264061280282) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 909831583300042760) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 9329000455) (lf 792710507210866700) (lf 1368199)) (node (lf 58827831861283) (lf 954857684640202796) (lf 7969885253729721565240) (lf 58827831861283)) (node (lf 12101532535098123534404) (lf 9150548947436481200212) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7584210993) (lf 1130504673351368752) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812111379) (lf 102263910039610) (lf 855768595756695574) (lf 1812111379)) (node (lf 16040452263) (lf 918833288486420532) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 134701985955848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007229) (lf 134705073422430) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 981901276328181844) (lf 8191327230915257237530) (lf 18143888187405)) (node (lf 855785096552530086) (lf 981886979388473402) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224371956933029675210) (lf 1130512368053829652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 891800691847462920) (lf 3522845) (lf 3522845))) (node (node (lf 15235080355) (lf 9150395794262824747036) (lf 7453277330577507614758) (lf 15235080355)) (node (lf 35738356228129) (lf 117654858416192) (lf 35738356228129) (lf 35738356228129)) (node (lf 108203214782563847118569510) (lf 1103489671583268896) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3457357) (lf 999910174259494920) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 8781316788803793485836) (lf 155659)) (node (lf 1026919682161262724) (lf 1035913683047809052) (lf 7969885243834116915238) (lf 1026919682161262724)) (node (lf 1613893) (lf 136347495776320) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 1103489671851704356) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017453136398098442) (lf 1116978478823964700) (lf 6051225691885624573972) (lf 81000834017453136398098442)) (node (lf 1351106279510458380) (lf 8412679162496524402732) (lf 1071961172301643838) (lf 1351106279510458380)) (node (lf 42336231399437) (lf 1026940570264436826) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 1103503966845255736) (lf 2056419) (lf 2056419))) (node (node (lf 12147925125) (lf 4832362507) (lf 891817184522125334) (lf 12147925125)) (node (lf 3959857203) (lf 837769591081353270) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 1103463281961631756) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 693635708220506120) (lf 3227907) (lf 3227907))) (node (node (lf 8117414155484147122316) (lf 119853881704459) (lf 882793494874718240) (lf 8117414155484147122316)) (node (lf 16711622837) (lf 8043744288718243676218) (lf 16711622837) (lf 16711622837)) (node (lf 105785658223678075989245982) (lf 134703328296982) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457325) (lf 891803990382395400) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3457387) (lf 6789122472035066576908) (lf 1335435)) (node (lf 1035927981531652230) (lf 981870489130188828) (lf 7969903260431649685546) (lf 1035927981531652230)) (node (lf 1026937276495052932) (lf 119855223881800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177933) (lf 1103486373450989606) (lf 16175177933) (lf 16175177933))) (node (node (lf 647199) (lf 837768496066019380) (lf 720657311219318804) (lf 647199)) (node (lf 130304007577741) (lf 1080958477025542188) (lf 999907975907491910) (lf 130304007577741)) (node (lf 15906480269) (lf 9150666049822886068324) (lf 15906480269) (lf 15906480269)) (node (lf 8523800663) (lf 1103492972534120516) (lf 8523800663) (lf 8523800663))) (node (node (lf 12349341844) (lf 131948912050187) (lf 7010483408616565243930) (lf 12349341844)) (node (lf 1387137825643986964) (lf 1026920777310011446) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 1130507969470382092) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 91262015422472) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 126452897923174) (lf 7231916400593078714404) (lf 12819095707)) (node (lf 9224227823600260169882) (lf 117653516124224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181492323) (lf 1130494776270176282) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 909823886718533640) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 7231871351402665394188) (lf 4630814725)) (node (lf 7046897701) (lf 810742499382820908) (lf 909823888732012592) (lf 7046897701)) (node (lf 126458200121478) (lf 963882478899740748) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826438291535) (lf 1130504672948715562) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473613) (lf 837769595577647158) (lf 7305793440084505690132) (lf 3288473613)) (node (lf 7449468971) (lf 1026919677798383668) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 16441851912) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437720) (lf 1130534361642156102) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 120409073885339) (lf 9329164360) (lf 7969786158045244817434) (lf 120409073885339)) (node (lf 34638441930775) (lf 981884782781349942) (lf 34638441930775) (lf 34638441930775)) (node (lf 2040025) (lf 1130488178797658132) (lf 2040025) (lf 2040025)) (node (lf 3277079) (lf 882790193923571720) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 136347898544139) (lf 7969903257133114802212) (lf 1335331)) (node (lf 96111964126363120197550110) (lf 112158642372672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820260036) (lf 1130534358689366042) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408201) (lf 1071961172301299720) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1138699) (lf 837755296490422283) (lf 7305766414088694906892) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 1035922479140831276) (lf 7969903268128231079992) (lf 90068884532267569981440010)) (node (lf 58829174317131) (lf 9150611997831264501844) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507124990128) (lf 1103490772168654896) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161191059) (lf 954865381221548043) (lf 87967909806102) (lf 14161191059)) (node (lf 4362477613) (lf 954862085505450036) (lf 4362477613) (lf 4362477613)) (node (lf 1531272257522515988) (lf 134702925594632) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1126034063100707004) (lf 138004682096744) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1279039888305586188) (lf 1080980466318344203) (lf 6494001599448057430048) (lf 1279039888305586188)) (node (lf 1107989974287311014) (lf 1080966172667019322) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810651) (lf 134700107366420) (lf 1810651) (lf 1810651)) (node (lf 3277089) (lf 87967909806088) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 8043600157037493141532) (lf 7231952430489609371686) (lf 1351717)) (node (lf 35737953509409) (lf 1026940568519524416) (lf 35737953509409) (lf 35737953509409)) (node (lf 135805726941383) (lf 1130514567882424352) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 122052770775048) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 6125012663782550487052) (lf 548899)) (node (lf 3691307043) (lf 85770363207708) (lf 8191264187117543702566) (lf 3691307043)) (node (lf 55531042054213) (lf 136347898544192) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258185) (lf 1103492970386636836) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293049477) (lf 94567328645164) (lf 7231817312605183361044) (lf 95118293049477)) (node (lf 103915728511147) (lf 8486484153190006341676) (lf 891820485338775620) (lf 103915728511147)) (node (lf 182524098150412) (lf 1035947769519194202) (lf 182524098150412) (lf 182524098150412)) (node (lf 1859763) (lf 1130534360702631992) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 116553870213131) (lf 107759119400982) (lf 117110136348821)) (node (lf 12550840499) (lf 8043618185729653817398) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 1103466580496564236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293443) (lf 828743699054886920) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 119855828156506) (lf 909815092638990368) (lf 2214846487)) (node (lf 1414164371814629418) (lf 9150566947541339553850) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610177982622) (lf 134704670638102) (lf 122610177982622) (lf 122610177982622)) (node (lf 3309873) (lf 1071947978161569800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3244399) (lf 7453205258689818394636) (lf 1597603)) (node (lf 2617548809) (lf 1035913684658733084) (lf 7231952435987167510576) (lf 2617548809)) (node (lf 47833655337027) (lf 1117018059967332424) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906480301) (lf 1130512369261789222) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 918833285130780683) (lf 8191093040436098662420) (lf 1187975)) (node (lf 8707709976289488486564) (lf 8043600170231632674868) (lf 972888577166475338) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 126452293779558) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 1103503967650562116) (lf 7986667575) (lf 7986667575))) (node (node (lf 118759605141652) (lf 9060728896) (lf 7969714100451206758426) (lf 118759605141652)) (node (lf 99517816152213) (lf 1116992771199598646) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 1103492968776024076) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 104457765568520) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 136347495776267) (lf 792723701350400036) (lf 1318945)) (node (lf 12685058221) (lf 7114129472) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 1130504671874973722) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 882806686598234120) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 8191102043237306908684) (lf 11074183301)) (node (lf 7046832137) (lf 819749698637578284) (lf 7305766438277950718008) (lf 7046832137)) (node (lf 40136939708425) (lf 9150611993433217990732) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058031) (lf 1130512369530224682) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715085) (lf 981884783653765174) (lf 7969885233938512265236) (lf 10805715085)) (node (lf 11879702699) (lf 1116991671687970868) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 134700912082952) (lf 14698586323) (lf 14698586323)) (node (lf 136905573990584) (lf 134703731245130) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 8043492070650799079562) (lf 1035940073541779532) (lf 7305766421785276301338) (lf 8043492070650799079562)) (node (lf 93696104730989123407855654) (lf 1116992771199942710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224275482) (lf 1103473178103300116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 999883785980035080) (lf 3195163) (lf 3195163))) (node (node (lf 3422871587) (lf 8043555121041219354652) (lf 1071946878650482724) (lf 3422871587)) (node (lf 105015911309487) (lf 1035944469373550656) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099008066820014244) (lf 1130494776672829472) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 999906875724562440) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614411) (lf 85771235688476) (lf 7305793435686459179020) (lf 614411)) (node (lf 6862972516324592599178) (lf 94566456229932) (lf 972878681561825336) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 1117009263874359380) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 1130522265537675312) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 981886982677020730) (lf 972867685371379734) (lf 1220629)) (node (lf 7583834161) (lf 9150566944242804670516) (lf 7583834161) (lf 7583834161)) (node (lf 117112149942421) (lf 134703462531080) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438225983) (lf 720652908340805640) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 116556688949259) (lf 7453232291282698944544) (lf 86322065875085)) (node (lf 3825655861) (lf 963872580610621498) (lf 3825655861) (lf 3825655861)) (node (lf 1810637) (lf 134700912082966) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 828752495148040200) (lf 3309863) (lf 3309863))) (node (node (lf 6778429477) (lf 837755296893321244) (lf 8191183122324250886182) (lf 6778429477)) (node (lf 4765294659) (lf 1117012562409111616) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 137999447556128) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 5903624713299868942348) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 7010456379322219577356) (lf 1204357)) (node (lf 56628540137507) (lf 85770363273244) (lf 972868785957175334) (lf 56628540137507)) (node (lf 125908377182403) (lf 1026937269984591944) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121032777) (lf 134701181108260) (lf 8121032777) (lf 8121032777))) (node (node (lf 7527046280383705464964) (lf 1026915282369413164) (lf 693635713455046676) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 8486529189186280128556) (lf 999906876395864132) (lf 95119232770189)) (node (lf 13758980237) (lf 1117012562812010586) (lf 13758980237) (lf 13758980237)) (node (lf 2007269) (lf 1103500668712976446) (lf 2007269) (lf 2007269))) (node (node (lf 10256777031044682629126) (lf 119856096297024) (lf 972888576092618774) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 8855274924974350483510) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1103472078054785036) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 909808493555515400) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 125351439925259) (lf 7305658340891777351716) (lf 4228112411)) (node (lf 105016045559963) (lf 1035930177333149754) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826977) (lf 16845176854) (lf 1826977) (lf 1826977)) (node (lf 3473717) (lf 909820588183601160) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 6789140486433576091660) (lf 1409359877)) (node (lf 7046832167) (lf 1080949680932519964) (lf 7969849220534656024624) (lf 7046832167)) (node (lf 98530627489893313900199942) (lf 136347495776328) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574827) (lf 1130522264866586662) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433739) (lf 1026919677798285323) (lf 747678908983590932) (lf 1433739)) (node (lf 8707709976289488437388) (lf 837768491032854580) (lf 8781650096957661364312) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 1117024657037197418) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 1130534361507938372) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 119856096297032) (lf 6789149501329412243482) (lf 50031738724379)) (node (lf 103915996881045) (lf 9150503894947532996662) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043093) (lf 1130525561656688652) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293455) (lf 118753161560072) (lf 3293455) (lf 3293455))) (node (node (lf 10625612834976808796176) (lf 9329164394) (lf 7969849213937586257956) (lf 10625612834976808796176)) (node (lf 1564735) (lf 954875276826345536) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1103490770692259866) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 999900278654697480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3383707) (lf 7969759128750899150860) (lf 73735)) (node (lf 1400875) (lf 837764095804915756) (lf 7969876246530466807864) (lf 1400875)) (node (lf 57730333745221) (lf 112158642618444) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436235950) (lf 1130525563669954602) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1319057) (lf 1116992772475125814) (lf 8191327227616722354196) (lf 1319057)) (node (lf 11745452199) (lf 1116991671688036404) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 134701314785288) (lf 14430134467) (lf 14430134467)) (node (lf 2056413) (lf 134704670769240) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 7969885237237047148570) (lf 1286173)) (node (lf 101717107957927) (lf 102259413745722) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 1130500273425743892) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375389) (lf 765699900402040840) (lf 3375389) (lf 3375389))) (node (node (lf 12013838499) (lf 774704906270769180) (lf 8191120071929467584550) (lf 12013838499)) (node (lf 105015844192414) (lf 116556688949312) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731273252903) (lf 1103483074513403936) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 999907975236206600) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1663115) (lf 1026906483658555403) (lf 891789699013197836) (lf 1663115)) (node (lf 837765199679471754) (lf 1026915279751938092) (lf 7969876249829001691198) (lf 837765199679471754)) (node (lf 99740291233317385855918090) (lf 981902373625217110) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 1130534360165761072) (lf 2056437) (lf 2056437))) (node (node (lf 10537312403) (lf 102263641948218) (lf 909818389160312854) (lf 10537312403)) (node (lf 97318457409680) (lf 9150620987438333214772) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002018649834406084) (lf 134704670638088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040449) (lf 855760899175186440) (lf 1040449) (lf 1040449))) (node (node (lf 103914654638221) (lf 1035945571368353878) (lf 7969759139746015428640) (lf 103914654638221)) (node (lf 8120639543) (lf 1116994970222919738) (lf 8120639543) (lf 8120639543)) (node (lf 14832738461) (lf 134701314785302) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 909817289648668680) (lf 3162411) (lf 3162411))) (node (node (lf 125906229436579) (lf 8855274910680699322396) (lf 7453340380972290916390) (lf 125906229436579)) (node (lf 13624713411) (lf 1080989262411497536) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 1130494776941264932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 6493920523659648335884) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 7453151215494289850380) (lf 286725)) (node (lf 810742502000967812) (lf 963856087936139292) (lf 8191237165519779430438) (lf 810742502000967812)) (node (lf 15235342531) (lf 1117019159478976576) (lf 15235342531) (lf 15235342531)) (node (lf 7584161895) (lf 1130504672546062372) (lf 7584161895) (lf 7584161895))) (node (node (lf 80999653353768227677749252) (lf 1080949681536499740) (lf 972854492306014220) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 918828890439909420) (lf 909831585313407038) (lf 26941055082509)) (node (lf 981896882577490058) (lf 117656200757334) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 1130512370469748792) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 102263037575179) (lf 972878680487821334) (lf 10537312389)) (node (lf 131953275011216) (lf 1080962875072053300) (lf 131953275011216) (lf 131953275011216)) (node (lf 1761367) (lf 16845176840) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 999876089398525960) (lf 3187075) (lf 3187075))) (node (node (lf 8117288054694580748428) (lf 117657073336406) (lf 7969849211738563002400) (lf 8117288054694580748428)) (node (lf 12416639157) (lf 918836587021303866) (lf 12416639157) (lf 12416639157)) (node (lf 12913148743045081579550) (lf 138001057775638) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326251) (lf 828753594659684360) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3539303) (lf 8781343810401557757964) (lf 1335431)) (node (lf 819750800901554310) (lf 9150548916650155622428) (lf 828755796904312874) (lf 819750800901554310)) (node (lf 1026937276964839618) (lf 117656200593480) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630361895557480490) (lf 1130500274633703462) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385041) (lf 1116987274916986924) (lf 7231844334202947633172) (lf 385041)) (node (lf 97318390243469) (lf 1116987273641803820) (lf 8781560015069509140550) (lf 97318390243469)) (node (lf 15906480325) (lf 1080989262411546724) (lf 15906480325) (lf 15906480325)) (node (lf 8121147479) (lf 1130534361105285182) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942549) (lf 126453166161984) (lf 6051252716781923729434) (lf 14563942549)) (node (lf 1482805) (lf 954863182198341686) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 1130500272888872972) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260681) (lf 84664140349448) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 126453166194790) (lf 7231889378995314442276) (lf 10805829787)) (node (lf 9224227824150620029082) (lf 1116994970625966138) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 1103472078994309146) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 855780690384781320) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 8191093036038052151308) (lf 4630618117)) (node (lf 3288637449) (lf 7822230229749414133804) (lf 7969885249331675054128) (lf 3288637449)) (node (lf 127008023044291) (lf 9150539935839179931724) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076833871) (lf 1103512761730449446) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187857) (lf 1080962874132037643) (lf 7231979442191768993812) (lf 1187857)) (node (lf 7449485359) (lf 954862082686713908) (lf 7449485359) (lf 7449485359)) (node (lf 1974417) (lf 137998104625160) (lf 1974417) (lf 1974417)) (node (lf 8121032793) (lf 134703462809670) (lf 8121032793) (lf 8121032793))) (node (node (lf 85232590957989897410068490) (lf 136348770959432) (lf 8191102050933888303130) (lf 85232590957989897410068490)) (node (lf 9002857885867424645268) (lf 8486484158687564480566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885013) (lf 134700106694676) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 792718200033984520) (lf 3162391) (lf 3162391))) (node (node (lf 1319069) (lf 131949851967499) (lf 8191237164420267802660) (lf 1319069)) (node (lf 69823350956087) (lf 112157300195392) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603338648727093284) (lf 1130525562596212762) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260743) (lf 972881979022753800) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 136348770959367) (lf 7453313345080875483148) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 963864884029161516) (lf 8191246182614638837816) (lf 90067113590792198824411146)) (node (lf 12101532535098123534344) (lf 963886876946251860) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175194349) (lf 1130507971886301232) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812127763) (lf 102259413696523) (lf 972862187813158934) (lf 1812127763)) (node (lf 16040583343) (lf 8412670159695316156468) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 138000520839176) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 138003608305758) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635348) (lf 1026937272333533268) (lf 972862188887408666) (lf 1279039888305635348)) (node (lf 9076653869361651925158) (lf 1026922976333267002) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1103492969312894996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 909815090625380360) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 810733703289798684) (lf 7969786164642314584102) (lf 12013887651)) (node (lf 35738356162593) (lf 1080981565829988416) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 1130511269347491872) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 111057654333448) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 972854491231731724) (lf 548875)) (node (lf 8412526040113556504708) (lf 85769021030428) (lf 8191246172719034187814) (lf 8412526040113556504708)) (node (lf 46734143692867) (lf 8456585280) (lf 46734143692867) (lf 46734143692867)) (node (lf 7584161893) (lf 1130511269615927332) (lf 7584161893) (lf 7584161893))) (node (node (lf 81000834017453136196747268) (lf 85770362912779) (lf 6125012668180596998164) (lf 81000834017453136196747268)) (node (lf 1351104630041640972) (lf 8855401020266358947884) (lf 7453376426261984362564) (lf 1351104630041640972)) (node (lf 182524098199620) (lf 1035947768177016922) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056403) (lf 1130525564609478712) (lf 2056403) (lf 2056403))) (node (node (lf 14295408773) (lf 9328721984) (lf 972881979022753814) (lf 14295408773)) (node (lf 3557187619) (lf 7527109351664846848054) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1130484879725854732) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 720657306387382280) (lf 3252619) (lf 3252619))) (node (node (lf 8117414157133615890572) (lf 119856096428122) (lf 7969885240535582031904) (lf 8117414157133615890572)) (node (lf 136351858475188) (lf 963872583295090746) (lf 136351858475188) (lf 136351858475188)) (node (lf 14967070935) (lf 138001863180310) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 909818389160312840) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3506539) (lf 7010483400919983849484) (lf 1597579)) (node (lf 8486322024707295297670) (lf 9150611967044938924060) (lf 909820590197129258) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 1035953265466703944) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177901) (lf 1130507971215212582) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 98960341893131) (lf 7010501419716539875348) (lf 647215)) (node (lf 103915460010125) (lf 1116987274044571692) (lf 8781650087062056714310) (lf 103915460010125)) (node (lf 121509793800333) (lf 1080989263351119972) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800631) (lf 1130514570298343492) (lf 8523800631) (lf 8523800631))) (node (node (lf 14496825492) (lf 136348502523968) (lf 7231844337501482516506) (lf 14496825492)) (node (lf 1387139475112755220) (lf 1035927976698970166) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106603593) (lf 1103489670241091596) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 93461307113480) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 126452293746699) (lf 7305703376888051138596) (lf 14966579355)) (node (lf 12685107381) (lf 119852807815232) (lf 12685107381) (lf 12685107381)) (node (lf 15504023779) (lf 1130496975293464602) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 972874282441244680) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 7305658327697637818380) (lf 10000375941)) (node (lf 7046733833) (lf 6863008545114027376684) (lf 8191327243009885143088) (lf 7046733833)) (node (lf 1035945575395639430) (lf 9150566957436944203852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110620845065368920025317422) (lf 1130507971483648042) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731785) (lf 100064618348598) (lf 7969876226739257507860) (lf 2214731785)) (node (lf 4228243495) (lf 1035926877187342388) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 16844505096) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437688) (lf 1130522267282505802) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120409073901723) (lf 954875280248963148) (lf 7969822186842263846938) (lf 120409073901723)) (node (lf 31339772698647) (lf 1026920779055136822) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1130491477332590612) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 891797393312530440) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 136348771008632) (lf 909817291662245924) (lf 2617548835)) (node (lf 96114251527134608856825886) (lf 963886874261880896) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1099008066820260004) (lf 1103472079396962336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457353) (lf 891820483057057800) (lf 3457353) (lf 3457353)))) (node (node (node (lf 106507) (lf 837755301926486044) (lf 7453340366678639755276) (lf 106507)) (node (lf 96218878664867) (lf 94565114052652) (lf 8191264197013148352568) (lf 96218878664867)) (node (lf 50032947060803) (lf 1026937271729553492) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 1130512369932877872) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 954865384912748602) (lf 747687700647411734) (lf 12013756563)) (node (lf 7583703085) (lf 8412679166894570913844) (lf 7583703085) (lf 7583703085)) (node (lf 1531270608053633044) (lf 138001460477960) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523735135) (lf 666609712007053320) (lf 8523735135) (lf 8523735135))) (node (node (lf 88521223397525) (lf 1117009264881107028) (lf 6789149504627947126816) (lf 88521223397525)) (node (lf 1107989974220161190) (lf 1116994970222854202) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853205) (lf 137998642249748) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 747687700647411720) (lf 3211559) (lf 3211559))) (node (node (lf 6778298403) (lf 819740901202378780) (lf 7305739406784581795878) (lf 6778298403)) (node (lf 4362543137) (lf 1035947767908483136) (lf 4362543137) (lf 4362543137)) (node (lf 131407143297191) (lf 1103503965234642976) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 130849266532360) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 6272586616372495335436) (lf 77978150488493595035746308)) (node (lf 3691372583) (lf 981870486714122268) (lf 909818391173873702) (lf 3691372583)) (node (lf 55531042086981) (lf 112157300195400) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 1130514568150859812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 918828887084204043) (lf 7305604288900155785236) (lf 112711552966797)) (node (lf 97318390292621) (lf 981879283881033772) (lf 909834883848290372) (lf 97318390292621)) (node (lf 13758980293) (lf 1117012562409242714) (lf 13758980293) (lf 13758980293)) (node (lf 1728691) (lf 1130511271360757822) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283269) (lf 117656804573248) (lf 909835981346619414) (lf 117110136283269)) (node (lf 12148170915) (lf 8412553067204515938358) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 1130488178260787212) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 855765297221763080) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 119855223881739) (lf 972865487422292000) (lf 4228128799)) (node (lf 1414164371814629402) (lf 981886981804605498) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1827037) (lf 134705073340438) (lf 1827037) (lf 1827037)) (node (lf 3375413) (lf 792726996127137800) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7969714092754625363980) (lf 7158066364012550996100)) (node (lf 7046750245) (lf 1116978477548781596) (lf 7305739412282139934768) (lf 7046750245)) (node (lf 47834058006599) (lf 125352782102600) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080994217999302828) (lf 1103492970520854566) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302673) (lf 918833289358835764) (lf 6494001592850987663380) (lf 1302673)) (node (lf 8707655931444491223180) (lf 8412535051706494795828) (lf 8781623067663315697738) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 9150666050922397696102) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 1130525565414785092) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 8456241163) (lf 7305649328194964455450) (lf 1269787)) (node (lf 103916265447589) (lf 100064014368822) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549287205854937160) (lf 1130514566540247052) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3211535) (lf 107756703105032) (lf 3211535) (lf 3211535))) (node (node (lf 35736342732817) (lf 136348770959466) (lf 7231952429390097743908) (lf 35736342732817)) (node (lf 12685058205) (lf 131948912115776) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 1130507970409906202) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 891813885987192840) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 747674510937079820) (lf 13221666949)) (node (lf 7046897673) (lf 837764092986343468) (lf 7969849224932702535736) (lf 7046897673)) (node (lf 57730333745223) (lf 1026932873683042380) (lf 57730333745223) (lf 57730333745223)) (node (lf 16108085478) (lf 1103492970789290026) (lf 16108085478) (lf 16108085478))) (node (node (lf 11879456909) (lf 1026920779927552054) (lf 8191246162823429537812) (lf 11879456909)) (node (lf 11879702695) (lf 98964502741044) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 137999446966280) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 138002266128458) (lf 2056411) (lf 2056411))) (node (node (lf 8043618172539944263818) (lf 112157300195339) (lf 7969849208440028119066) (lf 8043618172539944263818)) (node (lf 93696104703966975552176150) (lf 100064014712886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154224209946) (lf 1130494775867523092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 84669374873608) (lf 3244315) (lf 3244315))) (node (node (lf 6644097059) (lf 8412490002516081475612) (lf 6789167522324991524902) (lf 6644097059)) (node (lf 105015911309471) (lf 116555346772032) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 1103475377931894816) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 107759119400968) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155211) (lf 918820094950866972) (lf 8191237151226128269324) (lf 1155211)) (node (lf 783720904639398026) (lf 918828887084433452) (lf 999900279326097464) (lf 783720904639398026)) (node (lf 58829979607107) (lf 116556689129556) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 1130525564072607792) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 1026922976333217803) (lf 792724797103849494) (lf 46732801187861)) (node (lf 91882494649641645491191824) (lf 981883683269722164) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237829) (lf 138001997414408) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884494345342271550) (lf 747674506507681800) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 103914386186389) (lf 116557561708628) (lf 7969741125347505913888) (lf 103914386186389)) (node (lf 66524279136309) (lf 981886979388538938) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810589) (lf 137999446966294) (lf 1810589) (lf 1810589)) (node (lf 3408169) (lf 855774093314916360) (lf 3408169) (lf 3408169))) (node (node (lf 55528894341157) (lf 837755297430192156) (lf 828753597881057318) (lf 55528894341157)) (node (lf 5033730115) (lf 119855223881792) (lf 5033730115) (lf 5033730115)) (node (lf 1071983720075411622) (lf 1103512761327796256) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359063) (lf 6051198665889813790732) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 7231817308207136849932) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 9150503880653881835548) (lf 999890383721447462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 116555346772040) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 137999715991588) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980976582794) (lf 1035922481355735084) (lf 6051252713483388846100) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 9150611975841031946284) (lf 1071964470836527172) (lf 130303739125925)) (node (lf 130305886871749) (lf 1035953265735155812) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 1130522266477199422) (lf 2007253) (lf 2007253))) (node (node (lf 10256777044238822162438) (lf 125351036977163) (lf 111057654333462) (lf 10256777044238822162438)) (node (lf 12282388627) (lf 9150422830154240180278) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 1130493675819008012) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 972858889278226440) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 1080989262411497483) (lf 7453232293481722200100) (lf 6375596059)) (node (lf 103916399648923) (lf 1080966172667363386) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810649) (lf 134706147213334) (lf 1810649) (lf 1810649)) (node (lf 3506485) (lf 972870983906312200) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 7010501415318493364236) (lf 2483101701)) (node (lf 3825524745) (lf 1116978477951549468) (lf 855780693203468336) (lf 3825524745)) (node (lf 98531217785703672605851654) (lf 8456585288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929871) (lf 1103503965637296166) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 1026919680415924276) (lf 792714905257377812) (lf 1302663)) (node (lf 1433647) (lf 9150422829054728552500) (lf 1071975465952804952) (lf 1433647)) (node (lf 7449862223) (lf 131949851967594) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1130514570432561222) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 125353386082376) (lf 7010510430214329516058) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 918834387998048310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 134699570495500) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 122052099096584) (lf 3326223) (lf 3326223))) (node (node (lf 1297071879269629968) (lf 1117024658043895920) (lf 855774096133701668) (lf 1297071879269629968)) (node (lf 35738356244535) (lf 963882476215304256) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727339076) (lf 1130512368456482842) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178821) (lf 101162049536008) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 85770966892555) (lf 7305703363693911605260) (lf 188423)) (node (lf 32438747504683) (lf 837764097147093036) (lf 8191237175415384080440) (lf 32438747504683)) (node (lf 48933166948361) (lf 9150666036628746534988) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040902830) (lf 134701583761450) (lf 16040902830) (lf 16040902830))) (node (node (lf 1450129) (lf 100064014286859) (lf 972858890352525332) (lf 1450129)) (node (lf 12819226795) (lf 98964502806580) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 137999849668616) (lf 14430134419) (lf 14430134419)) (node (lf 2056381) (lf 138003205652568) (lf 2056381) (lf 2056381))) (node (node (lf 18143888236565) (lf 112158642372619) (lf 891797395594592282) (lf 18143888236565)) (node (lf 105015777091751) (lf 918836583665762362) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 1103486372243030036) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440925) (lf 792721498568917000) (lf 3440925) (lf 3440925))) (node (node (lf 15235063971) (lf 810733699129049116) (lf 6789194543922755797030) (lf 15235063971)) (node (lf 105015844126878) (lf 981902372551442496) (lf 105015844126878) (lf 105015844126878)) (node (lf 61029808136231) (lf 1130504672277626912) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 108858631045128) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1155085) (lf 1035913685262712860) (lf 7969903243938975268876) (lf 1155085)) (node (lf 1417261) (lf 1116987273641525292) (lf 7969885257028256448574) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 9150566962934502342742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 1103486374658949176) (lf 2007267) (lf 2007267))) (node (node (lf 12147925139) (lf 102263910383674) (lf 972870983906312214) (lf 12147925139)) (node (lf 131953275027628) (lf 1035926878798266420) (lf 131953275027628) (lf 131953275027628)) (node (lf 9003002018649834406036) (lf 138003205521416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991345) (lf 882782497342062600) (lf 991345) (lf 991345))) (node (node (lf 121506840682637) (lf 1080981567373705302) (lf 7969786161343779700768) (lf 121506840682637)) (node (lf 4362543157) (lf 102263037689914) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 137999849668630) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 972867685371379720) (lf 3195179) (lf 3195179))) (node (node (lf 99517413499013) (lf 837755301054070812) (lf 8191210143922015158310) (lf 99517413499013)) (node (lf 14161584323) (lf 1117018059967332416) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 1103475378200330276) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 6789068428839538032652) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 8191020978444014092300) (lf 548869)) (node (lf 1026919682631049378) (lf 981870486714056732) (lf 882796793409601574) (lf 1026919682631049378)) (node (lf 14161633475) (lf 126452293746752) (lf 14161633475) (lf 14161633475)) (node (lf 8121032807) (lf 1103486373316771876) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000833945388945089052676) (lf 1080949679992307723) (lf 8781623033578455236620) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 7896161321232462676012) (lf 8191327250706466537534) (lf 11068262641749675245580)) (node (lf 119860392116362) (lf 1080981566769725526) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023635) (lf 1103492971728814136) (lf 2023635) (lf 2023635))) (node (node (lf 12147990677) (lf 102263910547514) (lf 999900278654697494) (lf 12147990677)) (node (lf 1466419) (lf 1116991672091082804) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 134706147213320) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 76972793364488) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939732) (lf 1035947770123173978) (lf 855771897110446112) (lf 8117414157133615939732)) (node (lf 136901614297269) (lf 7896161328929044070458) (lf 136901614297269) (lf 136901614297269)) (node (lf 12913288357382577569822) (lf 134702925594646) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375405) (lf 855775192826560520) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3359083) (lf 6051252709085342334988) (lf 1597575)) (node (lf 1035923583015338118) (lf 963856090620674076) (lf 7969849217236121141290) (lf 1035923583015338118)) (node (lf 954875284410613892) (lf 119853881704520) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355938164155175485482) (lf 1103483074916057126) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647185) (lf 94566456066059) (lf 7305631310497920057364) (lf 647185)) (node (lf 130304007577765) (lf 94566456573996) (lf 8191327255104513048646) (lf 130304007577765)) (node (lf 13758931085) (lf 1117018059967381604) (lf 13758931085) (lf 13758931085)) (node (lf 8121147447) (lf 1103490773510832196) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139157) (lf 7114063883) (lf 6125039693076896153626) (lf 14564139157)) (node (lf 1387139475112869924) (lf 963870381587300406) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1108007568621101254) (lf 1103483073171226636) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3326217) (lf 87963077885960) (lf 3326217) (lf 3326217))) (node (node (lf 12819112095) (lf 1080990363735162982) (lf 7453250307880231714852) (lf 12819112095)) (node (lf 9224227824150619963546) (lf 112155286896704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6913040483) (lf 1130493676758532122) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 882802288551657480) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 6494001588452941152268) (lf 2483200005)) (node (lf 7046832165) (lf 7896017206044386557996) (lf 891809490222497840) (lf 7046832165)) (node (lf 117661100425350) (lf 954875279644983372) (lf 117661100425350) (lf 117661100425350)) (node (lf 69826438324303) (lf 1130534359494672422) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1140957193) (lf 1116991672963498036) (lf 7305766418486741418004) (lf 1140957193)) (node (lf 3154468903) (lf 963869282075672628) (lf 3154468903) (lf 3154468903)) (node (lf 16107798672) (lf 134700106678280) (lf 16107798672) (lf 16107798672)) (node (lf 8120901689) (lf 138001997692998) (lf 8120901689) (lf 8120901689))) (node (node (lf 87421711769747) (lf 9060728904) (lf 7453250302382673575962) (lf 87421711769747)) (node (lf 1499191) (lf 981884781439172662) (lf 1499191) (lf 1499191)) (node (lf 1777877) (lf 137998641578004) (lf 1777877) (lf 1777877)) (node (lf 3211543) (lf 828746997589819400) (lf 3211543) (lf 3211543))) (node (node (lf 10805813393) (lf 131950724497520) (lf 882795693897973796) (lf 10805813393)) (node (lf 69823216705591) (lf 1080976068271767616) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909316706469) (lf 134700510019610) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 999903577189629960) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899086345) (lf 810733698323546123) (lf 8191183108030599725068) (lf 4899086345)) (node (lf 90068884478223274941366282) (lf 981879282807078956) (lf 891813888269008952) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 16175194289) (lf 1103489672657010736) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 102263910105146) (lf 999883785980035094) (lf 10403094675)) (node (lf 1450033) (lf 954862084163272756) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 134702522892296) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 1130534363252768862) (lf 1941693) (lf 1941693))) (node (node (lf 1279039888305635340) (lf 1026937269984591883) (lf 7969732118148251156512) (lf 1279039888305635340)) (node (lf 1107989974287311026) (lf 1035930175722225722) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956933029609626) (lf 1130514567077117972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 972865486348091400) (lf 3211553) (lf 3211553))) (node (node (lf 15235113123) (lf 6863008536317934354460) (lf 792724800862027814) (lf 15235113123)) (node (lf 4362592305) (lf 1117010363385823296) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526567) (lf 1130512368859136032) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539277) (lf 999917870841004040) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 76972793446412) (lf 286739)) (node (lf 1026919682631049348) (lf 1080949679992602652) (lf 891803992664358950) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 1117024657037197376) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 1103490771363348516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95118293082253) (lf 810742494416699403) (lf 6789095454835348815892) (lf 95118293082253)) (node (lf 1351106279510409228) (lf 9150548925446248644652) (lf 7969885260326791331908) (lf 1351106279510409228)) (node (lf 182524098199564) (lf 8855473103149164445786) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056371) (lf 134702523285560) (lf 2056371) (lf 2056371))) (node (node (lf 14295670933) (lf 112159514787904) (lf 999903577189629974) (lf 14295670933)) (node (lf 3959873587) (lf 7822257256844736544822) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 134699569823756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 747678904554258440) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 1080983764853276683) (lf 891800694129475616) (lf 1302559)) (node (lf 1531963) (lf 8486484160886587736122) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 138001997414422) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 972868784883023880) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3539307) (lf 7231844329804901122060) (lf 1335443)) (node (lf 3288653861) (lf 1026906485403975708) (lf 8191327239711350259754) (lf 3288653861)) (node (lf 1026937276964839556) (lf 125351439925320) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676941) (lf 1130511269750145062) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 98965375156276) (lf 7231862348601457147924) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 819754092523339828) (lf 1071965570348154950) (lf 130303739076749)) (node (lf 130305886822541) (lf 1117018060370149476) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798679) (lf 1103500669115629636) (lf 7986798679) (lf 7986798679))) (node (node (lf 14497022100) (lf 136347495432203) (lf 7305631313796454940698) (lf 14497022100)) (node (lf 101716973740197) (lf 100062672191542) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 1103490769752735756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 96760244649992) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 126453166358630) (lf 7453277329477995986980) (lf 14966841503)) (node (lf 12685107373) (lf 125351037042752) (lf 12685107373) (lf 12685107373)) (node (lf 15369789635) (lf 1130500273828397082) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 96764002959368) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 7453232280287582666764) (lf 11074117765)) (node (lf 3825606665) (lf 819749694476828716) (lf 972874283515314224) (lf 3825606665)) (node (lf 48933166964805) (lf 981896877409255500) (lf 48933166964805) (lf 48933166964805)) (node (lf 110621361578709332567638062) (lf 1103489672254357546) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473609) (lf 100059853537291) (lf 8191237155624174780436) (lf 3288473609)) (node (lf 7449468967) (lf 98963160563764) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 134700509380616) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 1103503968053215306) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073868947) (lf 1026932874287022156) (lf 8191183115727181119514) (lf 120409073868947)) (node (lf 30239992635415) (lf 9150620988537844842550) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 909811792090447880) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 6862963500321660567580) (lf 8191327236412815376420) (lf 2885984291)) (node (lf 96114251527134608588390430) (lf 981901273039798336) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099004218327990436) (lf 1130493677161185312) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490121) (lf 909834881834975240) (lf 3490121) (lf 3490121)))) (node (node (node (lf 221195) (lf 85766202163211) (lf 7969849200743446724620) (lf 221195)) (node (lf 102816082665643) (lf 1080958476085624876) (lf 909828286778523704) (lf 102816082665643)) (node (lf 58829040083011) (lf 9150621005030519259220) (lf 58829040083011) (lf 58829040083011)) (node (lf 974899) (lf 1130514568956166192) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 963872583899070522) (lf 792723697592205334) (lf 14161240211)) (node (lf 62126769446957) (lf 9150548929844295155764) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522401300) (lf 134703328296968) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523735103) (lf 76967290437640) (lf 8523735103) (lf 8523735103))) (node (node (lf 88521223397517) (lf 1117009265149542484) (lf 7010510433512864399392) (lf 88521223397517)) (node (lf 1515577) (lf 102263037624378) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 1130534358286712852) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 765702099425329160) (lf 3227943) (lf 3227943))) (node (node (lf 3557138469) (lf 9150404801462079504412) (lf 7453313359374526644262) (lf 3557138469)) (node (lf 4362477601) (lf 119853881704512) (lf 4362477601) (lf 4362477601)) (node (lf 135805189808295) (lf 1130525562998865952) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473749) (lf 666609712141336588) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 6493947545257412608012) (lf 1106053)) (node (lf 6912663591) (lf 1026906483658915868) (lf 8781559997477323096102) (lf 6912663591)) (node (lf 97926681079912863791333380) (lf 1117004865827602504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121098345) (lf 1103503965503078436) (lf 8121098345) (lf 8121098345))) (node (node (lf 6346382602072256233604) (lf 963864887317676076) (lf 7453178241490100633620) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 9150566939844758159404) (lf 8191327254005001420868) (lf 130304007577771)) (node (lf 14832738507) (lf 119855224012890) (lf 14832738507) (lf 14832738507)) (node (lf 9224480056518695862450) (lf 1130512370872401982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957683957892) (lf 117653516058635) (lf 972886377069330454) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 8486340043499488362550) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1103469879031496716) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 882786895388639240) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 119856096591962) (lf 6494001601647080685604) (lf 6375612447)) (node (lf 1414164371814563866) (lf 1026922978078392378) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1827033) (lf 138003608223766) (lf 1827033) (lf 1827033)) (node (lf 3391797) (lf 855777391849848840) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3309935) (lf 6272631652368769122316) (lf 1089541)) (node (lf 3825606695) (lf 85770363551772) (lf 7969822198936891752496) (lf 3825606695)) (node (lf 56630151028807) (lf 1117019159478976584) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 1130514568285077542) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 963869285364187188) (lf 7305658332095684329492) (lf 1433745)) (node (lf 8707709976289488486540) (lf 9150404814656219037748) (lf 1071967769371410506) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1080990362862747750) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 134703328591940) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437539397651) (lf 9329164352) (lf 7969732114849716273178) (lf 32437539397651)) (node (lf 103916265447573) (lf 1116992771199664182) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549304248486510664) (lf 1103500665357533196) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244303) (lf 108856348950536) (lf 3244303) (lf 3244303))) (node (node (lf 10625612834976808796176) (lf 9060728938) (lf 7305739405685070168100) (lf 10625612834976808796176)) (node (lf 12684992669) (lf 136347495497792) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 1103489671180615706) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 909828284765110280) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7231889365801174908940) (lf 13221798021)) (node (lf 10920940896786848202788) (lf 837764093523214380) (lf 855785091249979448) (lf 10920940896786848202788)) (node (lf 48933166964745) (lf 1035940072937799756) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436235950) (lf 1130514568553513002) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187981) (lf 1035927979182309430) (lf 891794097059708948) (lf 1187981)) (node (lf 12819243183) (lf 954862082686779444) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 134701180551176) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 1103512764146368586) (lf 2056379) (lf 2056379))) (node (node (lf 8043618171440365453450) (lf 1080976068271767563) (lf 8191210137324945391642) (lf 8043618171440365453450)) (node (lf 93696104730988573316399126) (lf 1080963974583681078) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558295504352788506) (lf 1103475377126588436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 738678302235164680) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 8855211860285916020764) (lf 7010528451209908797478) (lf 11208532131)) (node (lf 860289795624386718) (lf 1080980466318344256) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029942616135) (lf 1130496975696117792) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260747) (lf 909835981346619400) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1269899) (lf 954848891969896476) (lf 882782499758440460) (lf 1269899)) (node (lf 837765199746654346) (lf 954857684640268332) (lf 1071957873766760504) (lf 837765199746654346)) (node (lf 99739700883462732043010058) (lf 1080980467258097748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 134701986414640) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182836931262867980292) (lf 1026922978950807610) (lf 828753594659684374) (lf 10182836931262867980292)) (node (lf 132503030849709) (lf 9150611980239078457396) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 134703730999304) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040505) (lf 765688905285599240) (lf 1040505) (lf 1040505))) (node (node (lf 103914386186381) (lf 981902375571374166) (lf 747685506053357600) (lf 103914386186381)) (node (lf 4362543159) (lf 102261695512634) (lf 4362543159) (lf 4362543159)) (node (lf 14832804045) (lf 134701180551190) (lf 14832804045) (lf 14832804045)) (node (lf 3457321) (lf 882795691481792520) (lf 3457321) (lf 3457321))) (node (node (lf 99517413499043) (lf 8043618171436002656284) (lf 8781478932684030279718) (lf 99517413499043)) (node (lf 5033746499) (lf 1035953265466703936) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 1130534359092019232) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424599) (lf 6124985642184786214924) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 7305604284502109274124) (lf 1597573)) (node (lf 100617059360931) (lf 918820094346887196) (lf 8781650069469870669862) (lf 100617059360931)) (node (lf 117111747289221) (lf 1117009263874179144) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 1103512761596231716) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046286980775231620) (lf 1035922481624170540) (lf 6125039689778361270292) (lf 7527046286980775231620)) (node (lf 103915460059277) (lf 1026915281496997932) (lf 7969903275824812474438) (lf 103915460059277)) (node (lf 112713566560397) (lf 8855473108646722584676) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 1130525565012131902) (lf 2007221) (lf 2007221))) (node (node (lf 10256777044239291965446) (lf 125353654517824) (lf 999917870841004054) (lf 10256777044239291965446)) (node (lf 12550824099) (lf 837769594705231926) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 1130494775330652172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 999880487445102600) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 1117018061242564708) (lf 7969741127546529169444) (lf 4228112407)) (node (lf 103916399583387) (lf 1116994970223198266) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810593) (lf 138004682096662) (lf 1810593) (lf 1810593)) (node (lf 3522869) (lf 999892582073188360) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 7231862344203410636812) (lf 4630585349)) (node (lf 7046897703) (lf 6715425585324827770924) (lf 7305793455477668479024) (lf 7046897703)) (node (lf 98531217821732469624815622) (lf 1117024657037197384) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826572574823) (lf 1130525563401519142) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433735) (lf 1035926879670681652) (lf 7305739396888977145876) (lf 1433735)) (node (lf 3288719403) (lf 837768495193604148) (lf 1071978764487688286) (lf 3288719403)) (node (lf 1974477) (lf 136347898544234) (lf 1974477) (lf 1974477)) (node (lf 16577650871) (lf 1103500669249847366) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 126453166161992) (lf 7305658335394219212826) (lf 85231410240267290920763402)) (node (lf 9002857885867424759956) (lf 954863185017077814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885015) (lf 137998105378828) (lf 16711885015) (lf 16711885015)) (node (lf 3178773) (lf 6979502088) (lf 3178773) (lf 3178773))) (node (node (lf 10805829789) (lf 1117024657037197323) (lf 7305793448880598712356) (lf 10805829789)) (node (lf 35738356244527) (lf 981896874993221696) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603338648727339044) (lf 1130514567479771162) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162439) (lf 882809985133166600) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 112159246352395) (lf 7453277316283856453644) (lf 319495)) (node (lf 58827831877675) (lf 94562832351276) (lf 882806689014251576) (lf 58827831877675)) (node (lf 57729259970569) (lf 1080976069211586636) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 138000118644778) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 102258876825607) (lf 999880488116797460) (lf 1204243)) (node (lf 16040452267) (lf 7822338320538517733428) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 134701583253512) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 1103512765085892696) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236557) (lf 963886877550231636) (lf 7969903251635556663322) (lf 18143888236557)) (node (lf 135802102669479) (lf 954865381221597242) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 1130507970007253012) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473693) (lf 855771894291628040) (lf 3473693) (lf 3473693))) (node (node (lf 11476983971) (lf 7822230220953321111580) (lf 7010555472807673069606) (lf 11476983971)) (node (lf 105015575691422) (lf 1026938369496236096) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214782563847118798886) (lf 1103486373048336416) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 1071965570347876360) (lf 3391821) (lf 3391821)))) (node (node (node (lf 24740957921293) (lf 1035913685531148316) (lf 8191264172823892541452) (lf 24740957921293)) (node (lf 26941055131685) (lf 94566456295468) (lf 8191246185913173721150) (lf 26941055131685)) (node (lf 981896882577490058) (lf 981902374967394390) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 1130507972423172152) (lf 2007251) (lf 2007251))) (node (node (lf 14295408787) (lf 1080966172666970123) (lf 882802288551657494) (lf 14295408787)) (node (lf 1080961229026328720) (lf 1116991671688314932) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9002984002601856041108) (lf 134705073340424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991297) (lf 891789696731021320) (lf 991297) (lf 991297))) (node (node (lf 103914386137229) (lf 1117010364392734806) (lf 792721502327144480) (lf 103914386137229)) (node (lf 66524816023605) (lf 8043699252721969889338) (lf 66524816023605) (lf 66524816023605)) (node (lf 69825364451415) (lf 138000118136854) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 90166933094408) (lf 3244331) (lf 3244331))) (node (node (lf 125906229502117) (lf 85766739329052) (lf 855775195645329446) (lf 125906229502117)) (node (lf 15235326147) (lf 125352782102592) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 1130496975964553252) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 7010429357724455305228) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p40415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b641708075275e0acc10786d5003a00bc019937f277202d40c781af034e026c04b84870912056c9d8802f26fe072c36e86d905c24ebc159807105964ed402e8009152a36bc73a8e6f01ca12f42a7861d08f64e5c0a053bb906a1d5a54ac24504fe33e4384c2cb00e21b5425b861d152a099c3be87090e6a02bc0688da30a9e37ba004ce011b4e373c70c8e1501ca034400453b985c24e029dbd3b719ca092473153b7848a090c67453b58dba1b6417093af05661b5c9d983e106ba36146c082431af14ece017937f00661b540d784871b0235e46b88d911b2e09fc30e854f15294ec69d88d7e9c1b383466c84531c214ec66eb8e491b5a396c72b80d1058a01bc0728009897a153c00453af8dae077c13d53ab839e01c4253849b1d763b6402583f500293a4e2ea8442841f083c9d593ad1d2638841248d08a75b1b5c1ae83d8a757083c7108e47046634229d4c2dd07b91c46388874b02314e9e1a383d8a74b08949a7c34702311c16347868306d20f6a107c705041e0a9473d8d0907b608e4127934f1c8d4e860cc8118a70b0b841b4536782de4e3a382c70501724e92382cd43041e4e649ce8df701920b5c03687051cc24e849d280bd035e06ac7738d9f1b96057c072805d26c24d9c9c280af058e391c112834702324e0e9c18744a74b083c9cd9398a743083c9cc82d72702350c1079399273a37dc017937f1b96057c3828e610dba1b6415c81d71c8e0b1c02f803301924d9c03686d5035e121c7738d9f1db24d84072854f27414e8e42a87528e0b350c1079399273a37dc064936705ae01b413e86d70daa0a4413d8e21005e00cc021937f1b96057c04287290e0a1d441ee81af090e3b9c6cf8ed901ca153c0a053998dba1b6436b82b7057601e416e825c95430aec12ec1d904f5083e9b98e61154209749ce8e7b0502350c06993731cc209749ce8e7b15420a046a1807504fe3884027809702de372c0ad8aa126e6398412e939d1cf60a046a1807504fe3884027809701364e6424d8ed90a9e083a3dfc8530f7d4e6673d82811a864e6424d8ed8a74305040578753273f215439a53999cf60a046a181791ade038c0389398801305043a987570e121c4439a87d7015e002423b53998912166c2538ee71d764d840ce9398a73b069c9cdc6d726b70b5c1ee425d95424dcc7308df726ce4d6c05a81af03563b9c6cf8dcb26c24d9412e80cd1a114e661fa814108ee4e5e3ab88350fad0976072805d00e24e14057825d272b04fc9c9d3830ea14d6e9ad83db0dae1a3c341836927230b841ee538f8dae1b549bec07702a94d969b2815f00ea350a9adc6d726fa4e349ad8e7b07ba02d417d538d8dae4e260d383dca6b74dcc7308aa104fe38841408d43009e01d49be8df71a124e240ad809726b60d749c5c2391c8d4e2602d80d126ce0afc0389381035e3b9c9b09387815e4e1639993838e0a1d940dc53818dae0f729bfc1ab26854df616b8e7b05c2391c11c8d08a6f71d14429871ea6f30e141ed537790aa1d029bac85b10794dce36b936980f24da29b8c49b09054dbe03d8486a6db1c543b9536ba60614a29b4c2dd04ed083e2cd8ee6840f081c00e820ea6cf064c6cf536582b605740af8d6f1a864d8e0268096a6c31b5425c84b526bf3b2c9818ed8a6bb4b34710535b8dae02d405b83e0a6b3018c17092cd83ae0892550c6d707b22a84341867b25994d5e03182e103ae089a9aac0b5016e0f729a9c6f726a31bfc5394aa195424d4437b8a7ea6a3186c7754aa18d163bac3418a7d0c12342455082550be64d3e1ae8e92a69b007c9a5c03304094d2655693478df629c29a2caad0df22aa29a1c6d70daa4d0603b815887b71b5c1ecc3db01820f623d2c2e50cb91c6e38d87a4a65b4cb43d3533f83c2078c34b47198e32213a99ec13b02c94cee079812ca673212499bc8570f2d4cd634f93348a231abc21c8510a66b0c4419f533383ba00d2998c3b1020e4cc23d0c85b0f414cc634c831307160cfa997c69d09a214f42bc810909f94cb642d8794a6571a74189810f067d4ca626684eaa64f0c2410b8352a64b13140614841908219da991c75d0fdb212c3f647fd8ffa216c3ad5321953e1bec534471d8e3a1ff42a8531f8fd24c7642d87fc8d971a64365531b81b20bea3fac85b0fe94c6636b83a5074e0c7c13a53178eba1e664258798812315ec04881c703114c560f382df04e94c4e16e8272a6230b6c13a530f8a5a4c3626584e8a617006c0188426a613076c0ec9300a60f0e94980807903b20b7413a5305880211fa981c07b0802121a1d4c6d7075e0ea2980c6d707514bfe3e292fd906a1d2a97dc3ad06260cf20eec1db03ba1a5a97cc06508914bde0328446a5eb03ac27152f38d0a1a4429146d18d6a1b42978c03107fa0ffc08b83330d2d4bbe53883af16d91b4e34c86d2a5db1b5c5d052eb81fa07dc01a452785b2196a23fc07b08fd148629386870a414ba62cf86eaa5cf165437552e599f2153c68052e38a46148435d92e0a5bf01ec1fd92dea5c301941fc8448a5bf125423f52dd840607ec01a52db8af60edc37552d98af61baa96bc1df04e54b56424881590ae2052969c5730dd54b46238855690b3216c42c52cf8d0e19fc966c3892597152c36752c981de054a963c4d509ae00d2962c1df05b608b2961c21706ee095a960c43908c5) (ReplayFast.packedGroup 6 0x1b6436b83d928ce39fca2b830f072a1e9c42d87950dfe51a41c586fb16020c9c0f581f30b9a32a2a34c6fb197d519e33d868306de0e0c1bb92cb16a551969ce93988fd7215c3f5546386160ca2a30c30b0729517e2438e98a8bb09ec72654538dae2d54a2992eca8b71b5c5aa8b68a8b336ac6da868f0d061b5c6b8836d06a22c645aacb55077a0f1c6064b5596aa0f0459754578df62d52a2ac7011979514e1e28b18a8a30c2c193544fa8023a62a26ce99096e3a92a25c0770dae09e413b802f01824d0aa24c1a526cd511e37b8c0aa8873034a1fc6ff197d4ef603b86d50dae4ef29e6c0770daa1b5c01c803b1a56357c9dec0e702e6055a9dac30f078e0e52972c0d327691d063a088550e410bc66d6861d1b7d041617382f10012041411b824f19b9041617382f100120414714823919d10bc636b82e505e20f7254bd2e519a12a3e54b857f151d0bc6172810526e61a0c36b868d031e06ac0d781a70cba4edc38285ed07b214a41a3943f279a4ef425c82e905e2510c6c28db30a1e0394a06544384a20fac6f9543f8daa29cc5338a650afe3a341288ee4a8770afc1608e22a77f017472d8e53152a06849df5411897212d4a08542f848a37ea4ecc0e726fd0416173942f269e0b949c686dd0db650d49c081ab0cb227640c3810505ce4d3ca1d943f048a3412a1fce4305ca4e0405e835d044a075c70e543b848e094c66e8cd903ae50ca4ecc9d9016a02e4a1d9363287e510c0af8cd5288b094c6f9544399a251061298dc8a87f3314a1ec2531a7d4d8e05a80b926c550eea1c84bf013950e6a1c943b1a1a057468a543b82c6057c6a554399a9a368c0b08d18a86f04eca1849d993b61bdc4ec54358dae0e241ec543386720812a18c30b280d50be11c823b1a0950b69fd8d71032235d2a15c11901ca03846a554298dae4e9aa13c0af273e1df2a0cc8530ef54d469a88aac9a3b506468e8d22a84b165c29254238daa395c9818e52a8431b542419401091200e4043541f83a2177410e541d819e032c662541b845e08e466c5419850a0a046ff5417845e373aa07c8450e45502e36a8cf9260633d29a7c00927ae502c6be934f03260684a078dd2a7af1b5c035806f00e236ac71181ab27ad4d3e0048d7d280601741079413058a1b5c9a7541582b606daa09c6d5096e12eca08ce37260638caa07c59b1c7d503602e80af27960482a05c0cf19b9500e06f80e52805502636a85050a1e164c71f5407864e4cb41ca540590b61e9aa01d37f1b55500636a807b2606120c24d8d30a7ff03440678cd4a7fb302c37b8c0ca7f7064c0cc8da29a3b09fc68e47978f2e0c9a9fcce370bba3af29fbc8550e554fd69b88d1ea7e71b546d58dbf0bba4c0c6de53f18dee32529bac67726ea204a9f7c6ed192d4fb606b93eb809e025a3b6c76d27d321543be53e78322057c057808727cb1ccc4298728a7c71b5c5cd863b17314f8625b84bb1d791c5e3e480af0e2e1cf2386c70d27bf1cdc05753dd908a1f0a9edc773101a1f1a9b8c0750daa4dc29ecc3f70a1e110a9ebd34305ba4f56017827aa7734d9c6ec4ddd8daa12dc25d89d39cde4c0c7364709a6063b0a004c00927324dcc170820f0dae1c24691938913a52a5606f80e526fe36b24e9ce49019601b416282e10dae375c1ee818f035e06ac6bf8e5b277236b2384c20f0012274c9cc82e10dba1b6c36b807105962a549ea83d907ba0d1c0c781af035606249eb828127b612f46ee80cb05021c246ba8d7107d64f629edcdef1b8a4ef49ecc15f13a11c2602e82cb00e202bc39b870d0e92046438480e51b891c2602e86d50232047c00780e50a1e1c246de93031b7d4f5e68c8d111a763454068805d097a4f4a9eac2e127191e4e3c980ae952b083c00482e10dae34949c48a94a7a7039438853c98e9204629d9c05d02312a56165807105c21b5c6ec83dd0192063c0d781ab1b0239d49dc8dae93a74e649b982e100c61b7436d86d70daa0d749c683e1044a02e40c781af035600cc0e581d70312121c54a93b31bb236bc6928e011c9239d4737815f0a9e0a0c4e953b380ba4edc9d993c90e1209fc1408d1ca7930b146f58d351b7e3b4406893b982be12f49e053b38dba1b6c0c486d51a4637fc6d68dd71cae396c142815f0a9e274a54ac0b926e64ecc6bf400985c2018c00481d7152a0b8410786d72772063c0d781ab034e0f641a393c8a7a34f2c05747118e2202ba9e7c8450e914f366f383eb1d094ef66f783eb1d1937761628d851bba36cc02e80e501a204649de93cb8e92211439b53c980ea4ebc74893c88e231c4439c4e919d2233a41288d04a7934edc6ec8daf1c92360473a82cb00ba039425e81190e921c3439b80af019a3392748c24f04a63a423c9c73b05ea1c5638a8792a78f4f146e281a11ae14f160cc819d1b2d4f0e30e8d90a76f01bc0388dac80130b8436b800907b94ed603a817926c5354642987448013002436e86d905c201d49d782b300c6083c05a818f035e06ac0d393b500e20b2c6a8822506ba4eda6a8ce011af2369c6e78e1901a212f49e0807502b6057404b804d1aa14f0602e9386a77f143c09053bd9b0a3a3402e84bd015d4ed60d381ab035e063c36b8e491b5a35fc72d8dd7058a01bc072805d097a03449a7c0af0e6e1c343a4934f07b14ec61708063152b0d7411240098dba)) (q (ReplayFast.packedGroup 6 0x2c4aa5ccdeb2606379aa5bc76b0e96063c05c805b0daa1b5c08c80df02ae056c0dc54b59c3a520472f54b3906a1ed2a58cdd72902373aa57c0cd1be5529e0c780b900b61b5436b8119036e037ca5342138356084c1a882411d45084e0d5821304725292109ce7f1a2200e40d68d97295206ac6c482cd034a35d4066818f00b60304a5580af0e6a2154383873310a61ca409a867b016a02e436a86d7042611bc0ab815b010a52b613e82fa88df06946ba80b90daa00c406f80e7090e00546a38d9108de058c0434e7fa77a08cc6bc8e7f27d552ae038806d1afe523c68854a98daa12d425c8d912606363aa53c15b02ad529673283511b0139fe73f8d78a9470b1c0e880710e721dc4057821d0baa191432e93611dcd5286072819900e20e441a8949f827e5164a4ed3cf0ea94e7ea298b689c030054057939f0e0d1e0e406878284bb1b5c7008e4900f20972a4cd4991b9552060ec9480a937121c70a549987223982a4bc4871cdd52560ec82b6a9270b4c71154918e7a11043e4c7b90f91523e03a86d7052a09da99cd33928a14f969f280aea91b013c14d81d90409522e39a80aea89303340638dd32892347aa44c0e11af9521e72483911cc9521603c9438a9031b5c03c829104f14ec60eb93b0a8fb014c0eb8204a8f30e4409f546780b6031ca33546f819a031c6ec8dcf27d63462a33c08500d25196a07872ca8b3039408c544387220992553c0d9154d370e36b8dc2a863018ca034dc383564d6a553c1a52686008c03b868f0d064e74a41836c936f01c4132467b8cf61e9c3bd89b71b862a9a9d7d467015d370e03b86dd0d1e1a0c36c81a526864d9c011946529092a9e37b8dc28cf726dc37b867a8f2f215c3cb415580ee1b7436d86d50dae0b5417d80b501aa05549a180e7031919ee33d947d0f4e1a3c3418dc3154e0d9c702939d049e3802553c9b728b21e9a33dc9b70ef601dc3d386dd0cf61b5434786d7154e50c410293af1b8606940aa816d067e0e1ca2054318d1e1a0c01781d726fe0db29d7c6f7136d2a9e03b86dd0db61b5436b801b00a6013c0ab8159034a06324dbc77b00ee1e9c36e867b0daa1a3c36b93af034a05540b689b716020cfc1c39442936f1dec9d781a5268600bc9b389b70dae2e84a3e80770f4e1a3c341832529022a9ca3c943128de0d9aa18c6dd0d1e1a0c36c836f28620eeca42c36d28720adc06c948385aa030aa40c1a52686006c01793670d1e1a0c13e944b040a3474700939d01b20db4a3fc2d505f551f63bd80770dba19ec36a868f0dae07aca3e93af034a05549a1936702da00bc1a19479160207bc553547d8dee07ac3bd80770dba19ec36a868f0dae370c0d2815526864d9c0b6802f068651c40f7947928f72a9c37d8a6ca8f31b7436c86d705760ae4a3bc2d304f551c658086fb159d370e9d787a70ef6370ca2cc38928831bec60554398dae51c29d7c7a70ef6370c1c494429b871a3c341812b13b20d9a3d4c8570f5136ce02d80cd032606dc08c93cf0ed1352e41a87808ef733443bd8791a88236ba3bdccd10ef61e446a581271b6609546e4477b9b864ebc3bd8dc8a8571e0c4068730a7f7369c965c0d5054a0bea3bdc05b0f22352c3d3834704aa09341208db31b4e36ac19c805303ae0d741028d711b6a048c13e82a505224fec6d18d151b5a4edc0668039059201a438f88530e8a1dec4f0c119001e099a3c8c7a7068e03cc9658791025235c46688dc300ba00ec4f08db528b2067ca15874510a61c7ca208daf01b20b5417d93af00d2031c68a82a51b4e09346e453af88c237224f0c35d273a51b23c8d42d0f2236bc36e86db01e6061c96587a707122784a1c93eb1b4e035403a834728f236d4a2c82d51ae24ebc17d805d285636b49db827d0e960b240e7883528ed51e63c88daf0dba1b6c079818725961e9c1c489e128724fac6d380d5068e0d7416b8dab1ae20bec02f81cd285609f414a874b1b5a4edc41a82c728ef1e0413349e1941a1bfc51a47918dba1b6c07981871b461e9c965838506de1b5c3c889e1141a27e41f294311b6a08bc1ae8daa8f2303cca1c8da301a21e9c9658385068e35c4a168cd100ba50ac12282390e8a369c6d58853009e0d740eb87911b6a081416183e504fa0bd4a3ac6f918194b2e07987a70dba1b6c6d992cb06fa0e04a3a9477030e302c506854901ea2f529f5c07501aa0a949f554779b661a3c3418cd106ce093c9ce8daea8eb19ec34186cf18154b2e079868f0dba19ec19f92cb15fe1bdc58052cb8cf61a0c9655473878250c2a38c1df05b609eaa36cdab047236ba389c783002a2034389546b85aa0892a34c79b0eef20ec3bb5467906a1ce23d3c7a728a6516aa2bcd9f288f199c32c47198e321fc2a03c2d525994bb61228da69cff1b7436d80c1016a0694a3682fa8f4f1b5c3d392ed0df62da23d3c7a7165e1e9c36b830f28ae51a40f583d91cfe0dbca239407159d511e73f838b288d39fe6da89290dba19ec36a868f0dae39fca33946b067d51be0d3939d0dba19ec34789d926fe4d9c19f802f00364e64102546d854a06329a7d34f1c4951a63d386dd0cf61a3ca3483430daa1b5c1ec89291b6a51ae07e810702ad51a63d3867b0d161b6436b83d9159e38240f985cd17f1519e33d868306de0dec1b992cb15fd1ffe42b87fea8af30343d3c67b0d16) (q (ReplayFast.packedGroup 6 0x2a436e86db031208446a6806f0dba1b6c0d980a90312016c0c78d4d28b208cc11c8749108a1d54072815b0182084c0a0813f0a9e383412e8e7504b606bca434e0d8182523c9658e191bfe06bca508e089a9b02a4060823904663532109c15b019a063c1098705906a1dac0dc42138dba1b6c0d980a90312056c066818f0182016c3928705047208cc6a6821301ca527a6a6d3fb1b5d1c1636e86db036602a40c49371007a030470a82390e09084e36e86db015206240c380c100b601a411c823304263854382d2cb1cdd084e02680c101721b5436b93030906121c24f8e0d012a00cc965827728661c14a4342118dba1b6c0d980a90312056c066818f00b636ac03780e528b21d2c3a48835108a1ce43aa813f028208449b88e36842301bc0c7868f0d06153c71f81af06da38b4a2983bf08e602ba054c18f018202e436a86d7035606b40d28211042602a46a694491c5a38fc6e994af2822388ca25827b04fa00bc0198157090e056c71b807329120f9471294b7291e20d468f872f01095226a579449036e36cc3b59489106a355439793bd010a347a6a6c1a50356030405c86dd0daa1b64a4294cf294e353425a84bd09724d84a11865d0cb217b47638de71d2e3af4333848328024dc424a82b71cda3aa41f2828108be297aa53c07100da01cc9e6cd2327934dc472b4d4da90a02a410981a50356063c02d93cd1c9a375c06694a7015e1cdc6a6884500064f22a53d48501820b441618e61288e39226a6c213034a52146eb80cd03563934054818f016a030405c805b0daa1b5c399873710a6211439487650e920464a5380df07ca055c724815b05f6353413e8084a79b52ec05482130356063c02d94c100064f3408c82c927a15306a5d94cf0152084c0d5818f018202f405c805b0daa1b5ca608157005e00c406f848702321d2c41a87390f8a02bc16482cb044e3a6475285d50bda4f6474b54bb834a03349ff80c729763762a60c1a529a653040d594d329aa056c0d2818f00b602bc3998d4d10a653443b2828103723762a6ac2c9057e3992a69c15b0356063c060805b29a652ec6a680af05920b2ca238ea49a9b02a410981a5031e016c399873710a621143b28749023203840dc8d19277a3532a5dc1350cf6069406080cd1a324dc4a5d8deaa9a7056c0d294d104fa0552a68c0c7299e02a410981ab031e02f402d80850e5a1cac42288550e921cd408f80af0a0a143c16482cb1d2e3a942f6844aa99f52140548213034a06b40d5818f016a030405c805b0daa1b5c74f8def1cb6033403882c9299e02bc399873710a6211439487650e92529c08c83e501be000c0708e7502ae35a417d815b277a09f40428d3aa99f52140d68e5b00e2030405c86d50dae53347689303090e3b0c01883fb0976055c75a8ee702b600fc22993710cb234ec3339467050239d2a66c0c1096612dc7618ee7298f17b432e40a9815206b41a382111c7e52ac70c824d1dc90f0e30e8ed0815308440d281ab031e030405c805b0daa1b5c05494491c5a374c96694af2822388ca25827b04fa00bc01981d902ae121c6fd815b1c6e01cc1e188550e56021468f948f048a38921e1c7350ece02bc1e181b6a823084496681ab1c5a512409a867b031e030402d8071059202bc39b88450f86504471b861d1c8e196472182530cce3892a57c0390076347c9de8d54a953016c01f845f00d1504610892cd042602e402d86d52606121c71983f107f6143c21d84531c5d4b3636a94108153030405c86d50dae521496680a9096a12f425c93612846197432c85ed1d7a3b1c241848728021254333803100723aa4736815708be0a040ad9466a59b06aca5492cd049a3a8a966d4a9290a4b34a5754c585a23982966d4a9259a1f0c4228737026a19ec0d2818f0182016c03882c9015e03349ff8dd9298a52ee30e94baa9534b343e188450e6e0d1c0d281ab031e016ca5594c91c12373c03882c9019a02ba966c3470426030405e94a9298e4b34a65c0b900b61b5470a9303090e38441f883fb0a1e383421d54c9a90a52ac6ff54c7a9525312749c0c1017a02e436a8e992606121c74b803307e2143c749822ca98b0d1c06080bd01721b541128033090e093476a54c38a1e2e32a54d485068e04d433d94a90c3a52aca5fcdff295f093472f54ab818202f496654a9868e52a4109535d868e030405e935ca953030405e805b044a08ac0eb85d527b2515c710824d1dd5515e2f68e11049a3b1a70ec24504a6387273fc45308791dbe2ea82268427084c6c082531b35084e0d68d97295206ac6c482111afa52146bf82c9034a35d4066818f00b601c4057873b101a20dc06080bd042635e40eb82270baa515c237c0b501821bcc328865f0605084e1268d9a842304d433d81a5035a06ac0c780c10172016c36a868f0d061b5c108836d042652bc6ba8d891b2e033416694a9297e52ac73f80af1a221ccc39a87370072214c42a88450e521c1c3b782331af252046bf81d108de08740ab85d502b619740428d9f04be1bcc58f54bfa95e08e46c054af834a52bca5f94c1819a4ffc6ec54bfa95e084c09a867b034a06b40c780c100b608e41198dd904ba528c41a94b6a97b12f49b054bba88e37daa57c0c1034a08cc12094af042604d433d81ad031e016ca5a94a3106a0694a5b8df296271b5436b8b4b0782) (ReplayFast.packedGroup 6 0x99c1f886418c3a517a31ec9d705e634fc10880c10cb2002436e89d705da5214a6980a90db21b5c320863d1b963984a6b82b303ae0844a4280a92932372c0c780c1017a016c11283470796367c96687b28c7b084406080bd01721b54122863d044a5324a2d803303ae1874a4d463d81520844a4293b7031e016c31e80af0e7220d43da873310a61d9436a8347079e0f2c31d877b17de04ec0db464181520844a4293b7031e016c6da8ea51d2218f631e86411819275e10880c11a7e1964004948501521b5436b89d705d630445f88b6b1812097c6d68e4d027a04ec1e38db31afd275e1089485018234fc32c800929a61b740d980a9031e016c36d86d9289e0f949f08db500fa057c0c482b713ad513e9db86d70f2630445b58c090c8e526475253e187ca3a949f084b70976513a9f0c3e5015236d41089485276e063c02d8e91815e091439b8e09108a52ac6c48749068e516269fc6d91a7e19aa70ed3e11d9612cc76c4dc98e6602ba69fcdc929ba0a0413e821104a638747488d3f03ae52ac02783850409537e9b88e98a9bb0844a68d48529a1372610894851b9253461298e5e9b931b6410886dd290a372415b9371018219742f6865f036602a49db818f00b60afca6881af29b253741f28dbd1b7e12cc3c954dd857e1b6410886dd290a372415b93710cbe02a49db818f00b61b5436b94d907ca0e443c98b6316d211cca6dc2531da93726108948501521b5c08294d904a63724a6b8e5ea9b3094c75154d787ca0e4452a54d3a9aa0b0c72654d1842202a470e8e9129560d740d854cf819e199c6ec54c18daa12d425c8e9929774c0c74b54b9a9720b3c1688e2ca973391c1668ea4a96f4dc46a147098e123b4273fce7f1d6952d62f9844aa96301bc7178d1f007e057c04354a38bba39faa4fc6f307220fa41e654898c3a2e42a2ec3910c3a153c5c854298a9e4fbe30e93ee842308446be82411b35500e36a84b7097652e29ebc27d04ed355630e8e4c8e4706a40d78de084233554391821101820904751938d1be520fe42b883f0ced355639182110152355474e93d704823b929ebc06f06a20b340c780b50182016c0d494590e9620d43c0823904663764a5882fb03a20e449b5c27d04c94b36422874928b13a766e281a91b4535561dd80a90afa070c0d84723842202a406080b90daa1a3c34186d70d1a36ac6e9938d03520db47168e3f0e462c4c2a78e372606121c71985290066143c13d8e2307222c441e28b8c96271b5436b8b13077a0f145ca47238422374c0d48e3f01824e34716868f0d060db40548dab01721b5436b87231c4609ec01984871c6e153c6a6c6d50dae2ca45fa83c716c51c8e1088dd3035238fc060938d1c5a02a46d586d50d061b5c346839116de2d8c2a7857f1c6e4dac5b042118e4650a410846458182511a108cd4d04221c8c32281af1c7e4b34a0193d7015236ac066818f0182016ca2c8db30e96057c41a8d1f0e72523c0578e230596511c7234d4d8e465124322d4290c891c8e6a687230c89353639180a90422063c060805b1b5638b407294591a9a36cc3a48d1f02b605744228d550f664d8c74e8e2305924e561c883ca8e4702a410880cd031e03043918dab1c5a01bc6a68d1f272a056c0ae8d5526c609f474e8e2305920e44a2493eb1bf6073c132877d10aa1d9c0de54499c4a094c7214e9da91e0a6c74e53959a9a347c0548dab019a063c06080b90dae0ba41c88e2304f6523c0ec8e9da85e38926a6c0a91b5601bc10880cd031e030405c86d702be06dc174876b072220d4711872f04ee09f401c808485d30394037939484231b5c108834707b20ba4391c3511a9a3a7470680a91b6a039403780cd0172016c36a944900d21c7c4298703002a0fc424387231d31512605a80b9006e00e401f8d2b28223a52391c0a91b6a01bc066818f00b601a438f872310a621143818769002a06e41fa94491d293a7606080b90dae072c0e8945c9c1b06cc05481b11c1a3a5422e85971d3938360548db501ca06cc0d880cd031e016c706811b0e8a214c3b281b9289302d405c815d02be357c695804d2823129c04c4e0d817a14142cb8e9d0a1a383474b4d4d81521b5c1a383d906a236d407281b3036203340c780bd00b6056c0dc8769108a1c8c3a48d4d023614142cb8e9d0a1a117474b8e951c1b0fe42234d4d8dba1b6c0d980a90312056c36b834707b20d446da81b10afa033402d8069007a08e470694a485d31b5c108834707b20334054818f1b5638b403780e506960ef41e28e2905d2056c9ca42e9815236ac05a80b90dae27f40ae815f1aaa347c0268127013238ec2538e2f08ba2df2108c0cd0152063c02d82110c8a36ac03794590e8a1d2c42988350e521ce46a680af05d237ec1268e4285d302a46d5806f019a02d406082e91c4a4fac17d8d1f04fa00e4a084d4d81821b54347868b0d06504c9668e471c7e19740d7836d1c5a2c4ca2984731c6e4c0c2fb4645815219141208dc88c8b063c11c80cd00b601bca2c874b106a1ce43b8864504663532322c64504660904a5a541182be02129fdce6129023882322c05b031e51643a588350f021dc439c806f019a02d406081d1058e02bc10e85d505f6197413e826704ca528c3228391035e3a926a6c18f018209740e882c7015e08746ee85d50427197473d42118366)))) (q (q (ReplayFast.packedGroup 6 0x121c41a83f107f61f1421d84531ca136360f6818f0e66214c3b28d8d03721c8a6c6c737108a1d24054818f00b61b5c0d88d8d274f4e9ca2c4d8d9d46084406080bd01721b546cb854f1b22121c3b783fb1b19275e0548211290a4edc751818f00b607b43228ea51c9a0b2c05780c1017a02e436a84870ede0fec74a413783da191421880a9042252149db805b0daa1a0c346813b026e513c0d981a703520f2c6c485291c9a3a9428782cb18f618744eb544f8f6606bc32287b3041e10c410894850daa1a0c34685291c323a361658d7f1cb6143c63d864918fd38663d9821304224eb40ad81ed1d4602a4a4293b7031e016c0578737108a1d24a27815f1b0a35642878e8d1a764fac1248e189b0b361468893eb049235e2a27c18f00b60f2c6ba8e098a1e046a3d9c15b03da3a8c322821301520844a4293b7031e016c7268ea51bc20b2c0ae815f015e357c695873527d64d8c42a8e0904fa1c1c3be87b2a88b02a41089485276e099413481cf1c42386430e94caa6d73a8c32282110152030405e80b90daa5044243876f07f636e297fc48909053b566bf8d111af24d8c73fc1cf26d5356602d811a83db02a41089485276e3a8c0c7805b0c8a3b1c0578739106a202c39b88450e921ccc42987651cfe5044a228e611cae3b546eb92ed259a0fdc39a88550fa61c1c39988530f7a3a8c10980a9042252149db80b50172016c0ad815d27d635646ff804d007a4bfc04c8e510912114c23b8417027207b400a54458c8a39fca0880a9042252149db8ea3031e016c76380af0e6a21543be8391289e099413e9444a89f19141088431018202f40e5868b0d0617c41135445842650a605a80c105f55046108948501524f8633d936185e2372a23ec61d08f94bfe05a80b928214b360548211290a36b40c7805b25994bb610894851bae02a46d6818f00b6348c0af92cd9afe516417483bd036d3b560c781a91afe396c28786f30a9e162a763c2c9298939fe751864501520844a4293b7031e030405e80b900b61b542338483090e12549b884891cfe398472882d10ede02ba73fc0331d4619140548211290a4edc0c780c1017a016c16480af1cfe1dbc75d8db90de60e442be84310d061b5c3468529298636323b7c737108a1f0c1f8803300b6114c3b7843c9cff02a41089485276e3a8c0c7805b059202bc39b88450f86030405e8ec703521dbc73f4ec781520844a4293b71d46063c02d82c9015e1ccc429871f1d8e3b546f24ec785923a8c0548211290a4edc02d8ec71b1a34446b8803f27cd3b1e0548211290a4edc751818f00b60b240578737108a1d2439988530e3e030405e8ec71b723b5601f845300d13b1ea2c834704493a8e322843104225214054818f097612e470e8dcb1cc2083c77393711d4a06a46a183911bee367c0af82e88c8b19141094df38a0a36ce072811a87971c8c74f81a71bdd084e10880a9031e030402d83cb1b5e084c73281af0012360473a865d298e03942ea8e791cda116425c850f02364bfc2204213842252141e58e49015236bc06086dd0db61b5c1c882131bba39eca638e791cda116425c84b31cea39bc0d493711bb2062469289f582be27d2109c211290a0f2c72480a91b5e0e4406086d50dae084c73693031cde531c73d8da38c3a1bbc5d0447585920e440088013028a11d4135421381520844a4293b707963924164818f00b602bc39b88450f8602e436a8e7908b2084c21e83f107ee525a109c0c10baa175c109463d806608921e5c0a9042252149db818f018202e402d86d50c7a0f2c32e85d50bda368c1618df3035236cc0578737108a1f0c74e82531dca366c9ec850f1daa110c1f884869d3b094c7634db38db20844a4280a90dba1b5436b8db31b7a3b0c7298ec7096a0e4475e940126e24b7c14082b71d52117c52b4db38db20844a4280a90dba1b5c25c84b31d3a396c7728ed1072211649b88d3b056e36ca6f9c63d288936ce1408a569b470f2c10880c10cba17b42ea863d015252149db818f00b61c8c6d18dd71be6379c6f782bf08b212e46ba80af0a1e52426d1c63d0e460f2c10880c10cba17b42ea80a9290a4edc0c7805b034e3624a698ea31d2e3a7c22c850f09721c5c22043cb8c7a02a41089485276e016c36a800929a60f2c3918db51d4a393474f8d8901ca50a44eb43cb9b660844a42800929a618f405493b7031e016c36b93611d2602bc1e587371b46375c422839116de2da43e1861d25993a4e25b8e92879706a431e821100125214a698db326c202a49db818f00b602bc39c88350f6a4bb43798e9d1cb60e441e583472956091470c52ed81520844a4293b70012534c0c7805b015e1ce441a87b51b660f3c1a383cd25da0914a6452ed815208441c894ab25d94d860548211290a4edc0c7805b1bee52640d48ee726c202bc39c88350f6a0f2c122935c9b67016c05482110c7a0024a4294d307ce36ca966ce930172016c36a86f30c8639fc0d48deb2606121c6f383f107f610f42298de49cff02e402d86d51da24c0c2438ec307e20fec73f4e938daa500c25e84bb03521c22748d3031da136cea4293b70daa1c8c6da8ea51c9a3a7c6c480e513ae18742a78d3f8df6325a4ebc18f298202bc39b88450f861b5474c8e9326060d1c74b850f28191ece10894851c9a02a49db80b900b61b5401e81cf002a) (q (ReplayFast.packedGroup 6 0x357e23a847c9a633a5c1c88d62952b19140608211026e111c0d792ed290a386474644478c7a04dc0548211290a4edc0c780c100b61b5c322844725da083c1658d7f152a34c40a08755108a1d249d34d31842252142238645018204dc976820f0596375c10993ad1c96056c6ff44478c8a084410981371b1a18f40549485276e063c02d86d5015e1cd442a87530fa6357c9d6820f088e050400880e51b1e35fc9818d84888f02a41089485276e063c02d80af0e6a21543e9863d04261b549668d312606111c00880e51b0b11f46c844478daa34c49818213259a02a41089485276e063c02d80af0e6e21143a4873510aa1f4c31e8d851aea37ac23e811b0a0a111a6c2c6d52606056c0548211290a4edc0c7805b015e1cdc42287490e6a21543e9863d0426057c6c28d590a0a111c23e8e891a6a4fac1248e14888f02f41f884469a63056c09b82131bce3a140af8d3127d6092470852cd82b60844a428dd71c9637fe0af8d2327d609246ff4d5f8e7220d4405873510aa1f4c3be8753276e063c36a8d5f0286050400892cd07223a5c752930308fa3a62966c739106a202c39e4d5f831e02d405c86d502b61cf46b492cd1d2e3784981815d02be3a646af8d2b0c3a013423d848901314b3636a86d70722358c5ca8b9126060f0e37983c29ad337dc7529365072209f40a2800f04c91cf67268e5b1cc2161e37985868e471cf4057463d826e084c0548211290a4edc0c780c1017a02e402d86d50e46069c0d487b325da07b46c680af0e721cec41a880d0f6a20dc322863d260635a41c88da31da21bcc1e683d1068e1c0411585d50ca1368e1c886d71b453a4e6cb854f1b2135a6773854f13ad18f6a4281ed07221b547658ec30a9e1bcc75e83d1090e0d1c31e4723826e08440c780c10daa35a40d7872325da4b349af8e7f2606531ca26839126c60ba474953639b3e12dc6c84e7f835e04dc0548211290a4edc0c78de7272639fa9afd4851ca6531c70c52eda5da0b241658e97298e3a92976d4851c9a394ca638ec6a59b1c8c6b481af026e02a41089485276e063c060805b0daa02bc39a88550ea61df473f9303298e3b54966813f001e039413593c31b3d4b366b487231daa1ccc4298765035e063c1c881b91bc13b5639b88450e921ccc4298765035e0844a428e4d259a375a73fcd8f1ca63a5c07294788e471c8c3228e7f1d273a4c6fb4e7f8422521409b8e19015a04e409d815b042602a49db818f016a02f402d815d02be39fc25b94011b22359c69a8ebd27d64d8c70a827d007a073c132877f108a1c2c3a480151ab20fc4751c505088d39fe0af80ad027204ec36b89d726ca350c239846904fa0a945c082691c424eac3bf88450e153866a1184b71cc11c8e6b481af0422521470c87231a8f3b1ca4847239ad206bc70c813b02b604dc10980a9042252149db818f016a02e402d86d5015e1ccc39a873710a62154422871f0eca1d4c3be87d30e923a346b193031a8e37dc3918deb08ea187423c82690912020c13e809d1a31351e09d815b035e084c0548211290a4edc0c7805b02ba057c6a39459068e06f473f8ea30c3a0fa474c4ea381520844a4293b700b609aca2980051c1a01a273fc3e91d49351e6a38d1127d63b526b1c15b1bce05740af8d631a624fac9b18e7f1c213a360548211290a4edc0c7805b015e1cdc42287490e66214c3b282131c9a4bb49f594be9c33056c09b82130422030432e94c71bce057c69893eb28ad35a609b821301520844a4293b7031e016c36b81ed1b1a06c4322820f059602bc39b88450e9235a49d38d969ad335a41089485026e07b405481b10c8a083c16582131b1a4edc0c786d50a9e38649818deb2782364270cc13701520844a4293b7031e379c9e08d8e9ad302a41089485276e084c09b8d8d031e016c0f681b10c8a083c16580af0e6a21543be86d502b604ec70c8d691d85386609d815b01520844a4293b7042604dc6c6818f00b607b40d88645041e0b2c0578737108a1f0c39a88550efa1b542a78e19260637ac6c8815d02be359c69a93eb26c609f4a224e198a9e379c75e8d9b82be50026c6c0c10daa511ca5e8ec3299a3a426b4cdef260605740af8ed11ad234ec30e936304fa09a24ebc6d526bd1ece36a8e971d3e4c0c2a78e9883db508c2a78e5a826f02a41089485276e063c02d86451d4604dc6e58dad26d60b2c057413783da191410894850daa1b5c6cd81370f662e446c681af1c9a3a944eb861d1d31363636a8d9b026e1b5c3d98b91172a191421880a90d161a0c0d8820f0c8617c45c747b39b3604dc0f6818f0f6636340d7872305d236226c6cd9b1d4619140548211290a4edc0c7805b0362083c6c680af0596513c0728d7e9b1b1ecc6cd8d8c8f67366c751864502721ecc0d7944f1c31366e0f6864508620844a4286d50d061a340d981a703520f2c7268ea513ae3624294850f1d3218742a78c7a826f04dc0f68ea30c8a02a41089485276e063c02d949b1b3602bca4b84310daa1a0c346852903623a341074d9b81520844a4293b7031e016c399873510a6215438f87530282000c072806908b2366aa4dc13703da3a8c32280a9042252149db818f00b604f46c680af289e525e0d794919c9a0b2c752544f84225214054818f0172016c36a81b1041e0b2c6bf8e5b0a1e153c6ac8e570e96) (ReplayFast.packedGroup 6 0xe4448186f317362e8431c8e891745240e76a87bd8daa01ec054870d81ba3834243421b8dae2e6c10b83d083db02a436b81ed043652149c88e4c843707b410d870d05ba0b4c71682391cc91c3610d813d00f61b5436b8902882f18ec31f93e3027628c21f3c20f1d49086e0f686d5027a4c0c74694bd033a01bc02d8e611c46393416783e71d5a1c3410d43e783da393416b939284371d2405486d707c20d1c9df8d7e83db04f403d8e8d297a0674037805b0dba1b5436c821b057a120c24384890066007c1f883fb07ce521416a81ed1ca2392401f8453019e0f2c057807d0e660adc42987290f7a022420b8d1d0b6e08221f3c13d00f61b5410d848700660af436b83e705a609e46ff8ee5a6e24eaa6ffc27d1d1a1a0c36a813d26061a2c2fd807b090652f40ce86d71daa1bcc9b88dff17422e6c31c84bf174537fe037805b015e1ccc429872900f61b5424184890276022ca108d1f1a4a17746ff4ed59c8e1dbe11c8e7a87cf3a3473083e7018e0f2a10dc13d00f63a34a5e819d00de016c36a8ead0436018ca4281ed1d8e02bc96f8e510ede121a756c07b01521b5c06280c7079609ec70ac0250185086e74683bb29721b5409e807b297a0674037805b0dae02bc39988530e52086c1f3890384f600cc2434485807202221f3c6f31d1a52f4037819d077652e402d80af0e66214c39486830daa04f4981868b0bf601ec36b81ed1c4617745cd813b079600e497f8086843701ec03786d50dae398413b827b04fa00cc0ec84851c42122424d803d0112350a09ec54f120604f474c82e105ae4d7209ec54f027a395c48182bd1d1a3b64a5e819d00de016c1c886f304360b5473780cf015e1ce441a87b507ce0f3210dce8d0a9e3b64379813d1cae0e4471b8ee507761a3c34186d706da2c7a09ec903057a02ec746854f1db252f40ce806f00b60b74a1c82d31d3238dc73786f3019e02bc39c88350f6a04f477283d0827b3a34a5e806f033a240c15e805b0a9e0b4c73780cf015e1cd442a8707017650e471b8ed905ba3a6437980bf027a37fc2ea93f925c23ab401f844b089214141f88015043650347494dff815e1cec40688370cc61942481ce8d0a9e3b64a5e819d00de02a402d8e151cae0b2c4818e991cfe02bc39c88350f6a37fa73fc0cd019e3b546f549039cae1b5c1c886f3120e240c06180dd1cfd38562a78e149bff02a436b8dff0596067436b83910de6527c4838903079a37ac06180d907ce39ba70ac6d700f23852772c3511d253856a1c827b1c6e07641198e149b9f01ec36a8487004e373c32c4e8d9d1a3b9416c82e31cea08e471f4ee59d1a19643338e7504a63b92746ce8d05c60b6415e80bb0a9e067403786d526ca4c0c2419371092a121c1f893ab097e19542ea93c3279338cc11c8e6ca787016c25c870d274d4eae06780c71a494e9e02d87c3087a114c71782391cd14e4e724936b8472388a9b2c2e305b24d7673792cd847238da744c6d51d113b569ce8e6e9d1b153c05486d50cb23a14744c07b090e009c6e74e858cb2199ca6d8e6e9b371b5c03c827b004a366a73fce6f1cae1b7436c86d701b6035c6f58d35056e392e14094d69b9f1b5403d8dcf0905366e36e86d90dae01e413b827b018607646cd4e11800601a2706c027018537fe1ee8e989bcb09fc0824dcf8986030a6cdc0d70575363e36b807905be09ec01986d5090d0846345868300f250e416f81378bee1972054c0c1015204dc06780c7042236bc68a9371288e50426c6cd9f01ca016c613c50502352e2e32c94c70cce39b2108c1c304212a56773850f1b3d1cf63468683086214a436a8e4d1afe396c730850f0de631fa389d3711a75191674f8d2b0a9e537a1e5ce5b1a46153c9e442e98a1e2e2a109c6671c91084609b80c7019a0844a4286d51bae34649b88deb042637dc30e82e907760f2c2a7863d80ce309a174c137019a031c68c93711bd60844a428dd7042637dc30e86d50dae3784174839107ea2e446f2846d094e2e02174c137019a031c68c93711bd60844a428dd7042637dc30e80cf1bb2029405493b7017a1b7436d868f0d0637841c88d7501ca0ba4a378dcf030e075c152804f280e50cc1b342e980b600f40e7871304d5084e09b80cd0182533c32c4137842202a406086d5026e084c6de9303298e5042109c137042602a41089485276e063c060805b0c7a0ba40d381a925da363405787350e72215441a87530efa1f4c4058a95298e1b5454a93030e7a19146b180e5028a0e4474f8d31a7de3a62322cd9f0c8a3a9254acd8f1ca63a5c322c0e5088f0e440a242e98c7a04dc0548211290a4edc0c780c100b61b5436b8447035e4bb43228a951cfe4c0c6988d9b0ea6215439a80af26c651341c88b9517220ba43238df69b3705040a180e507223622698c0c1042204dc0d792ed015252149db818f00b6386476a80ae952b191422381af0c7a04dc0548211290a4edc0c7805b0daa1b5c0ad8a951a6235a49819363289a03941c88b951722051432387551bee275c422815f08d61c2c3a48d4328b22dfc9d5935c9ad3379c6cd8e1c9a63056c54a86450182084409b8447035e4bb431e8213015252149db818f016a016c36a80af0e661cd442988550e3e1d4c3be87d31ad234c49818d6301ca05141c88de11d32383423e8d85800e01a26b1cd891b22))) (q (ReplayFast.packedGroup 6 0xeec054868f0d061b5ca238ecb00ca38cc1b68d9f06a2232a717c76f072204f436b8e2f1b4639443778b7c9ca3115c2cb8ecc9c5f39447178ed905c63a12717c76f059201bc0cd805b015e1cdc42287c30e6a21543be8753027a02a436a84751d5a0b8c71785929ca339449ae876f059201bc0cd805b015e1cdc42287c30e6a21543be8753027a02a436a84750b26141421d845908ae165c76e4e519ca20b547568e851db13ab63b782c900de066c02d80af0e6e21143e1873510aa1df43a9813d08ea2e62728c4310d161a0c7288ed91d1b0b6409b4e518ede0b24037819b00b602bc39b88450f861cd442a877d0ea604f405486d508ea2e642c982d91c5f141421d859708ae3b825ccc0a900b61b542c985050876110c22b85d50cba165c770476f833604f403786d50dae1dbc03d9303090e00cc5cc8dff2872363c13d82d3279212ec76a4dff80f61b5424383fb0152119c09a86dd0db6508c72884bb08a639849b88dcf0b36348c0c482d91bae057c72483e513fd2e6636a80a90b26141403d848707f60fc401993030776016c36b8b992872363c13d94b905a602bc39b88450f863b549e4805b0876110c22985dd1c5d2e6636a80a900f6121c1f8846700b6508c5cc87c3108a1cdc05782bd1b9e3b1a3b7c13d015208443b78dff0976387425b8e1900ca01e4a1c9413047239bc1698e329bff1dbc168819b027a01bc054805b0daa02bc39b88450e9237fca428df31afd3966a4283f7173302a402d86d50b26141421d8457173137fe3b7813d1bfe396409e819b05a201bc02d80af0e6e21143a48e8d1d4b02a402d86d51afa37ce6f985929d1b0b4402d80af0e6e21143a483bb01521b542c9850504723a2602d94a5023e360271dc5971c75396603c80a90dae390e169827b004a38ce06e80c29bff0b44037819b01521b547118dff1afd383622185050b251dbe09e82111cc201e4a1c8e4704261dba6ffc59301ca0d445bbc5052819084e73080792872391c11993fa8423066c037805b1bfe521417194c70cb2394c1088b770f86211439b80af0586084a6ffc0a904362e849c942118e2608447294713886212cc3894d8585860b347124d1d8daa164c282819b00de2e8471181ed1afd2e8616f8d9a96ef1b5405485930a0a016c5bb83f7088610ec2ea84570cba0b7c5ccc5971cb12dde21887138422395a10dc2d9288d07b60728351281904f636a8e8d027a07b49818ec304361c4c3de8e9f278a240e77382cb097601bc054805b0dae02bc39b88450e92240c71f82e107c20d1ca2c8d968f7b1c4c037819b0f791c4e06387128f7b3b9c16586d526063b0c25d807b00b602bc39988530e521ef473a93710f6634ea3dec6d526062e647738ec309760b2c02d80af0e66214c38f8737108a1f0c3de8ee71d8612ec02d8e3f0bba361421e421b827a07b472d807b287238fc5bb821a97331b549818ec308a64b7c75a4b7781520b4c38641ed9d1a04f47738ed103da033406780c71bde39d469d939d1d3e11b472d861d07221b5c0338b76946317745cc446d85a6523a0f6ce8d027a3b9c76884b700de04d4054805b0dae07b474f846d1cb60b2c5188e3f05c20f841a393c727a63a4a518c13d1207086c322c0a9273511b605486d7275107b6746813d1dce07b4a428da31cb50f36135800f027d07b6746813d1dce12dc037819b00b60b44057873510aa1df471f81ed1cb618741c881d104d507b609e8e3f1d1a3b9c25b806f0336016c16880af03da086e11c8e7483db01e439a88550e0e1ccc4298729027a01bc02d86d705a6523c13b827b1a7609f40e58039090a02142368139002904f674680a9027a07b410d83cd1206031c32282e10e1a0022481c1ed1d1a04f410d83cd07ce0b2c03d94bd033a01bc02d86d5015e1ccc42987291206002473287b30c89240e09e821b0f7b02a439dc2d50e190f360ce806f07221ef416a8ee500f61b543de848707f60fc401982d50592096c98194bd00b61b7436c86d7015e240c39b87390e761bcc4228835101a1f0c3da883707a20f349b882b714ba2e843288a3105de39b25d0c34700c617541144a3180b6194421e82ef08a639a23dec06300f602a43de80c501851ef6164825b0daa4c0ca5e80a900b61b7436c86d7015e1ce441a87b50f7a240c37983cd26e24b7c74482b7174629741778e6916fa114c7364903a97a0b2402d80af0e66214c3948e7b00f61b54a5b87b385024bfc242421b83da04f4746890304361ecc063864505ae3b923d9ce8d027a07b4481821b07ce01ec36a848707f60fc415e9303297a0674037805b015e1cdc42287c30f660b5c9e493c30bba4d3a3d9ce8d07ce016c3d98e2d29463a5210dc07b0daa121c1fd83f1057a1a0c981868b0bf652f40ce806f00b61b5c1c8821b015e031ca0094b70de62e6c2ee93f484370af4341868b0bf6067436b8739106a1ed410d86f307a22e6c10b8e330bae390a10dc739106a1ed439b88450f861a0c34585fb297a016c7238ecb1d76086c229857f0875240e09e80a912061c34772490383da3a3448183e705961b5409e930300f652f40ce806f0152016c05787330e6e214c422872914624f249b892df0906121c244802707e2030c9d380db0bba52c46e94a318f7a04f2386c07b0daa1c32481ce8d0d061b5409e93030d1617ec0f680a90dae) (q (ReplayFast.packedGroup 6 0x11d410d899313ae4c0c1b6936316261d14a0983511696191c5a347459b1a166c3a28df7142b214c9b249d78daa04e409a86dd0db638749b892df0b36165c0c48ea91ad23b0422e8a1493271b540548139026a1b5c21884bb1c3a1c3496f859705a62e74a4c8b7488eb1b5410d94bd1dce12ec25b8e911dc90f0e0cd806f00b60f0c10d94b9015e1cdc42287491d4a0f0c0cd806f00b602a409c821b297202bc39988530eca1b542c985050d1e1a0c0f6859b06da35d458981bc878704e405486d50dae086c1e18e3f1c8e1bcc06e8b951326265c061839129250f0e0cd806f00b6086ca5c80af0e7220d440581390daa1b5c76a8431260611d44eb839117220f0c5ca49d780ca02a44eb8e3b9cb6037497f49d780ca066c10d81390d161a0c71d8505296911d60cd806f00b602bc39a88550fa61df43a981390daa1b5c10989d701ba0e440e8847508ee23cc0a182650912020c0ad827d013a350a76ac13901521b5434586830dae17ec77293ad0bba261c6468b8f19260e44379863b1cb63b5464753ad82721b5436b8ee704264ea61c893a78de22e529cdc7c1270321543e952ff80f20b4c061448380f6120a708ce1102893b9636a868b0d061b5c7618ecb0bf61bcc6498b95192e264c31c83911932394c76ac2d30dae01e413b8ead85f2030a74ed3ef1c9938ee379858a882f388c2368d1e827b34ac2368e4c827302a436b813d0272105c06680cf1bc24d6c47d441781521b5c20b93911d5a105ca428e3b02721b5474b8e6526062e04a69944d1d393ab620b813d0b363ab49d68ebb8b2e04c2756c2e71c76105c16a8b8b01521cec09c944d1d75105e36a813d0152164c28281351daa18dc7568ee5082e166ca16934f25fe08e46ee53658eca06f297fc06f00b602bc39b88450e9208e46c08d5981ca3562772c6451d5b3b5431b8e3b02721b5474b8ead2606513276ac13907ce3b541f38ee185ca02a49c04ed5827a04e436a80a90b26086c71d850500de38b474b8e651bc24c0c5d0943b03223a646c48e4d1d3a11cc07281d11ab21d143a58853106a1d943c081b9027609aa75dd2ed1d393ac62a085249d5b52e474ec13d0daa02a42c98505027201bc02d8d8901ca0664746c0af2796046a736c0af0e661cdc42988450e3e1f0c0348007087504de21881369bc3166c6f041378d161a0c09b4e3b886204f40548de69c5f04d4a164df381ba27d26f3c6d50b261a0c3469424939f12ec21886d50152164c282805b139e0fc41fb8b7927f239442204b798daa4dba4e7c4bb0daa02a42c9850500b610ec22184570bba38ea20bc2c5059e389209cc13d01521a3c34186d7077604e406280cd019e031c47d876f0722273c03a841713ea50042cd8deb1bce374c0328e9d06da35d46fb8a3186a227ee30e8b18882f04f409c80cd018e273c03a80cf11f61dbc1c880c5015227d49b8841693eb018ca4149cf8b36346220bc4310d161a0c36b84170bf6166c6f58df71ba6187451848fb8b3637623b7c59b1bae11b468c44699cc211b46a144178d161a0c7464139827a02a436e86d50db21b5c3b7825b072211a4233807b2606120c09c88fb082e1cec73694011d5a3b5403e828113ae191c15b8a5c882f01ec36a813d090e4c0c054802704b604d436e86db0db21b5c20b8e9d1cda500403e82810b360adc6f3818902be273a20bc07b0daa120c9818467026a1b7436d868b0d061b5c4eb85fb280201f42cd84bf1ad206244fd841713f923ee09c813d08d21dbc1c884bb13ea23ea52bc2e31b9d27d603d86d5090e0fec01380a909060e4412d86dd0db21b5c74e93710b36165c25f82b713ea2e745bc8a5705de2d6a5cec45708a63ac24fac6dd0db604d40c486d71cd234946ec845313e923ee03d86d5027a121c1fd8483026a1b7436d86d71d76126ca5b84530b3637dc0c489f482731b5409e80a908d2164c282807b090e0fec1f8848309124c0c3b782c9033601bc02d80af0e661cdc42988450e521f0c3a488fb1d5200fc09c8ea50e7639b4a008281011104e6234807b0daa04f424383fb260602a41f885930a0a1dbc164806f0336016c057873310a61cdc42287c311f63aa401f873510aa1c1c39481d1002a04e4a1048fb80b610ec22b84530b2e3ac2234c76f0722066c09e806f0152016c36a8df30b26141471784691d7a01946c880e502361d143a5874910a620d442287650f021d5409f88fb0b3637ac0de815f07ca34d4737807505aa38ca5c0c2e3298d23ee6c882c9077602a434786830dae38dc1b681d106a209ac4658b1f0c8e08e476c8e9d1cdd11a609e876f1be602a41c882c9033601bc36b84b708d211cc5c088fb11fa3b847568d8d0e8a1d2c2cd84bf0982214c41a8df7173a030c3b2878105aa06f413482ef1cf53ab61718eac9dc30eec34786830dae3b761b6939e9dab1b5c736859b1bce3b361f28b689d5b12fc32c4e9d85b238ca717c431096638749b28e849be71dbc164819b027a01bc054805b0daa02bc39b88450e9238bc6d18df31b2138be717876f059201bc0cd805b015e1cdc4228749027a363475682e3298e3b3474e8e6c9b1b1b540548d8d0b253b3616a82e717153ab636a813d0152164c282876f059201bc0cd805b015e1cdc422874907223a940f68d9f1d5a3ad611c82411cf13ab616c8eac83db066c03781ec9d5b) (ReplayFast.packedGroup 6 0x84e9d187c08423084c12e82110986083c004847b0472504a261cee10423097410981390daa1b5c10884c3297a11ec3be839117222e543238ee70b3637dc1f28b628efb097426194bd0daa51341f38e9f260612ec4eb44c384220974054877d00c62e041718dcf09863a5c2598e98898719640548dcf02721b5436b83911d0a2e44479846b0186130c5bf477d8efa1d144cb477d84ba084c054877d05c62e2c6e784b31cdd1df61098e650e8b04e439ec68f0d061c4e1b6898c8423097410981390daa1a3c3418211297a11ec2c384bb096e386403c94390cc2166c4eb940326060db474c870987ca3532330c6d50e11161e730807928724e2a23dcddd1cf5084612e821301522e84726847b2846119c25a82111cb511ee25c87131bfe396a13fcba11c910976109825d04fe11ec0048c7a88f73b8413fc25d042604e4037805b0daa11d42c3948529a602bc39a88550ea61df43e989890cc21ecc13f83e71d2e4c0c74c87450c3a11f423d8011002612240a0826702b609f41408d2b01ae027213fd4d308ea01bc36a86d7072223cc0a28143001e038c072815b04ca09f4140827f2802358c39e47b38cc2262423a806f00b609741098587290a534c057873510aa1f4c39988530e5204e436a87bd07ce264c74c807b26e21ecc69547bd8cc2262423a806f00b609741098587290a534c0578737108a1f0c39a88550fa61df43a9813901521b5436b839117222e5447981450286004400780e302b6099413e828104fe1cf422386431c1a1ef239ecd6f1a8638840298a928cc3262423a806f00b609741098587290a534c0578737108a1d2409c80a90daa1b647308e4d0e7a2e742c98b470de619ac72f866119311cf62c394851c9a262423a825d0426534c09c80a90e7a26365898d4c8e7b521403786d5068e1cf46bf859301ca2dda4c4c47500de016c12e82130b0e5214a6980af0e6a21543be875329a253641718063027201bc05486d50dae0e444798145001e099414080c301ae50f22c3c25d132e11d4037805b131252e40578739106a202c39b88450e9204e44c68e471d4a161c71f4a9381ae025a4c6c23904b9262623a825d04262634a6a8988932f08e4716498d84ba084c4cb936a88eb066c0c88de108e9262609c806f00b61b5436b80af0e6a21543a9877d047238b41c888f3028a050c007815b04ca09f4140827f1a3e4fb46fd425d842604e405486d51312263473d80091c4a09744e989cf1c92187464b823d1cc650d49f849cf85ba366a12ec0091c4a39ec36e86d50d161a0c36c86d7086217742fd8c8d171e08cc12e825b0c3a097c7378a9326e20ada12ece4905ba09724c6cee11313084c09c806f00b639940cd8c8f1cf60b4405787350e6e1ce442a8845106a1d4c3be87d30e92202c4c489d3131a52146af8e48931b399473d819b027238945cc85871ce926261098e65033601bc02d8c8f1cf60b440578737108a1f0c39a88550fa604e44c694851c9226241e184570f7a165c739498d9cf6273c4c64c8f842639940cd8c8f290a0b8c5c58e491312116473c4c8f842639940cd813900de02a402d86d50dae361471280af0e6e21143a48ba11732521c9d38e7493a71b544e94c7b84724d3a5ccc0a90daa164c2828e88932f02a45d0498d88621a0c34585fb0daa39947128e7b1cea1bcc2ee8c92931301bc02d821329aa02bc39a88550ea61ccc429871f04b604e4a438e108e7739d42878d80878739942238e7a842704e405486d505ce0f0c03182d5042626249af8b8b0e760f9c06e80c3132e191c4c6473b827202a439d498985aa10c4386821b1c39084e1098e2f273a166c23a421387860b5405486d707ba084c1e182d5290a018c173813900de02a402d8b8b25da02bc39b88450e92240c6aa873b0c91240e1f380dd0e1a3564061473b8daa1b5c64746498daa398472686f301ba265c06144478daa1b5c1c886f31729084e1e182d5290a04e405486d70862084c1f083470436083c32484471bce240a223c4310d061a342be8529088d19261e180a905aa521409c806f00b635fc38682cb1b2202bc4c993810e69111e03786d501ca143c63d8c7f0c925032109c3c305aa521409c806f0152016c10d8d47015e1cd439b8855108a1f4c3e18d690426111c3de873b131239441fb89931731084e037805b0786521416a821b1a8e02bc031813901521b5436b8c8f042535a672683e70e1a264c74c42138e7220d440581390b0e084a6acc7451d31355616a948500c604e405486d50dae2d1c2c98b9d191f0e444798e32973b141402d8db31afd2d1e36a86d71d86396c77393030722522476844478e6e21143e1873510aa1f4c3a983c3290a04e403780a900b61b543de85930a0a1cec21d89890022111a3dec13900de3b9c72d87bd1da2264e1fb847c9207240c72d49898e6e21143e194851cb2395a23ac19b033a3a7a1e1c0a90dae4d6c09c80a90daa0f0c06e89890436513423a94ba93130f0c03780a900b61b544c48e9f1bc2064410d8593297214140578737108a36243a48d5893130f0c06e813901521b5410d83e708ea3a5c03293031d321d1406182d31d391d1636a80791aaa263223ac3e71c5a1b5434586830dae10c42ee85fb130e26246468b8f1926030c31d82d3191e393417b825f15250f0e09c80a90daa1a3c341819b0786))))) (q (q (q (ReplayFast.packedGroup 6 0x84452b813d0daa4c0c03d813901521b5c22486d500f602a436b83c3027202a402d86d51b5e35c49db8dcb019e12ec0578737108a1f0c5bc83f107f636e4229843b0a0a143c2c98dc488f7047409b86d500f602a436b82f1078705640188486826f04e433d813708f652143b7813708f6521438686d50dae01dc054815901ce037c018811d0e963b1c1e1805b0b0e3af46c88e5700e218f405794bd0c923b4231ec06300b61cdc42287490c79161e09b847b290a1c3436a86d700ee02a40ac80e701be00c408e874b027219ec2348ec70786016c0398587015e387425a84b71dce19262c9859b0a2e04b22c3c1390cf65214320806300b61cdc42287490b0e1874729863d9d46046a2c3c2531dd511ee08e80a905e24e3c23d819f032a07146ba447b823a0f0c23d92cd13a511ee09b94b9023a0f0c178863d04b6192423d84b70b0d1926a25827d00e61b5436b80770152056406f938f02b61d2c02d80af0e661cdc42988450e521d243248239295e021468f829b285d192602d8d810c92389231ec6d50dae01dc054815901be00c4011863d0cc116660cf8d70878704dc08e81390cf60f0ca42870d0e961dbc38686d50dae01dc054815901ce3b1c2188e1d00b6166439d8e571ace01c401d80af0e66214c38f8e5100d11cee36a86d700ee02a40ac80df1d8e04e433d805b00e619040578737108a1d2461385928b331c3436a86d700ee02a40ac80df0862387409c867b00b6166403980af0e6e21143a486410e76187454a811a8e77016c7048e5a8c831d146cf459980b6395c6c88ed100e2143c74644699cde392430e8e7a878710c409e86d501521a0c218868d08d204dca5c811d05e201dc3a586d50dae02a40ac80df0862387402d8599015e1cdc42287490c8204dc08e94b905e21b5436b80770152056406f874b0862387411c83c28b331a3434184310a521a2c2fd80731db2364476893f90a1e25e21e1ce6f294a360439d8073281904de09c80a90daa1b5c09b859900c60b8c5c08dbd00ee4e3c0ac80c301ce0f0a3b8c3510241166608e94490987047475a43c38dba1b6c261413781521b7436d86d50dae0f0c03b938f02b2008c073813705c6030c261c0db01ae063209bc431078604f408e874b026e0b7c261935c827b02a436a86830d1a067c0ca813d1aea164c2cc85248e9702a406680cf27724eaa261c3f7096601cc6c286d50dae01dc054815901be016c05787350e6e215442287070e924e4c26186419afa502408d44c38daa1b5c03b80a902b2039c06f805b03a2005401d82391ab511a675885928787047409c879085e304e4a364211a9aa534c724411d827219ec05486d50dae086c08e8db507ce01dc0ac80310c82047410882d31c99047610d80a9023a521416a83c305e1047609c80a90daa1b5c234811d00f64c0c224c4871b7a00c40ac411d88d2086ca5c81390cf602a402d86d50d1e1a0c36b87bd00ee05641e1836d004600c406f82d30986164c28286610e96187471b8ebd1b2207441a8844902391d2e72b8d7f033e18f2330c05b1b3e39847238ecb033e0d440e8877d08931d2c41a8771043a175422444c385a61b5436b80770152056406f81390cf6016c09e84c30c7a508c3308e371b2207443798351163e046412f874b14a620d417b877116ae18e410e463d8daa1b5c03b80a902b2037c09c867b00b601cc25b861d1c4635fc1a881190e9620d439c80af019a031c6eb93671a45130e09e86d50dae01dc054815901be016c7308ee70efa01c4a5e874b106a1ce431e80ae88d31b5405484690b2610c4341868d1d6111a6341821b0d1610c42fd94b9027202a402d86d5027a11a4233807b090e00c41f883fb268636e46e58dc527e6114c25d86f3087a26b43e188450e6e02bc06393711a2911a6341821b0d1610c42fd94b9027219ec054868f0d1a38743e983c306da14a4169846900e223ec30e93f91da2364437984c291f71b5436b80770152056406f813d1b3e2a547238351281a18f606680c70c791f4e341868b086217ec09c80a91b9636ac6e2870d01ba1bcc2ee807905a626ac06143c38dba1b6c36a86d707851c3609c93e085e304e433d80a91b961c3417844c38a1e320a234c6830d1610c42fd8e5b098611a23dec1390cf6372c6d582f1290208cc6d347b386a21c423bec05b1b3e1924723476f833e367c6c887458c3a35fa324c351023118f66fb93671a85130e73085dd1c4511a67308e231afe1bcc1a88b50882f0b3471143c380ee4e3c0ac802301ce030c06a80d9031909763df871e842304e405486d50dae36d4726807727aa056209ec19f0346365a09cc0a90daa04e410880cd019e04f412e93ab1bb24dc473f827f041e273c724861d0c7909fe172938c84bb191409ec211019e033409c827f027a097447d83c31ce9097609c827f04ba02a420b82d500c6240a12ec25d0279105e09e81390422031c13f80cd0daa1d146f08d2b07ce3a7c9b88d30827b0844067827f019a04f447d8e651cf61df473a413d815204e410880c704fe03343b7813d082e018ca4282d50c92396a20bc211018e105c066876f04fe11a4054813909863b940328e3b0efb1bcc10881390daa019c61544c38daa1a2c34184310bba17ec4c38c930de638ea13fc211019e02a410d827f1cca09761c8821102721b5436b806716e9) (ReplayFast.packedGroup 6 0x174164821b1a1212dc30e80dd08f634043798155060609f432f864f106620e442287b90e921e144f0447b80ee06b47194265823a01dc36a86d704ca06940ac802f08f61b5ca3b447b823a1a3c341836d026a1e9c234c0a919f21126670861d04363422132c475023a1a3c341836d04c90ba6073803484ef017402f8d7c84cb04d43d3807701521b5436b8cdd19f23354666805f059a01cc0ca83510436342425b861d19c2512ca40846d05a609ec13e8cd9198a00bc064804302724d0c23881ad16961bcc680411d841e11d4224839104ca0474a4282e9015234242cd827685d302a45c08cf50daa1a0c36b868d0b36333454b8d010a520ba2224c11d290a0bc2132c0a919da02a41328cf8882f075c1044265823a1124a4280a90daa1b5c6708ce519aa09941c8841707ca2e045b48b6319ea11c45ae8d05094e2d6c2288cf0889302a467680a919f2086c08e9485015234246d18ce0823b083c08e8474836b0b7c32e411d823a166c0da444796d630441e38b30836b02a467c80a9036a340213bc0a919c22a5c2238d00826f02a4684411d826e04746c2819b00de1a3c34186d7090e02e406082771c6e39bc76c8deb00be0f94068836d1b22516c1a88b09166a0e44323863b1cae4f5c3c94277890e030405c811d026e1b5c224827708f60a6c2348dd3282e3762234c27d0d1e1a0c1b6898d1b0a066c037846907ca0344a2d84730986161c6be805d0cc61e4a2c3d45b00be1e4c31d822f166a0d446bc44c39c8e08bc71044698d1e1a0c1b68e251cf652941f4858688931a3c341836d1b0a1b5c23484c31ba6375c6fb8d7506a21122261c98d033601bc1f280d128b611cc320805d015e1ce441a87b5098618742cc8e228987066c7238e6106a24e52234c6d708d2521c9cf4487815233e408e8137015207b424384c319a916661a885878dde2cd2261cd85033601bc1f280d10986391ca0981bd0ed620d439c80af00ba35f2261c0d107ca066c037805f098612dc0dd44c380be03441f2819b0daa164c28281bd0ed221143a48d9f01ca1dc2243c13701521b546848cd5152e34041f286f317e911ee03c86dd0db21b5c5508276882f02a436b8d0919c2335430e83911d9904de08e813700f20b7c36b827b03b207b4054941b19b90f0e0548cf8826f04dc0e1811d0d1e1a0c1b683c3072202a436b8cdd19ca335466683e506a22c221e1ce491c4608ec72f42658dba1b6415b80a919c2161c67241b58a9e1cf209bc0a919f206d4178859b015204dc68041ed815233920dac11d1b0a066c03786d50dae06d47118e251ba60e441f280d111be2da45b18473037702bc50a8732836b04746c286d500be0f0c2c9850503760e440da80a90daa1b5c66a93ff07ca2da45b1847303da33320dac11d00be0f0c6c286d50b2609940dd83910a0a165c6ec8e730e7a105c23d8487036a52846c044878dae2da42388b5d094e39a45ad845b1cf1105e34786830dae11cc76e41bb9b0a1b5c7248dd707ca034439e81bb16d211cc68e41bb833601bc3478683027606ec3b588350e7202bc239836d16a90996282805f033601bc36e86db0db21b5c15b8189082e0e440e884c3090e166468c82810196296c1328473284d16661c884870dae0f9406894d716d20a0423981ed1a21161e05486d719aa392c66244c38722141436a86d71bb23494064815f13f227dc239847b83da360220bc19b00de1b547248d231bae057c06583e503762834503876b08e64eba1e5c739015d0f0e02f811d1b0a066c03786d707860f2c1c8847b0e7a153c6f783e501a22da423980af0e7220d43da8417272911ee34786831cea153c38943cb80fa1a3c3418e491bae0f2c1b6870887871b7436d86d90dae0adc0c483c3072211ec243854f1bde392c69d44878daa1b5c5b18a5907ca0a0468c447b8daa1b5c6ec8d251cea057c2a789f687871b547248d231bae396c0af83e50a9e281a08ec11d041f02a4668411d815233b40548cf9043652e408e86dd0db61a3c341836d041e06a41e1948108da062403780a90daa33746668d0919aa3364662805f06a212dc021815f019227b49f3847113d50f0e347868306da086c1e1420f8d1e1a0c1b6821b01521b5466e8ccd1a122a5c6808351041d11d60548cec88930e444fd43c381520f0c670411d8dae047403c8e4282734f94044411d823a11d42cc8db4823b02a410d813905e233b4347868306da047436a86d70722112471b8d911db2017c0e880e506a22c7c58c86f30c863b4410e85930ee61414406874d02411126347868306da0f0e1c883c2882f153c74983511c7d0f9e4f383c513e50f0e05486d719ba33345188d0885e302a4670420f8de62d2a09cd3610ef504de2a780a90daa1b5c9d48cec823b047416482c71c59047620b8e4c815304740548139041e04dc52b8008841f04e403d80a90daa1b5c1e182f08273047405486d7272204e433d8137023a0f9c16e82e508d2083c9c9861d25990f9e36b80a907ba0472178c2f1026f191408ec13901521b5436b81371b6a01dc0ac803128be04e409b8d891b6a1b5436b80770152056406f8023005e04743a5867b00e6130c71694851c9a084430e83e705c6112409e81a10326378474f413d80b604f4057444989662e0474b413d80b61cdc4228749274904de08e80a90daa04dc981847b290a)) (q (ReplayFast.packedGroup 6 0x10aa4fdc7d3091927e617280c293ef1d0c39649f382be06e24f6d2b5097a4ac2429c28310a52116a078743279e2114034484b8072031c42549eb8aee13f2481c90323c63eac120924a93cf4bf400a418181ae0604254809893c31dfc1ec93cf068e1e124ebc3f9084d274e019842893571a6437549938236354439f49039326240a4cbc3f90899264e11d82391fc926261a3940c84ef04fc13b826a930f15dc37549798e1e1e520c2c18501310ad6255809a85630ad437382b081a7013c06982ad02f6025a481cf8d04a6485247dc085000a099a46fc0e503221cb439493cf03764ecc09f8347071e0f5a42dc3f90851215e06b84a7013521561fc842a90a7010c0e7884b810a50ac133484581f214b408d4841868e2102421c17b02fa1baa420c78521f50ffe1ff83fd0d2d12be02782af095e026a323c2af0c8d20f69bd878490771e843ca436b82c20daa322c1230c890dae071844886c70d8c344836a90734f6c21e4837824647ba09ec063027911be25e846e906b06749e0413980da04e2419c0c927cd20c602a92f09057042c975444985921122413c071288511f6039847c90470184a0f481f896a4f6240cc06d28cd205e36b93068233064c08c481180ca38ca242c06d0909203e0548a96901b014ca19406980b601a209fc06f027d02260368088811b01b4046426780e2099a0a0c06f028105160378144887f018421f443d80c210f2042c06d010911e603984788877018421d444380c2110a220c0610881050e0378142843b017c10e412180ba048208dc05d0235047e02e811e88ef01cc23b408780da021a045c06d011509ae038826a84d301c4134480b909621023fbc84b0fed201642588168fbf215c3ef470b908a1c2a3a1c8450e851fee4298dc88e07214c38147d190a620c23ddc8530fa11ec63dd87b08f3f1eec3cf478f8f761e3a3bcc7bb0ef11d8e3dd87628ff3204440247f190221fc23f2c8110fc91f3e40887ce8ec320443b047e3907620aa3edc83b10451f4e41d87e28f9b20ec3e647c390762062387c85b0e1d1ef642d88268f73216c40f47b78f72203a3dac7b90ff51e9e40688368f2320d4405478b906a1fe23b5c8350ed51c1e42a87068cef210c33b470f907a19da00ac70f00291c2e38580148e0f1c1c00a47038e0600523c2c0e500ba4e82320c1910c811e06031946a8efb0eb4995477b80f24c523b9c07926211dc603c93128da31a64368409f80ea027a04dc0750135173634d85cc86831a7c1a043438d3e0d0a112c0630449120603d8480845b018c116422980c608a2113c063044d08ae031822a84f701e413d427380f209ca13ac07904e91dbe03c92d684f301e413c43a58dae0e9227ec69d09f9159636a85648acf1b542b345698daa15a22b1c6d50ac5026603a8098812f01d404b409d80ea02722e5c69b0b95174e34d85d28b9f1a6c2e745d18d361742281c69d0a0513fe34e84fe89f71a7427d45018d3a140219fc69f067d0d1634f8344867b1a7c19e46cd8d321b32367c6990d9d0eae36b83aa874f1b5c1d343a38dae0e8a3abc0772591054e03b815282a301dc0a8415780ee055a225c06508950476233811c8ea702a4a0547518d6a1b2a3a5c69f25f51d2620092f68e8b018c962473d8152340239dc0a919f91ce60548cf48e6f02a46784735815233a2399c0a919b91cae0548cd88e2702a466a470d81523332384c0a9199119ee0548cc48cc302a4682464989561baa323c2ad0dd5191678d81611e01190603780e302ba04fa31ec28d0b331e6c2c3c83b0f15061625592e88307061437481828987130c0af815d2009130e819816121511126038819b0722112409f4487836e0f36038876b0ece20d442a87810ea60f3223dc77f108a1d24236c19b00be0d44a2c4469864a0812226c0650899112613582779a961d5a132c80d0f6d086e10d90fb069647ba10dc3510692440a08ec0af1b860472108c3db015d05563dc87da823b047405786d705ae0f740d780a90daa2a5c0ac411d823a02bc36b82d707ba06bc9ce942d00e60554a40846d26e609f40548cd119aa2a5c66c8cc501ca010c0af80c9010a050439481bb90a61d420aac0a90891047605786d705ae0f740d786d51ae23a4c0aa811d02b334fc5f74155815e1b5c16b83dd035e35c4749939d1aea1b7436d86d508da0624688815f140e1bec515411d84361902057c155023a02a40ac8cf919da01cc0d2938f02da056c9b380a919ca3334a0e8cc519920b0c02e819f008206ec042872b10aa1cd405784b50b3634020ddc0a904fa0a04a258ce082b302a467680a919f205540ac94850422047403980a919ca4ffc6668cd500ba067c1f282651992038413b81ad1a0212d40dd42778152333402e80730daa4e3c0ad81b70ed21dac42288350e921ce408d80af0a0a12d42c98d0084cb02a46708ce50dba1b649de80e7198a0adc9a18281035a29cc3788d0082b302a467680a919f204740aa868f0d060db44c681350f4e11cc0398d8504ee01dc05486d50dae337467293ff199a33541a8819f07ca02bc399873710a621143b2874902323324073941502ad0466070811882ab0994031811d00ee1b5436b8155034a05640178aa728d505560548ced023a04d40aa87a704ca52142344155868e099416a948500c604740548cf919aa33346708073032a) (q (ReplayFast.packedGroup 6 0x365e02e8e8c9b2303840b08199027e527408d4d8d80ae00d2141c1cf050626da6c4c5b31b0b1af434b4d818976175c21e4d7f83264f4408f4d7d86220ed419f477187421dc26bcc6b9070e1b3a5b4c08309262da40b4430581aa026a17ec305016e0bf26bac57b012a06326b8c38b067d35be2a586d29ad3169c2df4d678f72204a6b1c54b0aea168a6afc107067d356e2b886ea9ab315c427d4d558d721b326a6c4d90ac9352e07381509a8f1a442e54d4385ba0f7a69fc4d309f534ee2a28d009a63100497c4d2b900a20a2217c6d50dd51096212801f085d349606b809a9a3f014424f8d1d87f6109a68cc6cb1a2b1a142e649ad8f3e0c9a491c9ad0df6248a688c6930ba134263e9848e9a0b1f4c2484d018ada134c27e4cfd86264c022acc57f0ab133e62698500872f0f041cb4cf583fe0d0a678c6bf0a5133b626884fe99d31a442e685cb00ae0ff42134ce589a213f2670c311068133763de878699b310742e84cd5a65a518a668c6bf06cd333631d8622999315bc6474cc58d7e14f42914c8f82961592646c5b1006931ee2d885af0069309e269856297df0bdc7564ba1875e1baa0e3c1c70382030a5cec11306852e6608484fc972b0bbc1454b9181ea05a25c7c78f05191d6ea02875a97170c2c1cc4b8183b209d25bfc07300da123a5bbc07300e22dd62d4862496d713342ab4b698fa61d7a5aac01b04092d1e1fc92f69633014404c4b138672014c10541a38346066458941a38346438c0d091568347067c0cd81a321cd2c4e0ce819b221d2a9e0d48aa181b6030a54bc04100ba032452d8119152b35443944a5b82c6021252cc69f0d36082a4f0c5750319240e12e806891f723ec922845d247d23ee22984572481237e16c86670cad214e31984b09097157c3ab484181da0c4c0a84837833e0d449d945eb89b215ac2c6856288db039c0d2816d02a10ad61038209062a0cfa153c15126fa03bc2b14277a7ee4fa447d421b8bca17ac34b41818af21baa0bec40508061a5a0bdc90302f6086c06281811f360334063917920b2395c72a823302fa469a0c0c17b030209dc10d8181018e05ec153824121010a9e10d8181019a05ec48182a7046609048c992e5054a4732153c18102f6240c15382b488930ffc21342b5830205ec10d80a5120608cc12090d901c64a140e8839104d61dfc9e7846d0892056c9f590f085570aac15a473185ae4c6a382c15b064a03da10dc21b02f61c14120922c8e0b086c7cd4645810a1c14397448786220cf2144d4510b320a2210dc17b1206060410d8277058e07441538233048208f493780dd05ae02a417d827d04ce1e0c3989081090a212c2448161090e057c8c94487824642c46b282a306d511a616b82fa854f0b5c11982412596473210dc181043605ec13bc24122c1086e0bd818104824a1416381d1072209ac3bf93cf08da44720bec0d327d60a94027817d060a296404d418182f6240c1538f4f01ba3ce40c08fb7047e3f920c0c0e503320b5c16381d103023c0413b8f6502be086a13bc64508d10606072819905ae0b1c0e88181043709dc1c789e1090d060641b8f6519ee0f0c10d815d05560aa478d804d03021baa41bc46902b6069c03a8cf707860b5c0618017030a0aa404b4487a95a099a234c1a705ae0b1c0e8819901ca09dc1c783d7068e1e143a382fb27d209f413342a7854e3d3a1f1c2d905f50a9e0bd82c703a23f0c1c8826b0efe4f3c2368f388437056c04b8f65009a057478d417b9206476410d82d702f60374243417b9206037448191411f1a05ec827821b07c645cc0c882a705ae031c01c805b00de11a490b82fb04fa021439487fb097a484c0d788df21f50f8e48191d902f6413c1f1821a8eab19a437543e381b20b5c1f184878596485c234c66706050f8e8a08f8d054e031c0d380d905ae00e417d827d010a1cb439493cf283209a41c7884107ad0a9e0af816122e642e409182a723dd0f3616593de854f095490a421b9f1a05ec82780c723b245048fd82c90722066c15383cd043606e48b9436b81b2131c33492e88437240c06c914123b205ec8278f8d007247ec15382c9018e214c8ce84870e52021c38f8069010a09f41b590b904360bea1b5c4870e7e038c1b580f701f2072c192840f040a015c90042a7a28247647c6817b209e031c71b8e351206057c0b09173217203643aa919d04360bec15382a325d1086e8fd819b07220b2402d82d9242e11a4091821b07a21bcc1f14469a3f6066c164806f296611a41e54755849220da234c2d9242e12f41f1c59b242505ee7c6890302f60b5c5508a5a82f72a9c8ec914123f61d548a091d902f645cc8fd8aa71f1a03341f191ef120611a485c8aa1233a0ce454b8b19089105ee553890301aa3e3471b91d9228238d4589817902f605f485c803b08d247ec16b8a9505f511a60718468954f240c7c6815b154d2c6607290fa96273e344818aa7a7d64674550c24d24291d5600180050891121e1c882c903765064243800f04d511a622484870396073c3aa919d0e86013c2344a978396073c8ce804f054a0812243c391033604fa1f1c2c907220f8c2434a5785ae295a4fcc1af13f12a5615586ea890f06442434a9387e610ea52dd2cb2339296631586ea94af06bc719446981ee0a942344a3180ae109a515c1b9010e4fdc3b34a1587fe) (ReplayFast.packedGroup 6 0x22729b3c4a721aa02f493684a5024a3eec9af92e71dca122424a859b0087018c6f5805926ce37ec7c78f671fc23c0c7be8f51058201cc2598042a6cf01940318f8b045e3de26fdc06308aa3cfc7c88f6b1fca3d5428682c1032601cc2598dfaa6bf02f4032868d0d061b54292859292fb3ebc7d484551f590bbe4a681ec850b0bbc14280651e063bfc2868eee850b0a041428f6e85df25f448a82ef112d4d7605f80bd0dae0f74057526d804e005c92ec69d0d3610aa7ddc0651fce3eec7ed844f1fa64606883914f804e005c25184f9084d441e09185a2824b43540928597024e3eea6f2c0bf01660c0a4b2cde505e125360138b79023b04741e14939927225342088964824b4354092845300ca165c8834125a1aa165c0925067804e005c215862f084d04968338127024a4602833c06520ce441e0939264a0cf16742a39067024e4972833c0cd0152018c02c8027002e10ac213869b0c5e122424a84a70dd6049c897914f23e6441c936906701ca06649af512b8d3618bc89550df9f7a11447d950d5a1be019478c90d521ae11842cb90d2a1bf4d7422c845721ba165c86f5363804e005c9b0c547084d4d7e259821582be08520eac6b70a7e1b2a0e9c1d503a61c3a9aecf1f26ba166c786535d9e3e06cc9a7c59702594cae3e293dd25fa4f7c005811a906716b42e64043808620ca8bcc6910d0a14923e7d1791f2117e63e7884e8beb17e434285f4a62b15dc6725313a626118422b9266a627498c22c9272a6234c4422f845324cd4c4692c845924bd4c1e032806323da0904933512f817a008c00b81751dca0eb408b421580da00e4043872d0e524f3c3fd8215276527de0b189f6a0634c1c897816120614c1e0b1815d203d4bee1a882cd1afd4bc601380170c5618a421452eda73611da1dfc3f708ed0e4e0cc8dfa836f133427487e9263a50142a9815d0c8206dc1df8392a5d707cca284f0ba5ca3c34776815f1e154b969728ef302c23d02972c16302ba3bc296cc1f50b8927de04389f701f14b5e032860908723f728b5c3b122d54b3631485caa593169c2de451189961442962c6310dd54afe28690eca55b01940318f8b2337466c12291e0a49708bc1198faca43f26b46b4521d861207cc2d38d690d624dd2909c06509a21492906c6590bf148061c5820aa39b3cf41a88fc6a327464c90e920d0bae487a8c9d1932556176495651938bb6177495f5179845e3eba8b9c017004a18bc319820c9aeb0edc6ba516b8ade052c0c3516184763dc28abc3ad0dd544ae1da92d8a23b3d6411d8f5ca2070904129916aa1f70a4417d50f18ade1baa788d0bd1e22090485a50e78c62174a871c06500c642e62d685f69c771b8c71d50b18d7e05f2854c31921470ebc1d250a187e6113c21d5091a2fe08e48bb4db5816e19723acc3fb08fd193607181610281157e2af9340827f4cfc112400588f219343d387d880070e441408005027e000c0078db4800b1d649dd87830e5e209c0028084a11f025c04d903387624b62816c54f028936d615f8db4824306640728120a037102434b4eeb816602c41fd805500693b9e163821c9dcb05d46a54ee1876e06244f080e726813b7620484809db31f8c4014ed58f7a1e522dcc7950f3e1c3c42885b90d913b4603182270056030a3fec7fd02cd05ae041816a9d9b1344765c6bf0d2d3b1e26a84289d871ae43654ec188263af62d485bc9afb0e146be4eb58822183c2de4eb1834e36ba756c6e70dca06240c3804d01353aa62468ea58fca206a68ec5cd0b96015c68e4103862e040c1a14ea38f7a187a0b5c16b264613b274fc5471a013a76028809e9d3347548f7861d23ed3a5e2d485bf135b26b440e4e9380ea01e431881ff05711b3e2a486ce9d23102c27f4e8da44a41a414092389d1307c42e24e858d6a1b3273fc0bb1cf700ac1124e7983e240fa73ac4150cef19dc739c7f109d139be31486ea9cd34284847815f1ff939962df8e638f861e6a730c3090651397e2b88e5b8a72339272cd09d02be3fd245ec1ef03e222f272bc5a90b7d395634983429ca711c430f4e518c1a16fa726c4710aa1390e03d80770ada390a725c4710c4939261948e478f3e1fca721c4d30ad138fe49886fb139938ee52c82b89c4b07c46b449c78dfa1bdc4e34e239c4a388c851816120593896712912a9c6f00e471ac06928ca1212719c1c5031138be37f89378dee24da716c6b70d9d389684881632035388e0ae815f1ffd388635b85430d9d241e1e289069c3b0b6c0ef82269c3352a49bd93b29c230b547044e0d80a2026a0f2c1e503ce1a5a704c1d7044d37fe69283b7013111062ee84409bf703946cb4df780e612d43fd4def84a608dc8fa4deb819603447794de783560e840a840d981b237860d380c2893b15cc24e86ea9bbb0b4c14881d904e508de11b8faf047a479a11bc251046e093c7c84dd98dfa375e37b8c409ba737246e986f90df6303a6e9ccc10e02304a6e7cc790df62f626e4c6fd0dee1bfc6084dc589b2323a4a7c5a90b8524f66d780c300ee4c0249cc93d1272104c4a7493d882a103c49e4903920610ea6e1c0650a4136e62a784769b6b0a04042942b136d36ce0cc80e5027d193e30e864e9b5f01e416e80c29b4f4b7c802474188ba139c3a080689b4703840728ff09b3f0b5c1ef47418e8203e26cdc6470409)))) (q (q (ReplayFast.packedGroup 6 0xe3c1cd86411e9928ae03281631dfe02f405980650046005c0ad815d1bf6025a4e1c163145526f600b8025066a366a092c0651e6e33cc39c801101e6009c00b81251ec6064c4e1859d0a8e152c4de84bf084e4dac7e68eff0092058c06481b90ece12049fb8fd70916021a4dec0651fba186c0328fdd0c3226f24e1c12d024b019479b859b0b423f6c2858fd88087172c34885008023010c0088065024a437c7da41258086049403289c3024e3c62791c6eb016612ac9b584c6858f06cc02c82c70e4637ac0648ef8858f0b041634f1b897202fc3e484430baa177432d8fec9e2f02cc26386291271270e09280110086270a789c57d017a019401380230d1a1a0c36a870d16f24d0c294850f101e25da163c2c71f293c3679a84511e7d270e786845113853c360938f209387049c78b40439e1a117c0218f131386019486b4f13802201949884f0d80860044092806524b2049c86549538b5a172a384c5850f6e1d3a021c45908a6004409280652622049c8684011824a009c00b9361008604940938010842b065c0d08f26802312240088953097249b4092857d017e02f4059806300b21c242b98f310342143c786845921763b9424a84a7097e168486c900921561bac03980c7042a08e497d909b217a43241cd83011aea0a9a786c1a1097202fc03180591e1e3c4c7908495094e12fc2d085db1e363bb4786881f01924f749ef82cf0cb23c8a798cf0908b24222789c06d00e63bb424f8f1a9387049c092497f817a008c9a089718762054a10ac0cd0429254e0928043024e019478c8063216e090486b4043808601949838fb4909f1fcc3cf832c8087009c00b884f084e125477280430e6a49b409280110afa254c7898f311f6e143c375912f0a823d1c2b3854f12ed254e008884f024a1164884850f004e005c21384bf0a82152c27ac4f512fd213e092806509ee3c4c85f8459218513d637b86fd1385010e0928027002e13d40214125804e005c092884f12a625c478ec4a30ae2109a4b8c06512b325647da845d24b1256622b844f1f65254e427812500ca43047dc9263229e114c92d484f824a00442be8dc3004e008c00b856b0ae615d42b8842712a63c7408b838b2522213c4b0857f12e1213e008857d1b8604942b985710aea009c00b842712a6008c78e811707164a4419c8063099613ac3f8884f219a25642078fd1240608cc8e150cd8d4a186c36447198e3213a24a9c023002e433408b838b12a6257c299897ea19b01948668f1908ba432a866c457089e3c5a78ec0651e3a434c22990cc842b039410a5291922a4a3e37f897ea30308e490551078e721baa86ac45508b63f32092c065024a435478c8f1d08aa3c8286ac12521aa116422b90dca1ab0194869846121ad0496008806521aa049498950d58afa441c0328fb51f7211547de496d92da4a3c230929292db117422f92a8901b0a1475f845d1d4d0a16229845908ae4a62092c57d220d004686a812500220a14948845308ae4a5c4b6845901524a6477286eb230204c40318025101a4744119921aa52f453c2ca9296a5230494008828508ae11640319265a43608e492751818b36048c9384fbb83ea3ebe1968f779cc617124b6d26d1d5d0a16092801100ca018c142920b04824aa2406c2a310190a16008846121aa0494142859512d93b9605984a525e2131a4b6c06500c6483c11c924700ca3b14031920f015202fc059830305f61d5415182332391254e298852d12d922761738239255921f611991ac850b0194953926508ba460494840438ae6109a008d0d5024a3eec2cd813121aa04947dd859b0b2a4d7c05e80b300ca018c0138023002e010c2638f770022115422d8cf31f163d8c7e6936b084e4bc477f92e7050a199c2fa8fdf0bb2254c084887d0106057c44e8dfb9e9a225e1d78150850b01940318f8b04760a12008cf770166131c2ca935f00ca004444b936726d63bfc2278efc912f02cc263926d26d63c1a008c0631f223ddc03293711fba4d7c93680b3098e4bc49738027002e109c036859b00b23cfc7b5850d0326032444b86671fda0b3c25d85dd0021225e2cd8f6b01923cfc28680bd00463ebc77293811f420a0444b81090b1a054c96f8dfaa70302fc01282749dcb166c7b580c91e7e143405e83af076e3b947aa8dfb02be4b7c2c68878a6e30194995cfdd089e3f52008cd97265600442214f7780ca3f647bb935f0b2a02cc2638cfb26d63c0c013801708523fa49af859526e20cdc2cd8f6700c63e3c0328fd9017a176c9c083af076e3b947a8815f10fa438c3a886bd07194e0605f80b327020bec142538180c608ec7c7537199f601947ec86eb1fd24bc42288fd0a6d702cc00b8dff1a4a25f631686ea808743540928fbb008625f29b3c06519f633cc2278cee92fb01944be92d79fb23dde7e884511fd125f64be84bf00ca3ddc7e6845b1fb945ce1178fa89eef113c7bb80631f1202fc0598303045e3e9a4bed35f017a008c00b8025067245cc4068a5925ce0edc08b8d5909a2134c2c94043a1aa04947dd935f094a49b49738043066e008c00b8025101a2c4c1db841d022d010e09284bf017e02cc0218303050b01944be4043a1aa04947dd8489092a129c252926d26be4b9c25f859b017e02f4032806300464d9c1d883af0086054c1cf858d0cb20a1444b85f525ae) (q (ReplayFast.packedGroup 6 0x2cc17f4301929a02fc05e80b300461bac18083b705520ebc0a892e5111221e4442850f0c2a3faa27acf6108a23daa054c4f5011a116439f836b0252018c8bb84f5011a1164229873f06d604a4422918b08b202a4094926d26c6128c11991691bca1d5415184e6908b13d439f836b011a04a411c845922fd13d639f859d011a116422980110e7e13d411c8193019a00ec0708027002e165c2a38897108a109c24484bf138602fc059830320c521160c980e1108a4f3c3b481b902c641da44bc193019a02a405f80b3002e0f4442293cf0ed206e4119815b0132025c25f83031cce191c8d5484581f24a6a1e8d26d07a113d60c980cd011a11642298011007602a439f80e100c6165c2a385410a9613d442280f91c7a0f449024845819a02cc0318017279e1da40dc815b108a026227ac73f0b2e064c00880e1011a018c27a904b240a058c9c180f889eb1cfc2cb8193002202340318027002e109c24484bf1386414c28784f490bb01b4039904e908b129c903473f802203cc09680110b36370c046873f01c22114046845908ae4ae2422c1a10972143c07c89150e9e1edc37d85888e7f004439f808d0a1a0dac99d859f0b3607146e1891510f24a3c6e1850d01e60e2c45b80f512be13f43fac6870d951cfe00880f3025a004404680e1017a02cc01180170b36370c7f381a10972143c07c874f038a1edc43c85850a9a054c7a881610a9e3c0c7f0849b01310866020806d01c2064c0b880c90e5a1ca49e7870b0ff608649d943d19dca02cc00b84a71bfe28ac375436b87a216841b5801081f30684287811a811b03e4983808c86d703cc09740f981f20234008806506d61cfc3fa924508c2491a3fac73f011a019403187f508c2210e11c920e8feb019403191808e7f04a407c436b8fea1cfc1b547f58b420194772896c86d7019439c80f3004e005c3fa812912da0dac21384290b3e13f434885cd054619023fac0bf016612fc181473f80ca49b4762871988be3a9a07cc08d01f2018c03291710482463a289c7190d9112be05f80bd07360f5a1e8c01101e604aa092c0bd0166008c00b8177112e025a07cc0f903260234032806321f2090488c40f9811a004407980b300ca005c1e88769024a03e42578dff097e144c04b888505520ab430c889d248d144e05f80b300ca005c0128d75076a0bfc102873e895f03e4066803b00ca1ce403184af21f238c40708845081a482a257c0650e7203cc11981d3025a10362ce8f2283a7019400b802514b2383a092c08d002200ec3b393f701e601940318059095e2784092885d025a14ac2a385410a9621dc43c888909961a9430d86c9109a211c3e687f508c6144c207840d01c205c438381d3209912be0468011019a00ec3b393f700ca12bc52d827d260e139c320873f913a21f49564641802e009419a820489cf02fc05982fa895f0194031904d048241ea1e8c08d0022033405f80bd0166019401181b9037a056c0b180f92062054409283af073641ac1f282fb20b9049605e815b00460194008808d01f240c40a9856b02c60494772907308be41ea092c0651a5e441a07cc15d02b6019439c80bd0166008c00b80990ae6129c07c812502a60f447538f2287a302cc00b8099093615cc032873908ba0f4433f8ebf0b2e158a1e8c0b3002e02642b98f22824b019439c8dbb1e4503e6059815b002e025c0ae80bd00ca018c01182ad075e054489a8233227d02360328739002202fc059801719e63ed479b80e1024a02347ec80f91ec6064c08d93cf0ed216741e880c901a23bfc7d48f23055237fc25f830087a316740328f37032633cc39c81b90c82058c7918efe82e3058c0b8426b8166005c14d8096843b01c40e8870682e3032404340f980ca02340948fd881471afc1b6408d80ca009c00b80a309ca139c7e6842701f205bc2b9808c82df14ac99d408da0ce019467987390dd6019479b80e100c63e2c05f80bd004637ec08d87470e9a4fa4132936d011a3d340a88d9b071e0e7c7e08f99059a0d441e881d104d6087432185d50cba3f7a046c0651e6e038408d874726ee4fdc0138017084e122404684a71dfd023607080411b22058404680f7071e09f419283b881f3028c2728027002e01942738fcd084e12248338f3701c203cc05f815b0af603e477f804102e205bc7a6818b03320edc08d874727ee021c0658f3082e3019477f80f31ec60634064864082df0194679873902e21baa07cc027002e129c21340a380ca14ac07980bd00463c740518eff01f23d340a9816f025903e603280f31e3a028c77f852b19e61ce4059801701f2026404b8633095e12a439f897702762e84477473f8c664c544b0813b174223a2257c879262a21da07cc0651e6e03840cc811b0e8e4ddc0518eff0a5603cc0ad80f90092011c7e68f79025a02cc257806519e61ce442140a380ca3cdc07080a31e9a06644c98f18814701040328f3701c2018c7c580bf017a008c0a9934102b603e439f87431aa21cb441b811b1f82028c0c983a1010a3d8c7cc827d05023cc698d8fa89e3b14ac0328d0112be16342904f198082058407c4d9b817a008c6cd4dfb80ca3cdc05e8023033e06647e08f4d1b3705c41cd81509457009c00b8f1c8c83019479b819301c2018c7c580bf017a016451581b90ed21d9c9e793a3023220dc1a38fc107ae) (ReplayFast.packedGroup 6 0x25523d9c7b300da01c40fa828d0f0e1ef45bb894090c3228442fcb770b5220a44028836908b0c641b2483783e639423d9c7b30c162114319883712a92116450883796ee16a4414880503e616fa3d9c60b00de01cc036807103ea0a343c487870f32201498e87bd0b7e17145bb86710ce6104c2ab832b0dfa03cc4d989691a76262a3bdc7b30ef623123d9c8c10c5222ec5bb882d0fca01cc036862b11661244316888f00e220bc3c787b30b760a323d9c62d111e18a445d88c116ee20a440285a903e216fa3bdc6f911911dce1d683a28ee3180c712476585aa08aa3a1c60303e209646b4873f902a1dd2006c02f0036082a000ce6d00020034481472d874a0eac1d7877a8e230d6c114470583ae08a232bc69506d1190606b809c8c2b0b7c32b455f83a23b9a28dc053022d13d620a894e89cf03d420a8d60895f15c427e44338d5e1a943558cb8881b1afc35e844c87a31af42d685f086d7185c3028c36861b2b6460d80f5142d0c0630c861718650b3628d859284d703bc2af421d83b2082210cc56b09a6159210ac1ad1a9506ee34b83ff036f16d401a412583be1dca07bd19b047221f2071c38b0d9902ce17d862d060502362ba83b712f901260eb822c8023023402480110166115c22c912081673cec22a8f3e802301241b5808d002202cc229845901c603dc2ce870d0dd63b9488940f7a4da362a071c4590b2e168407190eb032e448a071c4590b4243ac22c845301c6444c38683d1201d038e066803b00c6058c4e18645091209f4273864101c608e412290ec81c7114c9b190fe8167165c2d080490e1a02340088ccb1e4e3cf410a80f704e602cc0db8eee816712e438680b3002e0f446ff81251e6a122424d8f2507e63ce4071815d0a9e11dc9cb8140836f01243868ccb011a03dc13985a10b2e3cf410a8f270022010406481631e7e06dc13e8644836f01240318f2b036e08d479441b78c820daa07bcee51e1902b633f86790a5102a626684e880b301044e140498e7e00441b5808d0152012410c82cd24da102c0949363091209ac020806d0a5603840318059015a3d647c18f8d0326058c064817109660fdc4fb872d0e521cbc3a193cf0e1606ec3dd87fb0ed603dc07c830d08ee0afc0db40ad80fa01640568f5d1eca37ac16084b307ee08740d085971ed1087602c80ad008201f403680e100461c44422835127ee08747af80871eb6056c6f392e4815b010403680e1032603240568170859b4d7409480e100c60f447808ef31dea01cc25982cd1df20b04257850f0b2e3c12166d36324da09ae25f830084330124135873e815b1cb49fb93cf108a046c056843304310b1e2b0815284d712549b1404981521cfc1b58011011a1854135812910be13d40708597059a0fcc02482c70326122424d840d014e12e44e18f04881b018c02c840d1f06086477c440d8326038403180d113863bd44308f04859b064c0318f891f4e3f4c16080d10a1e12e46cb42c7804e1202139c59d0dd509ae046873f0152217c30a836b02520044070806300b209cc16384b307ee09ac7c48f611f4e3efc160819301a21eca135c0e100c6016402482cd1eb23d747af82c1033e20dc1a887110e8e37ac9bb8707043a07347ad826b1ead0b3602480e100c601640c9840d1f4a3e0c41b8351059a1d1c38893770e0e087406481cd1f2a3be47b8826ba91a1c14135440d88a2018c7c880d10326038402c82c10e2212bc287859723990b1e7e784511fc909ce046873f0152217c30a836b0252004407080bf00c6016401282c71eca3e347e78fab03260fcc02480d1058221149d193f70e0e08740e68f9b1ef610343b882731e9e0e3c0ae8db2881b09f414d8a5b1e010b1e1b5935d011a1cfc054885f0c2a04a400880e1017e02f402c84b307ee0b1c37186e9081a04943b2804910ee0f5c1a389bd110a1d1c08c87851e81221603180590e0e221444481d1039e3db2444c0631f0207347b74885817e009414f827490ef1b8c37380b3002e0ebc847476581c2018c02c8f891ec23e9c7a5819301a20b040ae87650371103642f812901c2018c2cb8547081a3e247d38fd30582143c7b084af832603446cb440d8dce1ba425880bd0046005c0128939081a25fc1cd84af0ac605441c28691076e21d610285d0881b03cc972818310ee103c43a42c7811a0dac9ae873f0152217c30a8129002210349ae885f025216742cb8547058e064c0d08f68858f221437583f7096602fc01288890912214c25f8275112e11447b580631f220fdc259805904320b1c782850f1e35225e03180591f123d8410c8efc9113018c78b8f891f4e08ec7ea48858dbe1a6c67784b11271103625980e100c6165c2068cff19a6336c67188618342143c06882c11b2d217e013807310be2de41e1485f91122214039885f0952126c2558cf70dd5217e442885f0a8e1034430840f19dd22260368efd08a23c1a442c06f00da01c405f80bd004600944428ef11dee0e7c13983b702a1221603780730166005c0928dff09363d3a422c747108a522a3b2c7690eca4f3c3fd8845886a046a30ac0a90e7e0dac04680110b3a2114180812909ea25343aa854b09ce02f4011827d076e0ecc15483af071a05441a392e5152e222430d8f06860304a405984c70c2a16742cb85410a9618cc18048459a0611446774615817e))) (q (ReplayFast.packedGroup 6 0x1bdc37f8d9b1796284c5ff841501ea16a45ba8829100a1fb42de86c509dd394676e85cc9c7b0fec2404e3b8ad62e82712c4e1029e1592706c1f31ad137fe20a930c9bf71b5c18c8d889bd7100424049778ade052c4bb4de58aee125427d84d509a64dba5d0c6d71741372e2bf855085d301ec27d84fd07f60ba26e2c54909f536fe6de86fb0dee2fca6decbf50dfe326a6ddcdad0df625026d6cbdb0dfe31e26d5d3fd0df650fa6cdcd9b11831bfc4604d9b960e1bec5694d9780624dba63ac0c118e936460d583dc9b1f007c1054d7f8dfe30226bec4db0069358e29f851f8d6e147a6afc7f11035323e20483fb0b9531d613d803326dd306e34886850a3d2f5e2d68b8e909f213c2754bd581ba0c0a5c7c6b50be12dfe01a832115b3137434b4a5b899a2dac515d31f09d1285e37b8a1293ef0b4409c49c38cf21baa4dfc6991ba526f601280bf04f526e637d86ff174926ce5c5932d28a126c64d88bdb0df22f5a4d8c6fb0e0231da4c9cbcd0df631924c7cc750df62f52313c5ab0c86189a312c80b105218924c5c4bf12b926263f684ec92ff104c987497d92fa1beca2a497da8ea30224bbc5650cfe1b545d0496d86e239824b5c42112d308042e8495d92ba258637c870115a9257658286fb15a1255e0d280c292ab01746bf495181ea13bc9918164929b213c277494397b6250637b8bd892731bdc5ff490385be19aa477c1df05b609ea474cad311831bdc56a4005896e0012451c5751dc1000e16180028c8b0324322405981920162450c6df1c7522268819090910b03340dc472d8d261cb2142c28512d921f60ce902c90c31a74766484b838a358a220c4bb0881036616b80d8904f010452d4559899e1562411c2c9104d11f625b847c903f0b2c411481980c2207a388c039103107860f08710858f06b41634837876a357a0b8c04102e117f62fe8d688f0f035c6ff477b8ade3712155c0d70555046602e8118890b031c24245fb80de1b540398dbf260636f40388dad290a36ac6c78dcb0d161a0c2fd43e18daa1b5c0ab803126fa4dbc0d580ae85df1b5c01280bf04f6008c05e9343276e1c3410780e500ca1ce401386d526de0f0c25982ef00c61ccc1608f130e7a164c2828199015e4e349ff898907c11dce189877284d706b4135476f87663a4a3afc1071af9198e0d6884a8c470b6c3b745cf8c5a18ac28b84830902225c00f809e8a2f20dc450448f8cc61dec037807300da01c428b862310fa123c83f905920421d7c3c388a30b9e1eb442e88ff074241b437889c48f0f01b403987870c6221823afc87d091e01b4039862d0c521dec3af820720811d7e314862d1111123e3bd86630a2e1e1c24486e5110a123c45185cf0ebe1eb442e88ff1182221c459889709052306037806d02d203d4079896b0906120426983fb0a0122ce24184810066101c6478278891f123c43e806d00e21dec33188850c52081c4449036891f1dec33188850c461e1c244807300da01c40928665091e12043ee84010bea1ef449185ab0c4921f63bd86630a2e22cc06b862310fa1e1c24486e500de01cc706809d0136013447488a30b9e1eb4401885d11fe23044c7855716d61324280896a91d31e1c31484890136013c039807111d222248d348e98912026c027801d024a09d4169888900e646bc7bd8239233923060a5856691671dec33180d70f0e122444288a18136227600f8480912f1b9c37288958296159434a9300911307cc0f78898910b188c43ec87d0f0d188e3c3807300da01c4311485d80de01c45c54837816e09d401984808a2f198c3bd878700e601b403885170c4726c441b8629133607d4146878d0fca124420889408a2f1dec331878710fa145c314862310ba081c0398071234e48b41268f9a90bb188c3bd86630f0e21f4039806d024a222405b827503b2221406a908110ba08d482048898ef61e1c331887d024a188c28b86291112225c1038894912f01bc0368073204206b41698275004a4bfa44ac06d00e6410442e822f20bd222609287870912026c00e804f04ea0b4c442c073110a22247bd8239235d222611782331f5522168ce91e3048a3e32311c77b0cc61e1c43e84890dce01bc03680710902120c019801f081210042b086231a4a4052311c06f00da049413c8275016e0b7416f809b074a409480f90130d1217ee2ee85fb1245145e3c3887d0912228c28b86348b9f01b4038858703de0a3228bc07300da01c444289bf16fe1f743f387bd0f1e188c312828d0c6e16942d581eb12461ad436585cf0be2145c5a348858dee271243ec07300da18c43168861933a2ddc41687e5092210444a14837936218b445046638ef6198c37c89b88f671be438089348cc71e1c331807300e21ecc5bb8ccd106d217e0eb8224906f229c31889a08f671e1c3318829100a1be44538631134216a441b466380e601b403886630c461ecc416466380da01c442f86630515217e039806d0f1a1ece3f2848e8f0f01cc03887870c6218a4317895512ae22543d98ccd12b91ece0368071105e1e3c42f47878f6601b403889510c6618ac44c899d13361e1c42fc2ed05151e1e03980710f0e1ef466689a08f6701b403887b310be218431589b111462ddc0fa8877971e20ba430c85f00da01c444a81f512aa0a3466e8b7690bf18b431989568f671ecc430863310be) (q (ReplayFast.packedGroup 6 0xcac316862b112e276c4f2851f065618ac3148a2314ea07d44ea84130df618ac5d34a758df62f02511c62b0c5231540fa8f1913ab03d4773894e8a3f0cac316862b112e279428f89d50dee1bec316895114e1275619589e50c5a18ac44b851f14e618b437f8aad12a3152c3a8451f8c5637ac233851f13aa10542338ea912a12756315862d15062a147898829100a389453a451f8c5618a43168a81153e275454d80f51e2620a43f686f7153a29ec207930f09de13b4545852b0992147a4f2ca231e1a0cac316862b112e173c2338f411dca10544f289dd15aa020c24886f70fc21fb476e49e5882a18ac314862d0df627940418207084a39e2772c62b1dc93d063148d2a9447288c786c32b0c5a3c3244bc6e51166225a511c32b08ce288c3148acb15aa2b347a08f129447288c37d8afc9447119c1958f570c5218b42d5861f1052201469586fb14453d5e530862b0c5218b469586fb1dca2bf420a842515ba081c30081f1238d3d2e184897912d93d1e18486b10e1d3d0641488050ee132362e985cd08423232798c309064d3c9e731832c9e471af41b44d558712355278ec6b70d951b1636b83b102961b1278dc6bf0a450cae25f832a9e2f0dbc3664edd95822b4c2098751261e150c5634e258c023b026b1c3890d99288e5118a4a94c33b7456a460f8c1e3b02511c77115f9287e1848371064d280e184837103ea0c9a44ac4911d4a170a28bc41501061f9a273c4911d4a3af2195c517112a0cac27386f194461bec50144e789ce21d41958a1f0de22982684c04f013d1bc637d8517112a139c36b8dbb14c62eec5e8856b0902020c0fa89ab0066007c203809f041a1594822839b0de240f2530c32b09ce145c50f8895188e2a24636808303ea31b462384810066007c1fd809f041a40fc51bc4111841287e57586fb15891ef63618dba8657145c44a832b0f7a274651b86fb14191ef6273887509ce145c44a832b14c234243de89d0940307d420a8ea909e91ef623389db14021bec50485a903ea105427a8481102600cc00f83fb0f7a08348e286ed0c3d28064ed8deb147a28bc0fa8415090213d4019801f080e0fec40d820d1ac646fc8e287f1144e132c28484e893b7287c37d8a0093a3276c37d89d09a13225450b49ad86ea26b427a4a6193ca1bec4ee48958ade0ec444a432b89ce21d4273832b28e203d40ad846707d22984a3d80831c4a1bec6848bf89c4b32a4684c4150ad61f9a5c7c56b135529862738a6118a2316c2b58d089603101c80d43e98d8636aa195c4e710ea15ac2738b8f06561bec1f484671e2e03d40ad8e2501062c043f3840f175d389637d8bc11a1307d471284e70dae39b44d584810066007c2038117041a1594859839b0de242b2195c3e908ce139c28b8b8f01ea3c6c374855d26020c1c18c832b01062c045a68373065234243cd432b98aa0cac0fa879b0f863c644a74f1b87d2119c2738b8f01ea056c7128f1b01062c043f3840f18693c6e62a81f5090200cc00f83fb022e08348578f19882630621f4c56b07d125460f984f487d3139c5c784671e2e298407a815b07d21bec53484150df6389427386d714e226ac240801f080e0fec08b8565219e0e6c37890c487d338942738a6101ea056c6f586d7155a2a7c4d5841514e6120400f840707f6045c2b28d632196433c09a839b1522142486283e912a11f9e07a84910fc21f9c3f6876309da2e4426481350ac9298654286fb14c13c5e37f86f726a62f2c0418bff160307d420a8b00971f139c43a8b8e9e2716ac321861e971f139c0ad8deb08ce366c69585a91dca1054786808309221f843ee88050f7a16f430f86370c821204212840920e641d45c785d70dda2bf2786ca4b0df62902772cae30df62b0a695cacb0df62be244ec083092121de06e82fa8d8b159433f86ea8a2f145c7728dba86572a1459e81f506120caa28bc4e70a2e3b9443b86c5113a34ac508489d8df615ac44e8a3c8d8b139c77288750a2e096c2338dab0d8a34ae2b5889d8762052c719487789ce3b9443a825b08ce227443b8bc918162b4c5fe8a710b5210545ba81f51a56170a43bc4e7113a3b9443a825b08ce39b46d58d9b0df62ab465781f5010621dc5ba4ee58dae1204203856b13560e7c2b2489d82b6139c43a825b08ce1b0c3628daa90eb2274240803308120fec43a4e3b884e17424bbc04f0131139e1d786d7097e25dc2738e3b135615741d393010d260c7c18c8f0d1dca0f7a786c0b50902007c1fd80990572172c1054e3b9b7612fc6d589771c753bce1a9883b1cc138ee6cd8e3b0d363bcc77fc0f51dfb3afc50bc6ff142d3bce77e8e6d1dfe1bec7798bfc9dff3bcc6574efd8dfe1bdc5e58bff1de710540f984f51dcf206c40e879f0fe219d41954ee5816e0bdc24082b7003e0262770c04f1d993b763218acc8ceb19d42764ecd81ae0262749c6a517d12c0627a8ea50921139e2738b011b75139e2738b018d3238ea273c4e70d3638ea273c4bf12ee3a4c2408031003e0fec08b8b01194e2bfc62c84e714692c0637b8ca91602316c51b84e789ce38ea749c25b097e25dc233856b1c7619fc2b281351b361b147368e931d7f28f437d8a109d273a4c5fe8b75082a20b43f2848c9d2703d437d8caf16ea1054414882f0f321fb43b184ed02ca19d41f683289cdb2f2437d8c608d8b) (ReplayFast.packedGroup 6 0x184c75e477b8b1a1dea4edc15903aa1b124c9cc4311671bec5db44e3a18202a20acc4e302b222ca4c7cc9b0a3e3182459c3b11b76079c6df8dab0a3e39b20f3c3b10aea052c56b801d074a4c0416e80251ec222ca0acc1e7026a052c4c98159131e28dc50084cd0afe154c40087ed015210544ed4a37899a316c8834a018df62f8a4c9c1e702960ec49988a01146e264c28f8bcf189528de0f381350762133c51b857f14b6147c2a988010fda02a420986fb174d296e2bf84cf0aa6200437d880514c62b1452d81f51cad28de26781e7026a0ec451b851f14ea3062500ca01151231fa500ca85189e2a646348af5082a132c0fa8a00979f1bec5de4a898df62f72542ca850df6413a542c6fb179d28de5448c4703e24b444008805146e253a0f3c3b10aea1b5c4d583a515ae4c047ed81e7259e2a12271c4e30d8928ae1d881491ec925f673c828e812318ac1d8814b0122009456b48458d561ab45a046c5897e374a048c5750762052c36283a5260202442c78dae89430ec40a584a1074a0f4c1ea8e148c1705242c9884a89c71b5c1d88575212225f442286d7076215d48489123099a138c35a860b14561bec5da90ff180528ae62090ff196d138e89184cd0a9a1b5c1d8857521221a6427181350c1641fc37d8be5176a15fc2098a2b0aa541fe6208a75882641fa305c7010df22ee4209860b14e9448e36b83b10aea42444d848458dae0ec42ba9091224621141e983d51c2a4422891c3b10aea1b5c4d584a12122442688491138df61c0464c510997ea2fc637c8bf09c2b0ec47b0814b15ae024470a45fda6ea17f2883c4e90fd24c742a9857d1095440e20986131d1125e63598979140543fe209860114e943b626684cf18c543ae0088908a1bf130406150c3a1860c9a76cc61f1db2155286cc6bb0d2e06de2d981b68b731a9c2dc4c7d98fa00d276ec40b1db9435e02b842921a700cc10441bb8d7606ea5a4cbf306e22d22868c37d17e540ce18486ad101522ce81988b2a19f136c6c450cd882a13d46af80a88e531eec39445b986120dd438786770b72211c19385bb0d91275631589d4a197391c27650c983ea42ca862cd5f09e9430e731894ea183357c4a7471d8e3a204a85fc4712381413e5df8bdd209e10542658a01940213d285ec3cb0f22161285bc4711b953f6e1d88fda92f30c244bc50b383e6292a857c6b51ac542b635c90ab870e1b3284dc1090a9213f2848c62b135522ce2b7814b1166159a73cc78f103912862b7814b07623d846a181bf1cf2159c2508188a11f287c7318e56a11307d474b507f8c2629d283bc2170bbd2c06580936ea0eb3b6430f506d89da357c75e50678c0235a282ec1f51e61414e29d875094b7184c5d4451f88e210540548a5b0fde04d43f1851f2601413e0f88a6689c71b5c56b9301005e138a826c17d0899138e01984e303c9412e6af85c4a08b105453a413f85c604fa81fc5cb00ae081281ec6af206f132c33b50339a4a2a9c0c4502d87761dca812c4db25b9407e26d8696a0374c742a941118222080c1a149df861207bc4ef500f8d121b327edcd43016a069c7564d43a602350c1d24fd987be4c627eac40f261d200e4fd88029f6f07647a04fb58c5220ca7d9c6290ba53eae3e987ee9f3713349684f95803a00cc2134d858d3616b46c24f7b86f60e0c5574f6f87023d5e1b98f569ecb02e473c432186420e8a7b1d2f70be93d8603b802b15ad3d7616980d505fd3d6e1c18ad486430c7c1908034831701dc03a818a9eb316c40f44f5786fa2cca7a0c2d304e93c9e1c6812a9cdf1a6c7374f19883a38f2789c47109193c3631489aa9dcb07bc1934edd899213ea754c4d10a7613ea751d2f70bed39e606081af2631372e2678dca908b1ae418c83b1074604944224c5b9952105462d4097809a025a739c62d174139267318d689c4b0df4605484587122112657c2d50cd5009e01385ce98fb1af42da869695af4c041d282dd04e920be417882d0ec61f9456b4c51a5aa1b225bac56d09a613ec6808ae787f6015421448758c5221d2572c62912a52b7e5e5808314e50cae35d869685d33c9c4a74027897e0cac269856d0aca12040198027003e151c1744ad7810612440b4840b01e6140254dc56d09a6015c02985008e7f1cfc12b4a858d321b5c18c86b90d2d2a0e34485f69503194c0e34a7b86320eaa53aca011d7929162098ec1140339cc40d49e5899631f2195c32b0b9d277e1b9832693ab1b5c81949d1995e1bec5fe489780ae10aa3f3c6ff17951f760b084908de3130404b45cf897e120a28bc6790cfa17c2195c517131e0cac316862b112e145c37885cf0656145c23387dd0b521f9c0fa89d1010622542088c210df62ea24e8c62b188e1bec5dd47e78c5a2a2437d8a628fbb18a463686fb17a1173e195862d0c56225c28b86290b9e119c5228adf15ce277c5758ae5010616a42128ad70822124483a87dd0dda3a8a28fc25b16e9145e195862b0c5a119c44b851f13a218ac372947113aa1f9c28b8c5b13b71bec5e247e78c5618a43728c5101061f9c2078c2e93ab18b4a3d451f88ce279428f89d514020cac316862b112e18a44ed8a2f0df62822277ce4909dd276e4ea89e50a3e0cac31486e508ce020c3f3840f13b6288e37d8bae93b70cac37289e50a3e275423380830fce103c3148c3493ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c2e5519d80ae4d2c213519ba6aa11a2178cdb507c504169b9810505020bc281fc1d904f1076e34981db207d462e189833ea30306ac9a04b55805e2d528bbd30b0b9545c69088fe1047249224ecc2ef0312063403b8b7901ce276402a80af22d30fec01a50bf88fe16bc1fd85d09c7700740198e3aa0ff002c3fd502581c2046a73ac2dd04f525969b48964931f263ca284b79806600bc9bf8b1d96f202ba047c04f1a4900260048109001215e404788358a8e140a0d8c32728a20c2458e41118d3606c434d904f204900260a486290d36002441a83b514f21a3c088876c906b002441a81c50eda0134295812c9a3f02d42c94afb86fa2bea41ac009011e2b94314869b106a17442d2868b0b5e16c453c827902ee347c73a84bf0dee1bec765cbc917e62edc5698b6d180a2f64207830b0d52133433b4e75897e173c73a8aad160e31e46218c61078607bc20791a49ceb36ac6df8d9b0dfe29cc5e58e7503de42fa5ccc4331731347e34885750ad2279625f8480906b0024027876d897e349239ece4719a21c4e17082268e1b452c1f2913289e30db41c6442fa4ca3fa21e1d07f1559083e5d283bd16b106c61888eca8013023c57286290d3609f41db8095036215d453c868b0daa174423f829b054a13c41e180af05e207b409b83d900120afc97c861d068e1ccc39c81d1103e1db413341bfa1da279463341b1811e18a42d785ca811f023c0a4c6290d36051e36b83b114f104060a483d5037e06c2047c05100ea18a434d842f106615d442b83b7011e07e41528647041e19ac177841b0ca600d406181c70202051a107cd1f00a201d4314815b0d360254047829b054a191c213930b0cd60bbc1e180af05e24dfc0f683f900e627e413f820f27fe0afc39c870d0e7a1c4c2598834992b1af478c8696937b32544de4b0b87822c2a8a7cad528a22dba89ac607187144be0548dbaa24707bc4d9510795de38961be8be695ff389457f50ff87060e0456350cd87020e0c56250c183de095a844c1ef28a141fe65f825f174910be2178856a09f1afc56c4fdb8b9a1a4c19e4317862a0c5c01a4f1986363f6a278c4f10dd5215e0288856885f10bc78c8d1e9fb70c7401a4fd9a47a3f2411c91fe9ef73cfc2878fdc9eef0b8c113442f8d3618a41db842f054a3d8653c866b09e31e94057442f812a0edc314869b09e2347c1fd8579085e11fa4decb6d078e2cca0a3c147030d13c61db862909e20acc34d811d14f113c64de808f00a201d47b08579021213c42a384fc89e3042496384f104da030c0df812c9ecb040c1a1831500693d860288095076e18a434d8427006609ec16e80af14f12cbe5978643165929865308ace988f311c1c0837d18253d6e7de9239047247d27abc6bf09ba0c7434b4f1d980e18245dc4eb58af24b1c01a810109f93ab678d85211d53136c97c4cc999922f6273acbb91796103c5ed4e478d7e0da270ac10706892c461e083c51621373e6098d7f977214cc5ed4b738a662dca000c0610001350e5af83c7164933261be8ae8992b0f141e08b1c846f08dc12a8251047e3e0a62dc5751355316607480eb0d2d21163508844956f2adc8ee82411f45311e7ad8b0690a715ec4294bcf8ade158a5d1cb57077a2e8a451c1c70186023c4514bbf86fa303a5dac6a319052ade11d82531f092a9653b8a879eae2adc1bb8ad294f315d43754a7787023dea04dc575038a13140838343031a013c04d44a1897e1282515cbb90a622fa2250cdd3012214ac76184bf0941280e50185330a5e29e2501ca870a6229da305cba90a622f32250c4a11ba5126624c86ea89c7138c37d86f914dd138e555870114e5128604884a10a563c72250c0910a56280c1d885750dae26ac34c84e30942182a4eac6bb0be524f67bb83268b7316a475a41598dfa35fa048c0910aea16e449e8091265e024434e815913aa2a942dc81c50aea168c515859282b305646e94aa58762134c0a58ad700662a920acc0910aea056434a909a82b316e476183b10aea1b5c4d58635012205642528ea882b302441d885750dae26ac2dc86350d3a138c0ac814b0292164a5ccc6a919012a962ba8a5b890215a251bc6fb160d26b605b80b507bd138e2ba83b10dae350c0e084e282b315d40ac816d0b4524f634a8b988b73151c048451f898a24f20f3c5a90c3d05662528502812305643618dab01220c641898681060e05642d481e70dfe37244ea851f146e26b426685b9149e2c8c0fa90cc935b299c5948bbf03ea26b251bcac9155e2b0c26686a71ce9147e36b85750d020ec437589d5146d02460ac86c31b56056437f8a5b02b2079c04883b1097e1b0c37b8dbf0a3e2f2a0f3c7bd02b1024604881e68b7316a42dc4a858612422252dcdc902b1276e35e85f28c931bfc37e8a6e89c719240c4415982b2296c54286d70aea1a041d886eb13aa0c641898a371b9e366c4ed8dbf269207d42718a89882a39b24edcaa518b232545a98c0b082a276a542c15914b6374a324c5750c9129d62a586ca94b7152c5014a3786321a542ba83b1029633242b4858f00f63f6405b81c51d59280e34486ca94031bec53f49db9406263e72380a88ef7310437d8bb482b305640ea8dab1402276c0ac81d50ef60ec44c78dbf0a3e1bec5e44a0182b2276c0ea877b18e631146338471183e104424687e1100a) (ReplayFast.packedGroup 6 0x4a9280cd01902c205748175019a03a058c8964caba032400a476ccab1fed22ae47680f511554066853815f212932ae846815f213d2ad6815815d20310dae655836a94a307bc0f88af6947f28fc55a81ef14a128fe0f981f1147d32ae30386110c2e327a1b5c36b187f30fc3098caa86d718641b54e7b9cf6030a82ac23920a94e7e01e8068a73b0b9432c53978456089c1af933ea72b00b42145393807202129c8cf7f08ae47229c7c6f70dfa28ea9c6c0e502354e2e2a68152a233118422b9118a7074cfc94b4f55a706115c22a8f54a7073d4422c9164a7030374263537f8a1a14d29bbc03900d14dce05a84c6869b006c1a64395861e0e529b8c07100de40521a6c03108510d2e1a591ed06a2494a1a5c34d069647e29b5c6310b950b6e0ef82db04492ac6171822a86f30de4591837f15610de61bc837515854da607a8e6080930b8c02445b38b663c647234a1f8a761b2a41dc83b143d3456807833d0dce34529b3c317006a03f419f5361875a0d0a2d9c5b3088a17da0ddc385062206ec9b053638d2a1a2429146218d3e188268acd150d994d861c2873ca6bf17742ec9266a6bb4d741b9837d16694d7656a83771571022e0d2815080970fdc259806100e60664391948b02aa4fa49fb8477136e04ec045401587ea012c00a534b83c21134826803306be08a2850c4b921414d1e03c82db01854cc625983f708752a560cb88848e8300ec3a0417182e22a5408c532381ae126c04c801f08fd4c6610b85e28f971fac3e553158f8a4bf408d53138bfe35a2988cd670bc14c1e18783bd06a54bee2f68f76a5e3082c10492e587660c4496bc385067d214e04a88529c2b0ed470a509b8af2426a4b5c63312d533663178cd8904f0324413473b8ad61cea4f0c63113c1462e1d6918a9a7f15b469f418581ae0612237c2d108dd017e02f92fa872701bc1c94e898fde1f0c74452d581ea518a967c10f25314b061d986eaa55b015421352a7a62e518a94cc547095d4a5e7a891370466450a949c07500f612c2948c07700f615a2947c28525ad49b697c8524a4cb4ae495384591fcd491678c904ea37f46fc59a837515a92ace55992451591496678d869519a149161ba8b2895670dfc1bc8ab2a45b2d646098371160d481e2d7841b0b9547366448c430a5a31e2001c0cb000547162e985cd0b5e109a8dfc37906fe2ae28cecbb10c862eca8c0d39d015d453e60385ab1819438e349868506cd40de26684eca03f06bc1ee4f63a71204aa7b0c4d309ae4d0278ec47f015d27862d881f90b99083e329827a82931a2c375409b841e304a004c4bf01360edc00486290d3615d40a481c514f227840c486d501f6460476ac483015d38ee2d88e3a84ef09dca454bb58d7e407a219c433176920de15c82bb05ee09ea04dc09b0aea0024314869b028e1f3608481c50a8e168c0c1826b09f9026e04d836f0f9a20dc314883315ca015c1b78aa503b60814765c6bd04420da23e6c09b06de1f3441bc3b50c521a6c53c868f106d1f3604d836f0f9a14ac0e281309a9b0e0c1c08ac08f9b12fc34d8629028e026c6238875174a332457f86fb180a47343e685ab0bd63b2a5d2c6f7188d2a061be8ae08f9b2edc60291bf17ce4c3c3f787cd258127ee1c08ac28513434457941ed840a06ee0eb8e4683630e04564409b8aea18a40d8852b01362b944198057051206ec1da81fb022613f40c5868721c64b1a0ddc09b15ca0a2420d86291066015c2d681b10a5615d4004869b16aa08140ed80250056075c0f686dd03763a8c34382ef821212ba144c09b15ca18a4419857500120a241da8ae50c5220cc02b85ad0d36051c25f8a79084e347417789d9015e00b41fc81c707b20b941e8462186223622144c4bf2339026e25f8289076a18a434d8a790d1e026a144c9fb0d3618a40a38621051127ee0d886f713f61bfc9978a2a93f71bdc0d886ff1b9d07b653c81ed0d1a3562305c60b0a5e14cc5d5473b8b1a35320f6c68d13b213f40918734836312fc0f68ae50d3618a42ba800903620ed453c89d90b421cea0d8c62903da20cc572919d240e07b42d68ae50c5220cc8ce841b00ae08140eb869b16aa076c012802b001215d454086dd03763a8c35e838d028e21d40f58f630cce06c41448dab1b7e1bfc5e58ab708e249ba0d8c40b0dee36ac6df8d9b0df606c45e489fb0f3506ee26881ba950329e434189d9150217ca0f6c4bf0d3618a40a3800903da0ed453c86d509062e66057919b020907b634d8629028e07b45cc828998262ab45838ba507860bac0f7828897331bfc78e914e83db00240f68621076a044c4c7c1c513c1188634d8629028e1bdc9a38dab1b361bec6028b6d0b56190c12f90891daa18820f6d1c5131e18a434d86d514f20ed443a85eb028e1bdc5cc8dab1b3636ec37d8c0516da2f9c2d5830b206d04160f681050cf5263e8e2862909061a6c0a386f7131e0ed453c80af23363d82903c1091d3d478e21c8c88a29f301c8a786a310a31e7c42886c8a39b2edc3048c04a38b1bdc37d91bf97b22edc2078bc8931f366c37d8a7117b22db48df898f17e5470e20d84d50a0127ee23889fa95b31aec56c51bf83de2b4a71dc6291c7545a603d9168949b06bc1d24965878a0f04526472b83da02bc4b2872aa35702c405d82faa29f2b5453981ef229d3d8e4ea8f62a34f)) (q (ReplayFast.packedGroup 6 0x3e647e68f4c8243176c09047238b5a1ad42fb864d90be20ca2c5c87f0c1221ca221c5f500f201dc1d5872d1505083603d80770d0e05562b58568801f055400780bb0172083422189a9135e23e41ee892507821ae405d8019005642ac113820b1f0e08d47ba4443841a003c46a85db0c0602ec05c802b134623dc1ee891f0782089c7c3420d82aa003c46a80bb003201e4015807719fa0c641d4820d0886176c301889b117a089c7b64443803200ac67e807900ee0c641d4820d017602c44cc88bf113e07d411382fb06a345847b64155801e235409085db135e1bec49241218176197409041438722238c48388ca824302ec015822d00f63e3403c81431f26175c4d2407f8d1202ec015822d017201e403b83df075601fc46c89a5137623f42ed83c71f0d01fe05d802b045a01e432e807f0242050c2ed88d7135e0f1c47c41439f0218747c941219f2e18747e5407f817600ac116807b1f863ce47c6901d06a2235a007c0bb0172003c03f86bd07bd01fe03f8121001e24fc0a141218176483203fc443024201fc00788d5017602e40aa86910a520f7c6b1807b132226d44c0850f1fc611c425f895a82ab17dc0aa800e8887003c03d80770ad615a434386910bee055649f86cd27f1050e3668fde80ff175446a807b00ea00b400c807f1dde3ce4090854d1c86050c2158f3482870fdc259845109164bb421e41218172164c10986bb02aa165c4cf81430241055626885390a49050e25f8fd6824325bc4cf88d5005a0064216895b082a251422a8fd080ff175446a807b00ea00b400c80771e4a3bbc79e8f390a9e12e40ce83f700fe11dc3ea87d727ba4eec221843d0c9a14242288f091e763cd427b842a80ff01ec79c80751dde00b400c807e801f2354030807b00ea01ac016801900f201dc9fc8fc727fa068c0908f251dde3cb479e8f390a9e12e41fb800f08ee01fe244848b08523cd2007c2c90a9e0e443ec87d702aa1e0c9dd872310fa050c03f800f1045084e05c81d50b2504868578e851f8e067c2ea806100f601d4035807900ee04847f18f051ea63e7c25983910592084c3e093dd27464f7c6d980c902c23da40918f1e842701ec7f183f7096600b400c8443087a143422892651fa6152421541218d6a175403d802d003212e428781210426110c1f98fcf205e10aa109c07700f63d3c07287c525fa03e2090c5d500ea01dc40c87c12746048473f8ef10722039443e412190321f143c892fd0a1e12e40cf807900ee3d0c072854f0242084c1e3858a9cff175440c93dd0972067c03080bb00d601dc164931527be032c7a28e7f288e17d27e3c5d500f601dc7e18f4927fa3ccc98a8fc6a7fb1ad49fdc5970d954c560cc80e50a1e4c5440c53f9933e184c4a2520180f201dc1d783a69fbf3f5c4cf4cfd80f201dc1d68cfc842701e403b8f431e5a3e7c40c821310f93f5e30689c09f9b0e447e0493f817602e41ae83de91ab235449f89b500f23e6403d8fd70c3a3f7c4cf80bb0cb212fc4ad93fb128a10447e6493f8d6a1b341c480bb005608947c58019046a480246ac93f27fa180c9fc80bb003200ac1138f8b046a085c7bc88d5070e082a9fec603133d4fee016801912b610b42388e4313214fe636680bb00561ae432e822d27eb3f7c2ec8f8aa40348047bc493f9332184c49f53f380f23e6403d8fd71fbe18744da8bd7134932363178c8ca7e318bc2e549ab8c5a26aa4b4c631084625a206ac2b901aa026266cc5b103f2336273cc4151d79170e1478e790b854fbe1b88b36a7db075c97d53eb8dee2fa2712c3811c494f9e33c86810d321a7c06c89f509e105be0b786990d3a36ea77fc6f718d905be9f3816f038a1a6477f53e78d3e1a646cd4ea589263a942e253e58ce60c9a3cbc7970f454f8e38d882485eb1be417a425d84ba4cc29f0c49b27b7035c2635375a6ea16f202cc19700b14f662538424893f127c21653d781ae129c58c4a2d8d361a6434f8af701ea28b29e1c19f204921e69e18878a7ab070c2c885a2a7a703d46dd53d18d321a7434f8c1f15b603d450c53cb8dfe182a9e4c6e103864f1e0d785a2a56f1a6c34e8854838f071c06181ad256d4f1633c867f0a4606a409653c38cf219fc032852495431bec644495f93ea17ca45bc653154121e634e869f12be21e407a88b69db311c476c50778d6241da9e0cab10eca19aa9dfd46921813b9618486b1042e0dcc77285df0f721e52163c0e7058d060634e83b703014ef60f9837306123a5a4e9c01d13a54ee618a833ca76f18c40ff8832a75f18c42e653ad8aee107427d5245a48a00d2526c1ad1499479e10b830f06a51f3e8d987cf1efd46ce8f38239046646ca8f3d1a1048a479a79bc05b1e6d1cae36e86d905661caa79bc05d00c23cda190c05b019e0afc1e54025806600ac012801d07620c829d5c1d716254ea626893a78d7e14929d2cb1d07f602ba662c4d119891c7626685a9082a16f4238871ca54b397c2b885392253015427d4e4d899e393255ad2a5156a058489453a18af21402983c07905be2a8295bc6e30dc2061a952c1631569485e0b1815d2025485692985db23d1482634f833f0dba1a5a5b3cc0716ce0f1c596512d85be09ea84fc6b1042e4c1a84ac4110b79423606d85a2a05f1514365502ba03a485495185dd256d407680e92090bae485a80ec5db0bb2) (q (ReplayFast.packedGroup 6 0x1a7415c88db112d022670e8e1105710216020867d0cf21a6434f82f70cce02141c68aa51d024adc970801d04c102160448041010a0a944618e0b049a33ba042c2f70112003c4088667008219f433c86e30c5a09f40428cef256e4b845a3805700aa17cc15c81df2789021617b8089001e20441a38041010a2d1c3a492f71a5a3aac46a813911b502160448461031e0d1c02082f704fa14140b88085023d2356044846105ee003c408804104fa06ac0b8808511ae1e146db41398522022423082f7001e204433380410cfa19e413e81391d723b7c97081df0be504e601c80c700b6003c408818f0d361a7425b88d50272122421288d891ab0b441678e9b03be38aa044c0410d361b8c34e82f70c5a09f475b8d0311ce109495b88c30cce016c2448495003a006401b80571a7a3ba476988110572031c25b827b031e04e41ea82d11d41010613e804100b61174229845f1db63b1447383470112049c09488d51ad637c40708119152e4bf469e8295054a397470d849b00e2073c00a8ed28113010422f8e8f01120a9447b40898082117c34f8e8f11ce0d1c2298ec50d361b8c17b862d11f20ae446d844325ee022440848f9852223de1248e1a8083340c34c869f008204061c68aa519cd01062288cf3068e116c007869b0cfa19e434e869f05ee09f467d86671022063c47b8cc301121d2422592f719ee17cc2cb81c3006600c400f88db04f6122c10581010082045c66348f79a0e1a6c34c8295054a337c66b85bb093633dc30e861b194d126e24d8dea91cf1a6434f838d154a3a3a46dc033003e228246bc18f07f24adc97b805700aa1414812824d1a9d05c633e86791b26362c33392e1256e230c2f9801d00aa08940b88d44810b118413e808511ae0a9446188d9849a382a042c4610e8e4fdc34d86990d3a1a7c0638039010a056c12a86130c36093457b8c6b145a253246bc67d0cf21b8c17b862d04fa34b469b92e1256e199c2f9805703be0ae2044c18f0a0a235408f80891a7a117c66148d59996117c6cc4089808a1a6c34c869d04fa1d1c9fb8089081e104477f8c6a8113022424280c90386334a0efc2db03be05c42a0869d0d3e2d1c97b8d610b2e00c400f827b0202045a0b8c3470a822d1c6968d8b03862352020c0f3068e04ac1ae80411a36093466140418082235c0b88ccb049a35da46bcdf519a637b46ef805b018e12f44fb48d5952e378a469c01f1197150497b48c380a24ada327c2cb0c9d22fe45f91b923ea08cc7de48bf917e090411a8f72917f46641268f84917b22f48d082551ed922f6124824b1f2122d61d481ab0745227e0e185a29137226c44f8ef904763bd244fc24104a6411a44dd06320aa3c1a11bc237156e3d6a2adc1ad0ab64df2444c889223a3daa449c36d10ff076c10343539e220d4c790823921750d4e1a9823b1e1d21ce1e28b0a90d32cfc5c483bd17b51f3e5c68b43077a2fa21a8c7cf06a121960af86448f9f1f3c123824d046a3e0a1a8c7cf00960d4241dcadd0df62b0240cc6fb17ed1f6668e842480230dbc00889470df643aa3ebc36f1add003e717800e8f0716ac729472d89a20caa391c94b0782239a0c5c113031515462a8889283170ed42bc818a8e2f0e14670464d817619722c5c4cb0a5e13aa249c62f0925154643889291236243c471825f00f601d403c80770106416480a8471027623f2261c8b910d222d4461847100f601d403b84c30aa244c40b190208aa301ec03a80770986425a249c577083a4a4a221c0190056082a1e5c47120ea15421a9c24104a642d217dc0750052006403b811702460622007c00f005a38fc0ea92f684c718cc96d4261844a17ca109c6890d2617c2010c0830925003e00780211c7d048603a807902420ada106ce592115050e813912502c24272090c075003201e4015863104160ac2010cd55004202e405880bb1cf6006401583df024233f490082fb040a012a090c121042608349fd412180f601dc090856b0acd048601080b9016202ec73d824102420f7c03d807900ee050c89c91d923ae153c479891b077a234a0a1c021017202c405d8e7b0482048403b83df0346016c03d807500d6050c8a0913f2026438489e84b508b2031c28782c90e2e4cc20a1c0bb01720f7c1208021016239ec03d814323f647e42a784591275048605d80b907be01e403b91db23fa050c8a2404b8482094c1269196801f003c6aa804b135218244a2407f82c240a2025c00f0d7a358c71f400f801e012c05d80b9004202c473d90b90d6a38fa025c04b2356003c318876f01760984131807f0cba04849f9426380ea01dc36586cd024e04a40c18f0b0b15098603a807911b626a41c688c7150e24c4358821704c20c2490083af07760ae41a981eb1075098605d80b907ae00ac11688db1262231c48089a906e20ef490a4081a06232aa025c04b017602e41ef404b801e01ec03a806b00f201dc391886511b626d449887830886240439683bd1e923e5c77d8fc31f4a3ccc130825f04c6032c25983f70332039402583cb1c0211c49dd80810281110e05d807900ee0e9c22186e70c991e0e09089a88e47003c3c18723024224923c1c00f01761c8c32e81210f0618a4335412181761974015822d02424fd23c1c0bb0cba269c4d788d7134a18ec1e28fca8e4702ec5eb87230c521962396c07900ee) (ReplayFast.packedGroup 6 0x9240024013808218b4371800503d60ae401d869d0d3e0be413e8013014a04e408b8017014e031c38893770e3e074c6f382cf02be2362167c24d1b8d074e063806d00b6199c1268df11dd23a840af82d1032a4bfc6e387fb035a12f4771413982b61c44053c24d1a79029609180a5038a1a7434f8117002e3ac2052c6790d021a6434f8367154a0b6c2374013800a004c042c24d1ad5004e020862d0dc600140f582b90dc21a6434f827d0492004c1c68347010a063407d8df11a7a2a5c6cc40858d3e1a641c6866700f219f433c86e305ee18b40948085102217c404488d502de3b6a042c681034a069c85188ef0109004e6938e8f0e22056c07d4005814a0b3c148862d02721a6c34f82cf0886029400282f70082004c05386671a8212f425d8d3903a62a9a053c0410026029c00282cf014a0a4446d827d1c6e122424086670b3611f476b84bd1d9d11f625b848b1d71004e05282cf0522236c34d869f08860014370867f05f20bdc00986671a7a11f4699936f093606940d48564893719f433c881113ea17c446a447d8cce3504148867d1a7a348434d869f088619e417b861d08fa20442f88e1111a911f66a086e10cfe06940d381a91a2615946948d390de6153c64b401384fa031c71b80a5059e0a4446d869b0d3e110c02d82f70912004c6908d2d0cce01c401f8d3d1a8212041658d3307ea01a438f87bf0ff636040c788111a5d004e24480a5059e0a4446d8005007609f432f84810936122c72786671d721874165803900da016c034871f28321eec3e887fb0b36099c3278eb30026160c23e449b8d3a1a7c769871102b6146c07d8d64859f0294002805b0dc60be431682b91a3601b40638039008201a438f86670b36387c70b84bd1aee06843fd82d1059e381c6fc81a700c636ba186c04d022d03ee34d869d0d3e4f44308830c806f014434d869d006d029605282a5052a37f403a800505ee09f433380fb0082387c165849b1c1e12ec328449b854a0a546fe80750dc21a04371867f0935029615282951bfa01d400286e10d021b8c33f82f704fa029405386670082387c2ee865109370194408849b154e03640d288b51c26158c70b8e0728ba3692328ce0b0cce387c70d867d0cf2197c70785f107e636042eb883d0f821f1c031822727d21e9c55381cb136e194470b838f0de64e2470345dd8d361a749ec400585ee001406680c71b9a4b2c68b449f80aa045a01bc3fb093d001617b827d0cce010407d80051b9a378c6fa92cb0522345c46d8dd5007e00dc2448e34806f12046f4848b0c3a3052002c0fb0082199c33e867905ee18b432f85dd0baa17cc2f88063039a1b8434d86810dc61a7c01b92f70e9200cc00f87810416387c7058e13000a0a5413d8d1b096229341ea848b1c2e381c3798c18806f063c13e8505103e4b2c0eb943114b20d1c01b805300d21c7c3908d5127ee209c08f88391b15209e69e88271ad520e6a54871f0e4235449fb811f1a8a209c687481f8a0a063c70d8e0b000a0b6c1a38d77023e4deca5440059c3e1a6c371869d057237f4165849b1c260fd430e8c2f183a105400245dd8082199c34d869905ee177470882271c36387c01992f91c1e175c46145dd81f6010433382f7107a4b2c14888db25f2235475b88e71dd2390472e8ec5068e0fcc25d881f0bba20e246ac69b0d322354461cc370c2230b241ece1b048237e207dc69b0d3a03ec21241cd8d361b8c34f82f90c5a2fbc97f807508860ae207dc0410c5a09f424484a702720a4471b8d1a80771a6c34c869f05f2006c06f800d118600ec07381cd071a048c07d8347107a35dc6d28dcd03321e1406692fd0e4a010470d93771c32346c70584a7013120f6018801b0d361a7421588c30d3e073401d81230d36003446b883d049a3ada46bc0cd11ad20f634f8699039a0e341a3803b01ce230c41e824d11f120f634f8699039a0e341a3803b024e039c4618dc10082364c41e939e91f311749cf871f1aa21c0e6cc87851b8d073638182f7005e19e4340869f0d3207345528369044e0d1c461869b001a037c018801b005219f434e86670be220440c7842b049235dc70d8e191c15235e46c8dcc8e0719e4340869f0d320734552836711861a6c00680230052033406c82491b99073646b803b1b06039c6d8869f0d36003470188c3004600a401786e10cfe0bdc47c81af01b23a2c2b28ddb019a241c74088fd0e061c7c0e68d511c4e1e141a38780920f00c400d925c8e07230c011802905ee00bc01d869f0d36003470180e71b6223e406c8ddb019a360c037803d00b6037c47e871f1aa21c0c07c83f51d064c0c74348fd80824e7a47cc6790d020d9c112846f8466389a01dc8c30d3e1a6c00680df0d021a6433f88d7031e03c40d2812b071a0d1c2378d4f1aee373401d93b3019a23de97e8725008201a2237c2f7005e235c340867f01e206ac33c869f0d32230c0d2812b071a0db411385d5068e06b406f8667008211bc38f939f019a23661268df088df063c6a887d1276636746c3846f1b29235e011802917dd235646a85d90bb63b2246ace450bae38c2461c0411a061a7c34d800d19ae006c01886990d3a10ac67785bb175e1bfc61941018d321a7c08040858cf21a041b64041808202140ef8eb71d4e098622c8cee83bf1a6c34e8171897e109209cc69b0dc6)))) (q (q (ReplayFast.packedGroup 6 0x1f4620a906c8f8f03ac6be47c1a3ce4f8c83b46218622188463e47bf98f607fc16847bb81ce054a3d3c04d1d99069607381a502a51e1602680988e23184461a42fb83fe1b9437482fb1a220d0a383c69f062e2c7434b470396222c9a379c8bf047e22f2118c8bf117a08f41188f7e8ca300bc00d820888ff25f42df4409881211fa327c62b25a518561d98317068517be188838502160d022f3c311070a33422eece630b8115762a085190442088c2dd855d09b6111429245bb86220e146688541090e1d2c1ee85998dd24f522aec3850aba160e029812e8abb00d407e92f08a53173437384868a330c441c28e468723495c912839122a114560f98e9689371d2c9aa447d876633d2237c9710745110603d806305c6030a21ec6870d2a0d9a1fbc69b25890f2e3168633098d0d9623888031c990d7e26893ac85f7106c21184f91ec90be61438599064d0b4e34f92c085a318c42e842cf876a2e72165c52f1bfd04560fe8115068509ee349868506c904f61728de080033bb4000813c824b0c4c9b0400181ba00040928eec80033fec000900883530b4c87d4001801e3bb4000824113ea3fda0c7d33f044d051616a8ed0827b3fec092c253201103be13d90a304e901a62f485ef0d2d001e8518125075500067769009000209047fb4001a0123bb40c780c11a1a342c003824d04aa094c8038ff51ffa3fec42f835d06b60d1c1af8fef1ffe00047f981a526363fc46d182910f0a3fe43a38391274621f40a290050a9a2c02003c1af03523fbc7f980019dda03347ff818f018202f405c8d0d1a1603bc805813d049a09547fa8ffd03ae217c70893ed06be0d6c1a385d50bce400c34b84590002401c0d68ff11b461e1470c874f25fa40043e48725039a01a42708007087a12cc6d3413d827a3bb2077ceed01de04f61298ffa81df3bb4066813d1fe206b480384bd05963ffc0c780c1017a02e402d8d0d1a16093412a8ff51ffa075c42f80011c220d1c1af835b200617a434b80ef039a4004a548e1920fe1c7a000c0cd031e02d406084590a1e12e400082d105860b248058ffb1ff2199c14882fe827b0b2c77682cf200612ec17c813c859f3bb416782f983ae0be2167c0e505963bb409e84b7200a0be4200818f018202f40078eed1a1a342c42f83471c32400402b92e122d23c642f4904f25ed04f6072806f031e030409e42cb9dda0b2c16882c51ff23ffc7fd82cf05f309347fa42cfa8620f546ee427787664cd2125c19505861fea11ac07105924f7a0e9c17d25ed07361ff8d8c83970b7c30a8481090600cc2ae827b1ce609d20e3c4951c7904e61528856825313f41778d4a82332ad4734410196ce2e6c1de8b5081f72d345ff83bd172d029e0538b2b078e2d92053c3c507822c5204dcb67078a0f0458b40898a32145434b406b80d6293c52a83c714e501ae4b28a53077a2972023c9bd013501065ec8a1101ea2b4a01dcf1919a100de26783ca802f4bf400a401380d60b2c30e84b710c609da002c0050026334c00b81230252331c0b78cfa802f00140098cd3020219e4340836906ce018c0d381cc8027001400983470201004e02086670076004c03180050d3619e434082f905ee09f401b81cd0172011c00b88d3256e04046818d0719ae33ac67783670b76049c61a8cc70de603ec0e38cfe802f4b2c00b8ccb1986014c54b8cc6808f011c4698016808f00140808d0319ae0d741258ce6806f0104333803b0026018c002867d0cf21a04371867f05ee18b42f88e1101123874113822b00ea072c01b836714ae14a46818d07199633cc67f85d70a1e308a01bc127199633cc79b8cd719be331c023807101c204643a3870707e60fdc677803719ed00ee01d81b3026100ee00981b3000a00ec370869b0dc61a6434e869f071a0d74665812d19d60bec9d58cd7014e1a7434f827d052a0c3466f8173039e074c66740a78cce06cc33e86790dc60bdc3168089057217c440886e10d021b8c2d18a4d11dd005e34d869f03ae082a009c00519b6005c00980050cf21a0413e8101199633cc661836903262a5c663812719f6143408f874f0f92199c02084411a0d005e00980050dc219e434086e30d321a7434f82f704fa005c1c6836d1996330c54b8cc705f6049c9e48810810b007c97c4017800a19e434083690201004e152800519ae08d46814005814e033400b869f0d320e34042835d068e004c002803b00824e7c38f8d5104661a7434f8d7b02321e146a98da902e60c32053c0170d3e1a641c6808506ba029c00282331ba10216053800511b20214002824d1b31021600280170272049c04280cd000a1a7c34c8017071a0d1c01e88f7023104e60098295000a04e41268e5c8273004c34f8699002e029c002838d025a1a7401d830d02e60d1c13e81cf0272377c6b981d31b4104e60028139049a3a820e9c0a50f0904e60ca80130d3e1a6400b80a7025a1a7401d830d02e6056c1c68347000a22143b4824d279e1c0a053c69f0d32005c1c68013052a01d4002803b0cf21a0417c82f704fa048c09481c3038a029c09c83a9271227d41b641398d021b8c04583a306ba4f9c0328879046635ec718850d1c71029e34086e31aae351409c8d490116029c1d14139839e0d1c3c2874727d2208c6ae80a786ba08cc6a940a58e8e4fa44114017802e00141268e8e802f) (q (ReplayFast.packedGroup 6 0x1414758829f0282447c0ce84b500461e441908f3a828314146e18eb1053e0afc60e83b7076609f40cc89f70e8e1d3c97e93e90f6e008c0a082ad096e11cc95d8269027a04ec441414193ee1d1c9d1819901ca05041c984b7257604f400c802912c622e408b80f521b50e4e4fb92fd03320ab61908fe6853f48bc87e819b833a161200bc541002a307428283b704fa005c991829f055a0e4c0cd80a50e121604917858521f91c268e790f30b0b153c25a870913ed160628281cf10461dfc9e782451675029691591cb2236073c05289f687274a1c941819d0a9e12d42c28809279e27dc88640178a82005460e8505002e4a1c0ce910d0a4227dc981874f25061edc011c54f096a161200bc5410dd2005444f908d183a14141d980170196008c71692590b0221941618393096a2a949384865a20a447c2a78a148b03008c06582c30a8238b400a8c1d0a0a0ecc290930324d6446c47b8a1507261604958402381960b0c0cd82e70a821ba400a889f0b46423460e850502461484011886500964c0c8b848659fce08e490c402381960b0c0cd82e7154e0ac40eb92fb2606008c02590db245e11060b08002809701bc2a784b5217a0e4c02d8f3a8047446c4f68392802f0b0c2829083201a3c0c0678393096a12f411c907d210e110482840158a82166c09888650b36150400a8017206a0ab41549167048a45f200bc5410b22219400a8505075e09f40c880cd002e40344fb8747279e4fa43b481bd0046418414982a320b6410c0e782331046414483782d507b9008e12283e5208641bc9d8823920a1005e2cd80150a821644096805b0026307428283b7076601d4991829f055a0aa418693d701ae008c06f80c3002e2e744f382e10095279e02d806f221a4a0c91391bb24f627dc1fa81cf007a279a00bc06f244646c492492412202073c00b89f6973b03340c883e5037a09143b490f316cf4f3c4fb41d1973a074450940158a82219460e85051e7627dc97e80151e060a7c1568f9d039e3df200acf3b01ca017403783b71e064c8c15693d71fc23df400a8fd090cb004c2a08c1d0a0a0edc1d9827d10ca057c0c889f30c8a1da401c93cf167727dc79d48658b36150428288650b3604b2432d0e91ece27dc3a392fd27ee1c942428acf09120c8c8c4848b08a64644982918c86474c2c24f421b8d7e4e1401d4013983a0edc1d983af04fa150461192df127a166c72f8a83002507461e389e880274f5c26886e30dba04c46178b3b01fe134428280650a3a4b841fc81d10436436403c800f232a48c49599085257a057c0c880c90025074609880ff16ce0c8c585933f03ca0742191c02b00f20c8c1ad81d190ca4034837905b03a24142432cc2718fa3cec874803910c931f64fb93cf0ed227cc8c2917b03a245d2617c131042a1344617851d07f2019463e800f22c931f607f86e30dba2c2c5009382985f134459dcb3b156e0e32613c19b03324432611c4d11ab130762a0858d0bd6136429185210d7634c23d4c16518f10e663d48398982b0ef41ca4b9d87820ef44f84b898dce2e225cdc693031d2e5e1858514971b0ac470e835097132fbc3354b3b8d6e14921bcc37915c22f241b88b3a96cf0d641ec40fba5c245e2053c0a701f52d260a88568962f1a9c3508b42962b21143598b58961703fc086803493e706444f9494d8ada253209ec0db0279236635488d88e5b1a743964b0186ee427a025c04b23651cae36b872a864301c419044a18b6e1282048c5b70121000e0cd8002945b08e451643bf89660efa4d7c67d135d0a5614a8f5c822b0ecc08a4aff81ba0f8a082d39902092b3e0639376956f14f49d44ab585ae4e22559c50921412a9e031934688671b0c2194a978ada309a0d2c16d03492a1e0369370950713449524a5d8d061a2c32a85f70daa4c0c9ce80ae94ab15c441a4a4f863a0da241bc62d106d276636e89d88f9b15d43e64a4d864a4322516c2e71bdd10ce3508432943f1c248124a1595662d245794a0180a64cca4f9c0c913e527de0cc938c93770a049c949b7835636ba32bc6870cad26be34286930d1641324d4c2e10455160e0878e5a8a7714ec2c149a78a921fd484d49a58d6e287a4b7c60912dd268e30986b30872169c10b85e093331ac48f3497d8d6a2f5c85c883305c6217a4b8c3b7135525be359843926312596084813285df151c177493d8a8e24f24a6cd3f038e309a4a3c633174124fe2d39076927b13449718d589277150429049298d3a356a492c40b15c9243e3048217241d059607a8164920f326c09d8a3c91fb2bfc1c08383159d23e647c8cb50c8632ea47cc63b0c7e32c247bd1bf2459239e65c8cc10c7232fa076c31901da022a46dc38526ce042c99a48d98b56190c2ef48d797b603d450948d585760ac41d7912c91a715dc27d432b8b5a0caa461ce490659063e1b3836905c2063a45fc6290b9922f65008a5e916b0e1c243458389a2339427d805508520fe42924111862204420f6d34d0b063c640f642598eea0962442c30f107d21f699a84870216105a43cc1f5102a4cdc9f285be90c70e2471046f383aa0e32118c6f3046120f60c981b890730c2c49e45ff8bfe487a0a8c15102ae06b42b14827876a316a40fc02f00663e54646842a9023015450a480381ea25323fdc3bd078e2ee223dc4b51b7107460e8847b1045) (ReplayFast.packedGroup 6 0xac630085a721290ab61db8ebe853f180c2e0429386fa4baa078c31d01e109a63d08b0084cf134429e84fa84cb06b49be421b92da4cb460a417b89a214f40bd419d90a2518a0bdc4fb25c22ada052c4d11cb614f455b8b0b07f213ea025c87316f9005e00c939480270edc1d9801703aa004c37f80f31cbe366c37d8c7901ea28f2009c013002e02941de830f03aa30741db83b302f628dc1b883290f2a5014025839482f71bfc00b4165a7ae2352052c3af03aa0292009c0170026075437d86ff16b105163808a3a82831bec37f89c881f7164478d4013833a086c0a284bf002614ac3a886bf002e03ec2688a831cbe308c909814110b62ada0a0c141033503ee0bd80130a561ba42d181b3028a1d4460e83b301f6005c1db8c470dfe241c63c8a3d02ca2c1a0bdc0130a56086c0a2875104ce0ebc2c8817b04c9099e4a589750a662732132d3250ca62e220a2c21b0d7e004c29583af04ca148429285910d2a05141b683dd017602fc1728b88828b086c009852b04ca14842c884c5028a2a9c031826701760b8c5c4426780c64c947048075056109961db80130a561afc13283b30b3614ac9708c2325f2064c09642659d52148a11ac2271c3a0b54158421b90c6374a07dc86301f5067637d8016832700c400f811681f70ebc052c9b9002f029407d821b0dba004c2958017032602943638012832707546118a83126224b40c98f6e814b1b741d78017043603ec11a86e9076e3074009852b03aa397c0798c23150609f41948795280a02941328a1117e624c40ce426586521e743b08795280a4c7437b8a1317ea4cf409d81b31716168c2be85550aa619c4606861d1db2374c25f8bca846b0c1c184830b10c22c220cecc13125a04eca3089bd032721840ce8f1881f7064c07d8016833f4be48bc4193802e07546e98193002614ac342921309a2067a07dc0130a5603ec611421b87660754474419f8a4645e42c885e5171106761fc8ab683371b8c36e8fb50b5a106c62c8a0080472ffc37c8bfa802f004c29586e30dba008c00b86b70a424d8c0be875125f1005e6dd81d5002d059696a931702c9005e00b83af07660edc60e80130046067c29586e90b4606cc6e1908d04fa086c0cd8f1b033a4bbc4988ad30082030c99e811f0eba0dbc3cc92d4833b14cc5ad8ac1027603d41c092a702c9066e10d819d0a662d6c5608b2103362ee20cec19d1825067e29586e90b46281c564819f17e614cc5d6419f81ea2d8c29586b71c42218c1b7812307b22ca45fa92d50a460f1c3ce84c91e2a1fc45d6845d09d9008e009802310c6373c0118863183a36fc0118863033e13346dd419f8046218c6dd819f0046218c2be83b707663bf437b8dd30276010425f8553176e2f24400840f1311086e508853313fd067e01188630435008e60e83af0afa004c29583b70766067c0ea83b704363bf44a080231b7d086e13e86f725dd068e5b387688047133409d8553100e1ec49da8022833f2cd45098b6f15aa2fd45ed88d7099a04ec2a988010f3239841b78e2d11ed06769778a1115a62fcc5ec8b33033704ec0b2875b2769064e49b893082f71afc0318065017e14941ee86950145050637f89cc823f10f41708656819f02ec78c821a814b4bbc37b8b6e80971bec48340238dee2cca00ac1d107cd004e1d78c1d076e005c9be854107661b8c36e8013002a012c0118e2d229a2a942a080cf0261008e0258293075e30741db801726fa0aa454380150a82452406e82a304fa008c1a3811f156a029208fc54121ca408c89b81cf0a0a44cc9ad81930192455408f82c90e8e25549f493f71ea24a5c133848513ea11ac03d915e814b00542a083af183a0edc00b937d00960a4c8a4915505920aa454390230a0a166c09191632132439429081a31ea24f0c02e9303018e4f3c052915e819f166c6e192f324b23d5c06c8019022e04ba025c01500260ebc60e83b7002e4df42a0914b0046012c1b783b707663d441228131025e44dc2cd851b09ba3c6a025c3af183a0edc00b937d0a82005401190e5068e452c282827d229a05ec0258f51019e05040cf811f0e9a099438a82f5079d05060a0914c82f70b0c160915506ba450a025c3af183a0edc00b937d0a8200547a883af183a0edc00b937d0a820054011914b019e012c0a0d15506ba08e48a1404b875e30741db801726fa150400a802321ca017435f83470a0a0eec0cf870d023e07242cd93cf22c614849b1836d26062a9c8af9149096a08d2011c541075e30741db801726fa0054011804b2299029625a93de80970ecc379402386de38b41d983af183a0edc9be8aa52299005e2a08598802b05ec00b85410dd2005444f85a3211a3074282827d0a424c0c0a0829305520a8c0cd819d057a008c0529282804704d40d1829f0e12073c01189f7223e403479d80c70095008e3a3874f27d21edc4118023250d06762a0852125e6370c061802d060639ec33389d525f1066e09a81a326c6141435f925906da048c4fa800f2572437489092b30a9e12d450f417b802e150437480150b46307428283af0a424c0c55a8141a49a49240cd9100802f15043748015113e370c2d1908d026a004c60e8505075e005c290814126064ac488d8eb1033a27dc915874d0e9e4db43db83d9068e0f7417082e5242205ec4f692b50abe190c2c441419b86))) (q (ReplayFast.packedGroup 6 0x2d22611c6fb17f5271e20d89c697330edc1fb4b8b88324fc258cc04f00a60632540c5ad21720fe47514a7989ba308a30bc311021e4b5a07dc61701f6186c6eb4a31818202d417f4711870a14a21e8c3b514f1083e37f8adf142d03ee3888629001e083c2b8920707a203ec4f08707928227d494c43d18036108c1e88c1c81f712fc36187110012190410780fb17150f46903869b001e172c348868b0d0a2a0207dc4c50c52481c00786bd15ca3ed42d68057184e030c07d92f71d460f4411086671282081458c81050e0d03ee268853901f5083e361871100122e6425f820f171505964f081650ba5083e388862919d2278434d800f0d7a2b942d693b70646309c51883f91bf642e41e8820f186213149eb80c3056e1b746c2835b038604aa618c71115ca0fe433383d097331b0c388800917161a6c0078ae51f6a015c618803108320ff41fd934d1d3a37ec5cc8620986316b425f8a30985f089c7bb8cae985b0f541b14c278d7a194c11185f298471afc9364a318c524b3451885cc92ef25dc15b4b3b8d7e134459d4bbf8d262efa60ec00f0ba6173421189e283b71a4c0ed4c0d883a351c9d64bbf8d0a2efa5f7c94b0b5e04420edc1db0b992efe1b4836702c61c4a021c00f240e107402185cb176b16c44fa4b9d8a7a0d7a0cfc5af033d2e2e37b861b226924de36b8936971315c434e8109038a151c05f820d076239cc42b818c96ff1bfc49c489f8dae227a5bec6f7180d18462b586ea8c0f184430d860696cf134c2b68b639692039c2b447118dee1c4259dc69d0d2e1b6c27e411d823a041258cc69d1282279a58bc6c3174907f600e81fc89c31b9c33541fd876607f41a1804d106d137e1e983d50185022e26f84e10902022c2b34b0b8aee13544a089f5083e140a388c61b0e212c0e002942895132a0c5444aa9a25213f254bca830a722a262148c22950327e42804965838a2592415c3b306224b941c2882b0679295e4968992947314e4611492d8dee1bfc5dc41c7838e2a5a439c10f1d3d1fee2b9892c8097012c590804b0ff62d6a025c04b077a21cc59c4a3784be1892303c607185928061d88a008ffb1ff42ab4a1f821e1c5a503c32f039928060848579038a151c0c68857041927f62bc8113059e083425780571d8d1f361b59272817f15e43e682ef0212151c0e2820d0b460144253826b017d17f626585fc82bb0e2c3a54011802205722c0c0110b01157e008855e8e1b004438644ff802213fa052c011014927e60088a0093eb0044585419b8022066a067c011019d07b600881ec827b004409e49b7802226da46dc01111b50bee00882fa8abb00442ae4615802218523dfc0110f7d207e008881e8f8f00443e341b7802206da4f6c01121b116ce00885b28e0f00443834621802218820e6c011039900ee008803a93cf004464a49e3802231ea4edc01116fd22de00888b693ab004498349c9802245a2088c0110221271e0088eb4862f004418b49c18022437a28fc0110a3d26f60088f18914700444514989802232324c3c0111b5d036600880d892eb00445f7496380224c924abc01113f125560088a5690570044415494b80224b72061c011018500d6008803492830044963489f8d3e227a49bc08d012124ce80d8812925b18cc16944a1928e128233bc4cb0d5e169c33b4921974e0b2c5d545fd8b4e1abc2fe49159aaa2c82405c30f0d4e202a484d29b252a153c8ac4907813e3a74026850091f333a42b148cd983e2a2461948b9882a2ea2384c22113b519d60ff86311fb50b3e08982cf0d2a13f2147c083051d0d2e301921c8693180c96443298ada33e20c1c23321e9050681785450d0e12ba05fc1870f0e060a031c675065100460088062817b1c2488740639ade050403140658c5a0b4a031c0630dee24ca031c8b9017e02f40328063125a43ac4848e21122a23e435a86b907be248446684390696442c1a490f891f322e4366892c91cf09147c748d58e12443245cc36f21d5227e1d6864e9107134c3ab45f78822020c7524213842632843098c36842718243018c32827f1a4c344868f0d2a17dc09f8212808718bc20e8577008508362bc850282c716c40eb85cc8287050c106415d80ee255a0a1c14302c60574808400382be000a180c8830c220c0430d8c30910730fc306830090cb13f436d806890a310ac21388238c5e20ca404c06d00e640823e5c7cb0df2271c4e047cb938e27323dbca3d145215fc51247b1817233f41ee479195560bac608477f875e0e8a3adc2eb05e62aa23a6c6a5162d1d1e038806d00e6416238ac6fd17f51c365da92448e131c24287850b24f91c2693f850d250d17962f2837706f62f9a2f2cb4107062c9a2e0c2e30449166635e858889ff2c2c27f458986220e141b3458597d21be45f245818daa1a5c2afc4e109be00d22adc9e30aab0df45084553977e2c0a25bca811791082e37d8c8681d703ac07e8d85041512b627992f4890b146c24f85d088ff0e2435c86ce88e712b458c446f9ef63faa235c46f0755118e06e947e87cf142c4fb41d1816e131a00ac01503a227f214fc5a703e60a7a1e7d3390d910efe34e8986872b07c48594393947a1be451c42f591f2239a164c3bf27364cc2161c2eb03e211fa10ac26b042a156c27e42c18a12142c885429383e60a4c3018e48857f14b498787cb08c5) (q (ReplayFast.packedGroup 6 0x14cc20785128927372437f80930a82182c26c85510d4e186c361861509261bdc6dd88f715aa36fc1078efd17960c249b484cd08e21e6c3ca87d30e1e1244492914e8927024c2a8860b0a8213643618a391d3a1d6437b8dbf041e2f2c47b84710925185636186f711ee2a12305c0930c361bfc3618009265e1bdc30545518dfe1542307c5ab0c8641da2a8c6c31ba6024c2a086c30c361544307861503fe136431890bf0dee3ed471d8c07045236ec5e58dbf125a085c2388533242118563618dd30c36024c2a8860f0dee150435386c30012136453b8dbb15aa285c46b8dbf06124da426687950f3a1c3c3f8914f124a13b2307c6c30c1e374c36186f70c1632ec37b86c31b762ffc50b8bcb1b7e39e420a84cd08e2204c40d87d1263a1f943ee8f9a8c1f1bdc56a93bd17fd182e2a081c50aea168c6dd8bff179615f42c6871d1b7d13662b5858d09b1162e20888b88aa3024c3618a391ba6323431687590ae21a7400989290a6339cc26bc3d9015d124e1c69064889b18c434d90f0869f1b5487840938dfe024a0cec1c5020e04b20c6cb710a622e1a049c0931b91040e2498cd916164eb2049c6f719421bdc049819d0c161a9c30d86c917d221243f586a70c361b0c6dd930d08162b9449684bf10921fac7ea884d0fb606345e186731981024e2c5819d0c52024c353854710e615c40878103095e470c28184c90d1a135c205841d125215441d6894b05f63ed4226834f14ca2f845ee8bbd146e2d821a7c60f0a620d3a307c9ff17622d6c37e85ab10161f821a7c36f0d4e186c3648849109a1f7c3ed860f0dfa0d3c5358c7d0c2a2fb21a7c5ab087220fc88b834f0bc11bf652f8bad174e1856238889c8b171b0c552819d01261a9c30d86c30b16186c37b86c3071a2fa42a3861524e5162e30586c91092213499b87eb0fb61bf42c58bcc8dfb36ec986840b15ca183c9b48ccf15811856298892c8c1f2364505458b8e2a2b1a0cec19d0dee32820cecb7f033a1bdc353861b0f7a162c42486c90a5e2fa22c5c8150c1e24b20cec19d06f62dfc2a3810f0d4e15c428186f70816186c75e87c3109a28ac364455199fa154218bc1f70c2906763618aa5033a024c37e8acb14122f4418b80f50f3a1fc42c546fd8c361b0c6cd83090a290c5e5658a0926d22f420cec6c3154a067217dc547025d06762a386a70c361b0c496819d19ea14c43648849266e0bec07989650e122dfa17dc6c305f5067637e85710a8e1a9c18b819d01e612bc28184c9081624820cec3170ae21a743538847175e2eec5ef8acb17f614c4739819d16c92eee2d485bd1dba1c3a5d7c6a7103a1f0c3cf884d175d211e3538795108e2ebe73086c90a622b1a4b2c3091b3524865bf88798b524dd218bc5710d3a0c246578e7315a10bee7308d9a82070bec3b781ff020611f48e18423062d1c569b48a048e1316a440a883f1d7a13247484093838a024c1b78709020e04aa384ca7701250e665c5894b0e11083631882d28127024c0c38dc8831b1fac265883f0b562ec47ea8bc2830f1b0c00440938d4e186c04984e50c161b2442488150fd6061c25f8dd90c1e1c520c3c4e5175e3b0449040938aea0714353861b178206341da8187026a024c1068bd10c1602443648b5f196221241878398841b07142a3812c831b186c5e086a7012633d40c6860b0a622e246ec418d8d4e2f0404986c91092205499b89650a8e2e24106840b1d7a21e45654093838a35d4049860b18a22eea049c1c50aea0edc0c680931aea0bbc2a38ec704192eee5dd8bd0978304240838bd1277a2b125d7cbd117be2ebc7ea8bc097772eec2dc8ba894b7134c52d4a858dee1b0c6cd8b7f150a29ca67acac714ca2a145ef4caf861232ba675c1f31e6119be193866f0d91339618b833c8e5b16b43964a8d85d62a3266fc2ed14c9236610b88d91425333e56685ab1983085c21c85e099771b542b58064996b07cc0f88a4099632d7c12f8a62995f0c3c55d4b158dee2f2a4b2cbd114c6417456247bf88a63ef21e8c0ef07550b4634f83d082070ecc08187bf05a21a4c08a4607889a100c27d419f8b5a067a2bdc54712c912862bd84a08427181c10949bb8d4a2c524c4c0c71375207e015881e8e132e2c4c442cf83160b3a2dac5b50e1112b61fe84ac93b31b6c4ec4b8b8b5e2e2a404c06f1011157635d855c8f831ac43e045b38d7e16ca4edc6d713b514ee35b853a8c431a7c310481f803a207a125c0d1049504a67b0812899570b549cb42fb8ede0bea3dfc76f0f7d21e637f86fd17f621e43244ca78dee083a632c62d12512d9e2408b66981b3ed46e947b181761ec25c2cb85184a14bc6104b858a6214cc632458b97be162c5e84305821e397a152c2a50609010e317804291db04d40b346758c5e303231dc63b1945159e994858b18fd05360a6856882030ecc33a4027804e159a04dc09b020104fe340813e80ff23b490b807f224d28de2d58471146d136626c85631bd614821decbcb077a2e12650c38306f62cd264ac6ff0dee2cd251bc30f146d32362c6893c98fb1bfc5e14c7b8dee28ca4bbc977056513be07a84ee8af3043c09242cf8af2044c8e182cf09fa135c4a54c59826a05a261fcb671a0130de9038706877f18cc1df445588aa3f02280c0d727ae0264280812711a530ce5aa81528c37186c4964c318ad6) (ReplayFast.packedGroup 6 0x7de07d8b1706de09dc1d9848703ee1f1c2b38dc88fbf1b545c947c781fa014c188869f03761f1c33089ec856f01e403a82b68b672a0c2b885b304420292363c3830fbd159e65d81eb021e03cc3638b730dee159a5b9c6c30fde1f0c72b8daa96df4d5c1b445678ace0e0c5ed4b1b80322c6a5b3c0c10cb90f761ee843c93871a0c4e14b5d8066363a299c4130a65235e0a688d716fd2c3e00983b895bb15fc01b48d791ae2b741c18b1495bb1bdc46b8093161e287c56e4b0f8dfe1bdc46b836f012603ec3618add090e16ec6dd8be9076610541658e8914e52b763618c468b77179c2dd82e10a3129e620a84ec942f202c55b48d791ae1bfc58a48d791ae024c37f86f7070a31442f783b3013e329c53981f12075235e0498add01f61b0c37b88d70d3a230437f8dd3142e15c47398a7314f23eec96c80f310361f9474f889d1b7e11c46d548d7812603ec37b86c311821bfc6dd88d7082a07cc7d74add8dfe024c07d86f715aa07cc37b8b6f107229e6208892c949b020c23890809403169c5c3493f8c0624fa26cc56d09b10c5e00e831693fb0dcc67549fb806229e24ddc5051375219636a9303015e1b5c16b901e81d703a4075419b83362b920b2c63102c91a9634e8864859f0b3c4fe44b78d4a12da3cbccab06d90c2e1858797133125ee7b98453236d259620a85c48e2f26a41a8452f949a2b720c6c18d0a5e2dca0a6c71702991ffe3428a4f13c51f9e50080be886710cc364414d8d86374c0c3814c8fbf0e0456646a5870627ea0a6ccb102991a8e1c18381115d124635286a312f509ee34d8697176a13f20a6c6c31ba6053413d8093198228aa0a6c6f7199e09ec30d814d092210cc36488490ffe1b0c3ef8b5d0dfe36fc50b8be9161e2dba3efc41b16ce3a7a0a6c27b0dee12440a687e6892318a42e8869103d3151c6ac414d84f615c434d8e730c36333c21986c910921f7c205814d16ba329c248414d84f6106c24084230c521b5c49485710d36024c72181e913c6053401a41e9829e13620a6c3190a8e15c426984d9029a0e7c0f4821f272e25947684ccf84f6330404941438a7a050a27fc4d10a7a13fa660c57102f532c60f18b16974b1bfc1c08ad09277020c2388d0484f71b0c6e981e30c361b0c49d843327962e9413d493b8c5231f42a085d106464b84096859b127532be342869b173509ee36488490fd61bdc13d4c9581ee2d3c7bc4b9b8d221a2c5cd4c3f987e340469f83fb16cd050e2688ab725f2067c20d8142990338f40aa41498d3605242e64bbf977e173263ec541033d271e4b489c6889b0edc2264c6f81ea432c9b44c6b9f562272631c40b0041314e381804b0872026a138c27101a931461c28486989b0b5c1814c498012374a0f1c1e30e2f3ed46e441e38126078c388427b8d8624b437f8dbb17963f545f441e38b6216bc1c287170bde03f45e081e304f514ce29980a88acb15ac2b24c4185d64882607c1c302592e4e2af862083c7078c4f180bb044d2e0e5c1847117252d3e07b91731f151d6e3ad8c0f0eb62d3a5e0c0fd021600d23abcad7151e1d5a5dec40f087241ca5ddcbc9181611c45f942a5809e0a925d7c08308e222525c3c6b1042e180c9888770969f0bb453844a9899a2f6217bc62d016e0bdc16e84a912ed2d063fc92d08d6708a438293b88d5f1acc5a086af169d1ace35886b319012e0621c890e96eb1c046564b11a3c6310a172c2e51621239e6318c6f0872307a466c8e711992dc63e3852294571bdc37f8a2a96bb1b0c37b86ff1b7e36ac2388bca961f133c587427b8f6209ea58dc02d08564a4a588cd91203e1592587c13b0aad2c3651c8dba96172dd461f4aad95ae1eec547c0c104ea28da544c3c1078a2c6a542cb8114b529de37286e709fa1a541a14a5b87460f7c51bc3a303564c024f3c6f90e022ee23e7c7cf078e0f145ae47cf961a0f0459147038f9e1c0c1e38b1116c125960e4813091ef301437d8cb891671bdc45940d581aa0aca473c8e711ee31aa492cb7f13a124863808bfe90d321a447dcd4307820f1458748f7881e104c62948e78822104c62248d9914a097c48048d38e021bec62048b98df22cc2308c6d50c2118ee31c863a82fb05f4292480b8a7228e41fc8a888c9319249a247dda5661f74918447d88fa07fc34993ae80ff01fc785470f80ae202a142d28f050a43543874441a49e4594918928921ba1104842408181023c2c2299019000222e40af90929173429422990a6846700c4215414389f61b942e8407f828608cc03f4873989231842bf8c4c8bb32a3c55645d78bae17642ed92688baf47b42eb91f6909b21349258f7d047246c2426d1e511ce467a423d2352466114c7d144a989520ada405d0d308551f7630e92bc8fa323ec11c920308a6482a38ec4a308490a461488fb6837b03340de47159fca3e8430e8fec8e1f0a149954709a55e4a8c30e92288dfb1be463045518aa2496a353c7b90fd118562078f128c1749a48fb85db24ed15467dc845324c5144e209904b12fd0afe20782be889b1b5422644d989a6296c1fd8568836f36240db89e68127024c64a4493832a4e1a1f4c07900ea02c405d8303056d024e04983e8857301e403a82b88127024c6e443058a7a13444694093897e1bfc04985410926136418286a70c361b0c37b8dbb1b7e2f2c2668ca11772))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c90485e70a32088c110901f178211146784105819e00ec003836f020a16b40888528820b00ec00383110d3e033c867836f0bce1464415822110fa2f041d68932819f00ec00381bb0b7500ee003836f019e064c01d81b115ca0d9c36b93a52336215c0824367819e1af401d85ad000e0c4434f81931f6a2b9402b81fb0b020dbc6c281cd095a293c1b3918b126500ee0fb8007215a00ea0c9c36f019e1af43668dd2819f001c3af836f000e033c0d88487096e34242a9819301f6101c270c6f70dfe112c27044079a12265c0f6c6f70dfe07b20c9c00706de033c0c984b70aa6121c20381b1089634242428dba880f033c00384870b920dbc0d88193080e12dc2a9833b0d3e184407981bf081636ec27480208aa7101c0878006890f101c1b78007019e12dc24386e7143e042c8e244e9a69239b42af8efc80432edc5ec8bc914222f9c5388bbb004112de00380cf080e03f41cc440786de04bc067800706220dbc1a081fb04060cfc0d8918b032614ac20384bf1a12112c25b80fb07061bdc0f6c1ed180d13865ed8c0717d2284c5dc8adf177a2f2a25bc6e7028636ec6178ce90ffe3474966934908164c2c61881bf09d239b477e8dab1b7e24ec3f74485a69212dc2428c42896f22cc242c9ed1cda3bf447b84390106103c8394419983e020451044078326374a0d8c3b303fe121a0c9d0ad000d00ee01d89d0819f07dc6aa892480770e0c49c40079aaa001c0fb8c490701001e0d88407000e07dc6aa83810c620dbc01d85410b5a16cc31185ca807715042d686bd0d362e744b5882303f204bc0c98b7113b6033c80f803a836307dc6aa8381080e16b424280070c621a6c33d84e11f6a2b9462381f9040212fc0a184b72616109c14487d919d23f546fd87e9186223f498e90b70361101e00381f71aaa0e04318836f080e150463e8cc10831101e6aa85ef090a18242708d55090a19ec20382890bde10e425f82bf096d13866aa85530df2311a203c1f71aaa0e040038631080e278461b43818702138233dd0ff220d188e191812e8513433466441b183620a222f7c6c715f630122a9cba50aa50e8e70e87130745156e27d841b13e90f767ca83dc880f18c410084230ba50f7631885b103f21742165c69112d2250208fc11f07b9083e35f8a4e800f2c5c00341b1870606c20f6c6ff125a083c5f4843920f5050e2b885470e0e250420d84fa800f001c2f78d55189100867ea840f18d5001e2f7836f1aaa0084003854103da3032010c5ef0d360dbc00386bf0a82050c5cd82cb0c521062003cd55220e156c203836f000e374c24284bf096e188c664840f1faa3eac01046238a8e04c20e4d4290b25001e2f78d55220e311c2ad840706de06cc6e984bf096e020c0038cc909961bec0b540078392070c2cd85a1097e1904314869b0cf64ba41dc831909be25342fb800706c517de44187bb253117be0fb8d5509c105ae5db8a71008228445e4840f02d5157e1f6816a8abb15c405245558dfa3172270caf706fa2ff2242cd4d15b60df45db438187060e0456544218442157a0a1c1430a7a07b220cc9fb090a04ba203cb73149109ee2698d3f1552106c4de827a87fb26bc4cb85ca8787106421089bc84ef18fc65441f784ee07dc6aa8e3e84ef15542db855d0aaa35540fb836f09c20f0c13b83b3105603cc07e810b021e121c01981eb0fbe06fc16584bf1b7636ac5418e6c878713842aa83111aaa07dc2db836f07fa0f0c43e8f228787374c2db81eb0ebe1ba41d6833b207e12fc68490d7106a16dc46693491b7627b477e8dab1cda253c041881b20ae1fc41e18fd511650ff66aa855503ee0dbc2db84e106221a7c243874b19c2287c2f786dd01fa3b2c0db80350fbe0ff42038f230c46374c25f88cd0bee47048d28bbb0df60f0a2fbc1f12691138627081eb0aaa35540fb86a1021e17da350c55506de13846aa81f703d62c6c34392990bef1a846dd44e19aaa15540fb85b706de121c1d9836b09c208c410f8a1689c321dc32e84e086d70dac2fb4a179eee089c16a84e08bef1d6c17e86550bed24ce1118f628bef0bd4928457f918e0df449845559aaa366c6aa8c47176a15546aa8c4703ee0b2c5c48cc9038a35541b788b303e6144c7128541026115566aa8c47176a35540fb8c470df622cc0f98b931aaa07dc62386fb03e622cc2fb82cb0c5a15542db869d0ae2151c5d08b6d097e12dc50b8b0b0822389486885c50afe04ec26789328bef355462385f7176b184c45945f7859607dc6aa8b7303e617dc2aa4b939b7601042098ee70b8917de6aa8c47116612fc2fb84b6970f10948e34b7386fa29c2521c1f303e2290a5b7cc510d7242bc58dc31116de162214fc29f1abe25fa588ca6b08722992550c81520cd2a0e8628a788f8f14b481e46a191ee27b43e386a111652916265852d148927b65508be68f8f310c6448cb90d43180428944b18e922d1c258457b8b26423406142cb9aaa374a104cb11197107de1658019005607dc2db82090d461d7c6288a1f11ae1b9c3748b1a859716dc1658b170abb179c28c82e10b76157470442cb8d861b1416545038d423a4a165c0fb0d86140c58b875f11ae07ac37b86ff1b762f2c5f4841520960b2a281c1f70b6e151c2b8857b143e043c86b85028af707dc2db836f0af6081c46b41f79c5e07da2b3c4bf1b91) (q (ReplayFast.packedGroup 6 0x14dc89d809301ce1eec6168156810f17040228785209210c401c91f121ee143404381050b3645b406f82c72275037e0d189f2810f17040228785209200e48f8804f23d6113c2868a930f921c9c5678f84809f013c2b580df23da021c96f91ee81bf013c2b984f907f24ab2043cf85008a17040278473209200e48f8825d0a1216548f9404f807247c4022804f23da4f5c824808710fa47ba043c04f23da00e48f88f8508ae3e141fd8495008a4f5c824804f23da2b3c392878b010e139495640ab9296045a043c03923e24dfc87b404f809e00e40228b471c42127c2798087097e4eb446a4087809e011424f84f325c22d1c35d80550b8238a442d84c71cde231c0cd404f808a013c9eb9048809f0fe487b80e72276066406f803923e222cc08d92fd0e4a3e144218ace807301147138e29009e021c01c91eb00aa13dc1fc849f10aa4ab407485730c5e12c497c85ad15b100e60728f85010e412401c80c70b4216742cb916d23e6065c07c91ef096a0fd42458139227602ac0de816d11b21f520b6c0e723de01147138e2908ee11e42a681570f7606ac8f483e523ba2bfc5188e99073e1d52055c0c7015504e60af847a81f3013c2a0874881cb09f42e080451f0a021c8248039009e389c71485a10b3a165c8b691f30796065c32282731742057c009913b0e924bdc073840302a1021e2e080451f0a389c71480970f0a18cc043919904e60aa412291dc810f170402287850ae6025c7138e290c8d013e8f68f850b2e47cc2a0850f21ed011602791eb008a41240bc916d02e644ec0c8815b1f0a033405581b8809f0114824817922da05cc89d819102fe01340ad85c1094e03e47c291ed1c4e38a406681b90ed21daca07804f23324e7c122845723ba47c41558272809f215c2538e271c5204e414d804f23ba47540828320808b039489d8175038a45b47c2804523d601547138e29010e47c427b8273094a10942e48230810f01dc063815b0b82021c07c91ed08ae2b3c390872527ee1dac0dc8a95032a47cc8f489b712aa47544c491dc81f32d1c710885b0012131a043c039018e389c7148489094a021c973872f23e61dac54a40e5838a45b47c28039018e01148f5815b13e61da43b3940f279e4fdc56780870912039442191f081cb13dc2cb92ad23e60fe487b91ed01ca03e2022c045018e3e12022c04523e243dc0ad8f850b4245b441e80ab91b21da2022d0f70156141428691ed008a056c0b680870e5e1dac41e81c522d905b62458882815701140ad816d0f8a1cbc055808723da12242458deb23dd05b60ad92fd0ed627dc41e913b02da45b2055c3f3089e01147138ab3087e10ec99891f30baa02ac25d91ef0b3647dc8b6883d0c8a1da43b3827d279e4fdc57f89f7010e477489d84890502072c8ea48fd97c2180c5ef48d9a81e52a48fa48d5860247d2287d1f50a1e1164351449f918e015442a83f9084e0e6424f48c7801e47d2459c50525ed220e3a491ee84bb115c12e487d9f0a43dc42fc4570a1a097612e8ace85bf0b7c8ea484388c247d22e0cf8501ba28b48ee416382c6170241acd6d1ad61baa39fc73f0ee11446296851090571a2c31885cb094e125408ec11d015d208e318869b012a0714131868b13b2172a3ffc6d718ea4d0a23ec4cd01ea3d2a0ffc1ff238a11f402a90e68fbf3b5437547a98d621aa45ac4729817a27b21c9c313072503de07b884c817b02f446a447b87ea122c23d8729010d0f3603883cc8ea72644a1b88c68e6f28f43d48b0689af135c52881f31491135e5288a9c88eb00c4019814707050dfe36b837f09ae007c018803308ce27243a9873708a219821bfc6d707b6012c23a4375800e0dd41bf93ee86eb001c5908375176d1f66469877b0df22ee23cbc5ad0d6a3a8c42f82e325ee2f5a3c3c2170e270dc44ef82eb277d1bf630282ed042e4efc4ef46dd878e2662363c6b501c51a8e3518c24827f4d3409f83ad15091a8e37d8baa8d4326b4626462396ae1c0459a45ef976e30a46218adb14322dec09d94728bcf2bc457e85bb887212e22d9c20103f200d22c0c007154915fe34286930f2e438a2afc23f04aa3e1a2a9cfb123d2090492b4551a30e3d7c120916e8a530ee443f83aa8a3318a425b44e99f8a4a24129923a897312e42748fdd04763e2a274c253108512e69238fa90482478225bcc8f090112b67ec84ad04a609048ef44ad9f4a08ec7c34499996a2b2c0f78a68892f1a3c36e8342868b0e2c1a24327864e366a243d2f905090d9e37d8b32855f08c41518236809f013c3c3808f055e4b9a181cb852399060e24b849881ef060c07b8303045e2d3c2868f2a86073de42868f2881ef03dc1228239257d0b06060830283070d9c28690ef03063cba05ec2c101790c0e05a8302849b09348de923d048a3f22126c4871f4a09348d441f783ee337c5f24487848e094c7ba443d85b6296c1708772880f0bf406e83ca8727296c16b87728467006c1194383951e054c56b4367969e46b20fbc2f3151906ee34f8a06836325642a841a78186069c21e419392f646d2088d38f072504168f684b923e5001e082800719fa07dc6aa87b102221dbc71780cfa35601e449889cd1202229406783c11881044648f8383133d04160038d550075033e46c89b480771a8c2bf400786de001c188803b0d7e033c082868d0dae) (ReplayFast.packedGroup 6 0x28a2024c31119a100ee2c980130fbe261c4bb40118b420042013c0fb03d900462cd80490c5212fc2cf84b70116030c00880cf027a002434d83bb004e034c02481eb031a0ecc739803b03861bfc15687531201070e4718871123650dc457418d9c5e052600788a5111626d44ad8a4d1321033e31484bf096e030c0088027098a19ac1518468818718a434d92e9050609fc8c0866a8023033c00880070386071431484bf0dd2022c28c84c50092009c34d8149036a08041518e7313c20a6433582a7031a078c00780c3116e069415741e3872249bc5c18b9e831b496400380fb072249bc939927522a206342a788f3028506d60e580ec8293009c0088148819f070c0e280110c5212fc374808b004e033c3358291054603b40a4c33b025d03b66198528819f0044333862902c608da008c027066a18a425f86e9011607140e1801100262c3c9b192f3127a072c8bb846a8117253414d40118292048c0e18027066a1ba406984c500921a6c04585ad15ca2a0402b8b4703ae2a9c2f882050cce194c45b8e730022003c22080cf01da260437b898481db11bc88c84570a164aaa067c6a3121a1c8c05e408b8292009c19a80490c52022c70882a311260e32045c629089605240138335009219ac32e82e3019e024c04540cf8246071419a836f01a607ac1b680ed10fe0c6406741498246070c0e28027066a0dbc37480d3097e146402481eb0c521a1c34486850ac612bc2e581e32616015c5a3866b02a6109c4ea83ab005a0ee42bd88b70d820694067c25506a6226c25c80cf1eaa058415686f7144d033e25c889b06a63d5421c81610501012601386290d36075406785cb097e16842cd859f096e2d1c3a886d30d960e2c34386b91386158c0f1866b036a1e945b38049029239cc155809b0e0616ec02542ab817a13a412786a282931a240a441e38d120a4415194290e6205265aa81c508d60ee2067c6850b421b2a013c629004e152c68c40278292001c013836f0e960f640f1862905060ecc06785cd0d2616bc2d88bc1068105262cf85a10c52009c0b581c31f6a12fc728806302921dbc1d9820d12ea0a0c4e7872a80c74be497080628293009c0f1859b02920aac1c2852107b21ca2155c02703c6033c4c981490c52082409e8ab50cd5082692a925308ae3ec20a4c02703c63ed4314859f02d6011c1c2814919c105ae36b81a080c710142e840278c5212fc72881c5029a167c2cd85a1038606cc34d8027026a08244a68063054e158c37d8e73099205ac5ec429b896e23e2031cb071826318451e8c430e6e31e43ae80f5081e1e643f6896d00c6001c5ac42098c52071401381c3097e17dc0a9801b2389009e25f814d1f6a0714013808b8412366a013c59f0b3612fc013808b0ac9082647b859b0b4212fc0e285cf0536326c6098cbf18c228f423885ab05561ea45ac847d18f224f410442ab9d5a08262258c8904124a8494f850b22290a6ea20859b11ee16842d586430df62fcc5dd829b0c3e3ab44148b33127a12a4819429b98162fcc5f38add17910a0e34d86290c2212fc2cf87de850331ec47b42759442289450e8179057d095649685ee849f093c23084572501094619c8322849f11547e442499dfa366c2778dba8007495c8a89183244a48e400190688487491c90782391fb908fe34d832a843f137c53d41cb83b2066a0dec0c7007106e624c86fb03530e5454f81ef15f1069610f8c2e83470dbc366858083431a7c8ab419b84ea3d04481419981060a3c0b487610f1906460838e15076a07142ba8b190569032e003836716b1032606480cb22fd061637d8b0483074f0411b417f8b5a172c5a3897c82f3289421c8a18819f1ec40674149977e0cdc0a4416d81f205b47c78255243505b611f823d1fd1046e5ac8377182504161d681a9072503e61b78105154a03e4a18878105aa0074015803319ca0ecc43b40f9820a046c07c82511fd103e616d836f154a03e43b9923b0273024c023411b849e0954927410586de04e408d824f049204148d841398da21d9208dc36f1f5a090c7be81058da21c1207cc3d926b21d2a074c953106625f402b89d681cf11c495140e583e2291a06fc0c711ed025e1c688f7008e025a063d35f0c15025e90a925680bb02dc16c895e807300e402e916c810f0e8473a4039836600e4095405d8b4200e4097404f894615c421240458a9a4b7a01cd0f7008a00e4018808723da4bdc7108a568073013c8f5803900ba47c2022c04f23d600e48f8804500bb11747c2404581ce01142cd91f2808b017489d803923e2142c1f3874f25fa1ed4392853509ca3e1402285c11c522b3c824809701be1e1202ec05d007247c407291f30a160684073804508da013c01c81a51a7e3e141c7854d010e47b42e08e271c52004415e80e9022e0eb40c29049159e031c38f8df723de10040c1848081d30af40268053209246640368acf018e1c7c85e9419097a0a0c16f91f681cf00e409840e58072166c0984087810e43da06fc7fb0619021e01c91f1009e47ac227850d0d4600e404385c1008a037c82480970c6610c47138e290a42004c97340df807247c402791eb089e10c402290f70a1a1a8c290858d0b22166c3dd916d01be44ea043d0f7010e47bc25985c1008a1e14824804f23d6122c01c91f1089e143454982c90f8a153497e878b13ee))) (q (ReplayFast.packedGroup 6 0xf64023855107da154a03fc0370a8200ec2a586c0807718a403f85cb097e00dc2a38097084e00b49858f950b9a027404f803b26f206ea01dc0370a8218a403f85cb0b9a027404f93b1150212fc2a38097084e0fe468e8ce90a9600ec00480c30cc21ce41f0880f0e66186c2ed8c9081871a6c34b83590719027e04e836f0c5201fc2e584bf006e151c04b8427005a4c2c7ca840b1a3a1734674854b0a561a6c0578697037600241838248813b18a403f85cb097e00dc2a38097084e34742e6854b00221a6c04e81ff0012027c08e88310255027625f930b00220024040c51b025501fe01b8547097e18a434585b100fe4714040857517320b441024081806e1a2c03f809d002204ac2a384bf0c52471434d808101730cd413940818b5a16c43148c2f006e1a2c04e8011010204ac34d86930a960e341b681ab26fa0e6c139409d806e049c34584bf0d361a4c2a3807f089216b42a089af0812169404e8b9b0125027601b812701e6151c25f8629238a07ac2a0854b0a5623dc0df809d064a02e40618c6718e63114473828908e24982061c32509d61fbc3f487f30fa63d1c3cf832d000e28541bc861516a502e61ba884f183d027601b8547097e152c47b8629238a150406180370a8e15042a584bf0c521a6c2ce86eb067651c45798ae115d22bbc238840f08724a32040c0370a8e12fc314807f238a07ac345869b0d2611242d68541135e10242d885af0b4a33a42a5852b0022027401a80f1012623dc35780b901863b840408419146a28a450e817908e2103c94640c3983e2b6c0ff809f090902e605c8c1f185228645db847d166d02e67708081083228744f78a25081e0c243e3409d8b5a26bc2048693001e02e40498491000e10cc42493370186027426140c38b5a0e14657409d8126001c0078079064a02741e7832d075222ac43640b980ea2514040888a813b01d40c6407f802200dc2a586930b62006c03f86290ba6080c10080530b5a30bc3458019001202740cd869b01720ee413940b98022131410f8f26813b055c0958383073613c203fc0370a96002401b84bf0b5e151c956801100fe04aa045ca351452287450c81790c12039a03fc0370a9616b425f8057029a23dc02885af0a8e4ab400d80190a8216c4349868b00760044314869b098a1674375808b070a30bc1b684df02ae0ee403f82ac811705342d689af081216c4345862919d21a6c04e815102a6068473980c10cba08b46cd91930f6e022c9e98000813b05342d685b10c5230bc03f8a190c1209d2047cdab1cda11c46df40378c5200dc04b86850d9600dc01d801f0022168c2b884bf011e3ecc04cd2ad0259023e3148037012e00ec00f85ad25f21a4c00885a30dd2023c00d801d0aea07ac100805300ae0e0c099828506de095204bd1a70b99023e00f8019003a080c5e08e550b9900de25f8629007600442d185710aea00dc2e58099012e023c04e8092813318a401b85cb097e00ec00885a30ae247142ba86d304a204b2047c9930c5212fc01d80110b4615c434d84c50aea471401b85cb012e07fc21383f926163e5404c86e9096e02e40618251065e11d41ec804702ae023a061c13306662ab41ec80470412093c0b640b98c5200ec00885a30ae212fc01b85cb0aea025c04ec3850261025e191812c811f388c1278a35145228742389282806f004401d85a30ae212fc31491c50d0a16bc2d886cb0b5a4be42e3828518361a8c2d284b7185e24b447b8c291876305c238902b0c6e237c01b91710a1212e2045c7b70bb2020c439406386320db201dc03b0b26018c25f8483035e02bc04580b90186025a031c69b00c612fc24181af015e023400889e1011602e4314866b16ce165c0b293b7040204c41c68c0f028603ac28d408b80c600ec25f84830c52164c0d780af01162d9c067866a811712fc314869b1f6a2b943a886b51d0a05fc1008a810a8a0d6c224406380c64ff4314803b0392164c5b3866a80c700ec68f84bf0392002404e808f00c602e42be80110c521a6c335859312ae06b45b385951f6a2b943ef81cb081614a4045833506760462047c01106de3aea031c5950126001c31484bf029a072c30d86c3007602e4008869b1a3e072433580090b26023c4ab81ad0fbe000c19a85288077165c0cf84c5097e02e401d81d5001202742c885970906034c00886290d3617340e5811d25ce037c33580c308d237cc03183350369037e31485cd0f4a06d419a833b0265034e2c886290b5a1aec4b1865300ba19aa01dc4c503aa16444ba8009097e18a434d8595007502e625f84830c521a6c03a80b901a6004c08e92e681a712fc24180b903aa002431491ab01a6193433540d380ea00b400c802b1f6a2b9408e8149040a109c04983110e5902e605c859280c712fc00485950b2e120c314869b00c605ac13280d3059a14740cf85cd06621a5a069c5f511ee40ac5dd80d306ee032a069c5d703c5018e314858101da00e47da806301bd025e2ca869b0eaa18a4a1482a3041a0ebc15493af13c23ed403185810d2215fc11a8096819f18a434d81d50b2a165c3aa85931a320a8ca1440c3897e120c0a680c3054a0472061c4bf029a18a434d80c305464b9a061c093018650a425f814d0d8618a434d85950b2e1d544aa8593001227ec5f781b4818716b461388768117287451a8a2506ca) (q (ReplayFast.packedGroup 6 0x4e642538a96801b2adc22286bf09a21a740ee8443001a073427f401b956e1a740bd92f90db642c200bc017003614f499780b30d7e004c268869d19da13ec08686e50db60ae406a80c903ca27d200bc01b156e14f405780b3002613444e9834d002e0fe405289f5006a4be437286a500a2028c15d80d90259006e29e84d10c660c144f5841f00260ae405780b30d7e134427b85251e360fe497c84290036219458e82b305ba06bc4e0401b89a21a7400d81b6815f02cc05788610a7a067a057c53d0db61a2c41586d50dae18c405980070026134459d84fb0eb202bc39a93a706ba3c6c43281af056e4e643d388a3138e09b40fc8f5881670c6c188868f0026157405880bb024202cc494402989ba0c74003820f0e6a01a200dc031005200bc07e89f502f24c2c119801b02fe137418e802f000e38140be401b803600a4017817510562d520bcc02f005200c44fa81eb02f205fe0938031003621444fd417983d605e20bec23f0e7905e618e8031003600bc01489f510a21cf20bac69b0786171c3864165908a26ec64441639fa6481411c924282af0b6c3b282b282ab1d140f089a90efd052637c81a881cb05240728aec829307cc0a4414f842e04f61b9813c829b1bec5f0414983de2a2a09fc217023904f61848ef28267169c4fe81f30c06399208ec60305d607c439f40398d6600e208cc575173102ae0558ce482030dcc37e40f18daa1ffa076c669080d03ae00385e481d3001c9ae40e7800e328206fc02b062d034e0038f6e809b013437840cf8d2a1d5a064c4db02f9031e2a5813081870f6404bc6d506fe3c7203fc629012e2b9403f841b01d102e62a9855f1f9208f48ff409f8df62c8204eca231869026637c877a812f3ed45c587968117180c3b88d670c1d02061c586ce80ff1e5c419406383e62a82023c4210cad00ee00484c6804f3b142298eb6804325fc6af82b0802315cc4a34009801218a425f802700c615ac01d869b0c220044018801f240e2d248e283ad1ce64d32008c0090ad618a425f802700c6158c01d80110d36165c0108e7301150086008800900c617ac2b58629097e009c2b180470b2e4a442c7809725ee055409a803b00421904040807f01320a1203fd33b0c5201fc20585d30b9607ac34286cb182e286453e808303320b9c44d40978c52058c6f9866a81172d8c0964081897e00ec32080090ad618a4013929100c6158c2c78963057a165c2f592f7008e055409a869b0c22004461f84fd1ab22aa41d6839f0736053c079840b0e8e278c01a81311e6e17340eb836f071a07ac3a880970cd618dc03f809d0172022c37d80810b56030c5b4809e81872c4425c408b8df6022a05cc0b90df6282a05cc4b9113622242568609086e0324249409d8bce027405c832d16d21e6c51989f1144e1f6c4b740978cce01fc04b809d01722da451989f11702289a05ccb3d18ae2e04625409d94a62a8c5c08a90812f1bec040808b0b56190c04b809f16d2277404e89e8813f2b0c591809d8c123b9204bcb110c121c22045ca6b17862da45054081941a29b45b48bc480ff22f403f86fb14362da460c407f974e2da44ff40638c52323c4f24047801215ac31484bf004e00ec34d8011008e39cc25b856316c64d3a023c629097e0024013869b0c221b540238fb51b0a0cc443f40478c5212fc0048027007600842b586d5096e158c0aa8597026a011c34286b90b9a025c2e5840b00c603cc680842726164d340d08b4880c74d247368b691df9011e31480090ad612fc0139291096e158c2cb86d504f612fc314803b001215ac01392910d36184436a84c5096e0a6c0aa858f12c6069402381a1108230c40c7801b066a4712023c3b909be018a01dc69b0c52002430886d505a212fc226801110ea009c5e781550b2e05d40964037a50a44447e490712502217c944402789a633a2010c187097e0534004856b0d3618a430880270b9600dc68485af15ca008424085eb09c100de31485cb0b621a14349869115ca1a6c73982a3185e024c33582e506d9009e01384bf029a171c02b80210d3618a4004856b26163e546748d1d190205447398204804f12fc0a685c7004218a4004856b0daa06849858ce91a3a30c2010c00909a607a40048c8d097e053454d84d31c86186c34d86290c2215ac36a84d90836008497b8e73073a053c0498907036e07b2010c009004212fc2cb8c3e8043071c004c6290d3600dc01d86830d0a173400480b9006e00ec3418547097e18a434285cb00120dbc205868919d215042a5838d1b0a00846df852b0c3610cc42487eb225d008634d803b0d0618a434285cd006e151c25f85cb1f2a025c102808d0012152c1c6868919d236141b7842707f2102c0f58d1d0a8214ac47b8d9b0116200c6dd4009806e152c01d8009097e18a42a386850b9a172c9858011004204040404021806e00ec0108547097e18a434285cb0d061a246748d851f2a30bc0138db507c608da013c021000e00e401b854b007600243418689097e18a42a38ce91b0a150434285cd0b96025c21383f90d3619ac2ce80c7054a1bac47b82a3004d0086314803b0d0a172c25f80370a8e025c21383f91f2a15042a580210cd61e042fa86c0804300dc2a384bf0a961504314803b0d0a17342e5930b012e109c04983f90022058c03f8653001202040ff813f0042) (ReplayFast.packedGroup 6 0x1bec5ab40bf817e001c04fc09f167103263a582910ee502fe05f87d70dee032a05fc00706de02fc073811b1c42152c0408b43167e14b40b640bf800e028455c40818a92020408786870d1213f43748d7081431f5c0694071800e01c4043cb29010b1bec010407186ee00845f88377175a02141b98ac906f62fcc1b78e85010e01c434486850d6e0cf445f8bdd07662fac21c8a0114cd02161bd837717e60dbc04286cc810f0dec1bb8bf306e6038c564408586ee0dec5f980070d6e1ad45ee870500e22eb421c844b121d01c60038bed06ee2d1201cc115128100866158dbd0a961d440108d55169500860388c8b192600e457a80631042008201ccc93042e01c4645803917ea2a641bb811c8073324c10b834707160ecc5fa8377007101fe10b860900c607cc12c40219346008463f4071992601c464c86291aaa07549e08b4b18fe0ff45c040718e022fd2010cbf50042269463440219b7e01fc0f5911303e201c454c83b3116a30ac20984e50b6e0214627808718fe1b1c0108c92810f0e2c7104085913e1fec1ec868f131a0dfc0fe842b1d2901fe6df8c2b00e2104c309807f209625fc2a18c7e80ff1d446bc8c931696085c1bb811d153201ce1d9838b007101c657a8dbf1856104c0388b4b215e218c649829f18fd01c630981f3211e325a037cde5090101b614e821c8037180c706400b8d061a2c3308a5d0c3617cc17a81368003000437f80010dee24d2000c0bf000222b404388cf00362244036807113be07bc31e4001803605d4036807105d60004067828a8003002c00081ef036607c4050812111750006175808700e60004037806d00e20a1c3c4878d0f321d8406781b301922e441be807f065a23440798e9f0109033e039878d0ec201bc0368166819302fc37d88c8817f002c04ac38b1add021e6aa800a80ff0dc4184806d00e20bac0f782f880e7000443786fb1119006e03f800b000201bc039806d010e2654446801b12e62dac4038763172205a446480f307660e2c8078d708037002c0438001111a01fc4ca80d500de01cc03685710036260c26785570ffa201c0d9876302d203cc042408780de01cc043882d0ff202fc5b585590df6002c00080d51226025448b40bf80fe1bec48c4087801601cc03880870c4e254449140958ae2006a03fc07f012a232465d87b31389025604a807f120a0ebc192800b000203542478b8e812b01fc000888d00fe24d41c7800b0002035404a85451a7603cc05f88c90ff630fa05fc06f0192086c00388dc812b01fc005806f00da25cc04a87af0ec22e440b388c9036602861c580c6812b002c03f893500de30546aa88dc80ff01fc043c6fb124d01fe04387b300fe0254050806f00e223fc1cb892a814301bc03880a1072e32ec45640a1997622a204ac07f010e217437d88e080ff021c3d98095001601bc039806d00e21eb43d787e30ec22ddc3138923019e02fc5c880a111d623fc47a90531aaa01fa067d3b71976267205fc8c5001222ea050c00b0d6a01bc0368b91014240bc4b340a1801601bc0388631106607ac4d9836f1d090256005800100de01cc038886b1102221c04a862d0f5a1f8c5bb862710f6248c41986b5276e068c0f589b310cd0256000806f00e221ac1cb886e810f1bec1d7800b000203543d9892b0ad626aa042c5710a8e295494c93d725be168c331880880030004005c92f0df6272a000c69900de01cc038857500020edc0058c5b010a191c1508087228e05cc00583b7068a033a043c00b0aea25c49f040858d32002c1318085150e1d1c04384830e8d02160368073010a0edc0058c5b053a410414b905f00da01cc1228f00810b0edc0058c5b053a0a5c037806d010a405c808809511de08bc8094095876e002c62d829d02ba033a042c00b0d32098c042814b0905021604280878ac2212a042cc751b2e4d02005c07300da01c436a85fb0016348c06c8d34801717ec5bc86d5012a529c0438ed4800301cc0368071000217eca2593cc80031a6405f8827076a041c042912b0c5603c4250854b014212ac1da815b00da002c00040a1a07e09e418a834280171d1c24e800a810b152c05f8827059e05dc050817927b61d4414280850ed905e605f8107076a263a050c1790849002e050800b00da01c477b905b0e82415a0bcc5c907163452083c107017d05de48586fb129102fe2a580bf115a22c4447806d024222ec3a889230b4e1804161412180121c0446240bf8a9602fc06740f180e601b40388899123a26744d0899b172a337466640bf876202fc078817702f223ac47288f10a5a1d440904179909615f442e87ab0fee05e448b890b122614443a8892282f30df442e87ab0f324222078ce2106de03c40bbc89102eb1bec45340f180de01c489180f111c104861d888e511e201bc0368923089610e483c817722b503c637d890481b3365c07840d587c217ea067c48f18b5032666a885c81770eb405d88f7070e2dba05dc6ff16fa355447b40b3862610f2057c0fb000e1b24337866d1cc9029631880ce80a315c40288013001a14e41af8a39191a1d6410883f680a300d451c8495001a00d40098211077d00d672f8a3909f22b9c6e9800d00261a742988c648037004c1df83f70a75005ea4a82ba801b005c05780b30026134455b853d198a185c00d8445001a1b6c4328b1d09f6)))) (q (q (ReplayFast.packedGroup 6 0x1bec5d38b21042e02646b48813103a1e843dc87790dba24fc12b8b5b00d21bb417383ad00da15c4212858b0b2a058a04cc0710006295c0f8807314bd01fe04e8a57107601fc37d8133122901fe41d809d14ae04cc6aa8b3880d3019c0b58b5a80cf279c3bd862d00d2019c03f88bc80cf019c001809e80d301a461c80898df62ec203fc07113ce1dec004809d027e2ecc03389e70ef6000c0348009013a2ee4590808b176101b600180b280d3295c3638067907601a45dc86e50dce295c36c8067013a3c3404c40698dca1b9c52b86d900ce027478688d280cf01a45dc8067000e0dc459c406780d22ee446980670b6e01a453f806d167241743cd87c306120c942978bb90dce1b9436c8a572122306461e84f50b52430c610840b0a761a8c4bc84c91b8901b66aa8a5680d301a437d8ba70c560262034c32500ce295c52180710df62ecc03490c306122452034cbb30b5212242db86e514ae102c2c5853b0a8a1a8c3a88d3f233a2b745d640678dce295c36c86e51356019c4698bb880cf1b9c52b86d90dca26ac04c40638e0200b2029c14d190500b64d8800917a200b45ec805303e6017c5624053805a2f640318b25001a212440a800917a2014c9898bd280c700b45ec8347012500b65d4800917a2014c03480711aaa2f4c592821700e62b140f986b10c0609f42d3865f122201fc0318bdb00ce1dd43d1882104ae013c83b82c50792192c016406980122f445318069158a1ef45ec805317a61dc440e879f13be3554592406980121ef45ec8a6317a2014c5e98bdb00e2180c0f88771102620743d087b90ef22ea40018b25042e1b744d18a010e86095c5af8bcd0862115c17383ad0626227c21e853f084a1f4202fc0030125014e4a88942809f01c4993400d81f6001c00686ff0a0628ac364400d9b921bfc37b804f1afe00245ff80fb000e00342b88e5f147229cc079840b1f76160c56a404f8dfe1bdc6e4800917fe1b0c0018d9b03e602ba000c001049501260008e00808f000402f403b80021c2a016c0010f2500a63c882ed05e629ca001d0ad0006264c4968003870a000c0038029036216840958003000e00a40d88d550e6a012434f833b00a609cc01d80090c5a199401684170bea084a01dc75f1aaa012419d805301fa000c0038029008e013c2cc87b100760c0401640478d3e001c39a8003005206c41398049062202c405a804f0c423c8c023811f03ae054c98080a500d9013e0018029000e01a4016404980060c4419e86e71aaa174c0018029000e0c4419e83b303261d2c01682130b324d542348247108d00b692f87bf24cd000e188869f070a0124341802d00061ec49aa8089067e185c07e803b084a013c25286ea80770e6401d4089805a000c1c280490d7a1ae434283b32336022419d812b0b4204ba044c385000e1c441098fbd2372091491c400381121ba402486bd070a0d8c70e802d0d721afc34286870ebe001c9eb80ab0b4204ac087805501fa0cec40f87111392089c109815105aa000a055c3b30dce38741c28007025e043c19d881f0e22089c617821305aa0dac3e68e8d140502261c28363005a012435e86b90d061d7c188869f067a0cfc30b8e091c2202dc0608d4b27ae022497483cb0b921c3a044c38506c63874003800300d303ec30488f6805b012435e838506220eb4016806907460d8a034c0490d7a0e1405d8029000e0d840de83d507a60eb4188851f0cb500b6019802c80930e14188869f0b120da43d880490dae0eb43a583ff03ae236a024c589070a0c441b482e10f621a7c003938902561cd40878055102203f41ff8399084d00b6017801d19fa0eb41c2875f0efa462c055842a805300a42028403003e00c4016803306221a7c00383850e6a1c340db844a80530e1420683110d3e001c97b92f90e6a00a402487b100d24d5424d918b13f2014c34889db03ae0da2034c0b925f24bdc003873500921ec434f83110bd2088c0348089034e04c205cd2f70622391a050c70502ad026e165855b09f901c63eb8dd3014201c4087836f05f501c605f837b06ee026c5db8bd900e2026c0758009017e0dec1bb8bfd0c26291460540718142026c00480bf06f60ddc5fe8bb717b2104c309836f017232ec03884cd0192462c079906d181503265ec84cd17fa2edc2098c130d5a2db41878879181502e6050809b001202fc1bd837717fa2edc5ec80c914e2440c409881b280a1d8405f837701360dec53880a1182600241b78191142202e45b6831323161d2c44f80f3021608745e493010106316205cc0b9017d032630980bf06f60ddc60983b507660eb45088a7116da07c4881851310262f9ca0280b9a76a04d409d873b00e1026e1b78e851e2e1adc22580a101020354003809b046e060c37386b28137028405f8377000e0dbc3b28231019e036406480b90136012a06cc3d9135a041204dc0070eca028405f836f019202e4381809b01a623ea06ac009013a02fc004837706de3a145fb82171e2e1adc5ef80a101022f4400384390a5a152c07c844b2415034e4d186a712fd028605f80a100120dec1bb800706de2b2c5698ac115aa1a647428e210d5a2b3456382170b4e10e44d18a011042209452088150fd61c6c31682b1158625fc56285490aee2e8422583d915760c3c1e3888506ae141c93e40cf9772301c5c08be88197) (q (ReplayFast.packedGroup 6 0x29c2059c007182502c60038c60815f001c64440ab800e2c1a049c007142101e60038a3c80db1804025406980d201b202fc4d3002d009616d822913520092006c4870095001e00380091b91001e5bf85670156024c07d800d1092205400380b111ad001e03c800700be18b40ac4079812600344248815015616e4025405f800e017c346818100f1017e049805f00f2159c05988d7021202bc03c85670166235c0068849102a03ec9d0840b1d7a07cca3840af815603ec0068849102a02ba059c0ab01f600344248815016307ac057c0190b8902b6194801680f3024c6e486c31b7603ec0068849102a01e40f5896501571bfc2b38b1480f3003442487eb009601e4055801680f3001c2b388d7076e01e2055c5330f7902962b180168147086400b4007800e028c0fa93528147017c460400780be024c0068849266e205407d80070d8616fc3398326813f0d1c3e783bc813b2fdc37d8ca28133103c025408d8aea015c6e9408b8df6311a043c52d0095021601980de80f318b403c40358096184c0f98f7f006a07cc0258613082212242db91c70a8e109201ac04b006a115c0f9861323a100d602581f30c26104401a91c9168e471a01ac1f30096184c20885b70116012c30981f30822471c0f9804b0c26104424485b7084a021c0428034811712248e3880b0849021e0f9804b0c26104424483250b6e081c02591c72722474429e8424810b26945c3408194962ae456a813f15f901ce038808701022f7c0428ac700061b1c5f48b2700a601cc532808b17c501ce0438085158e000c59386c700a6085c0394085810202144a88087a7d62f9a042cbdf03e601c4029808517ce17fc1848b27001a212440a801a810b23f40298bdf03e601c40428017010e01c40798d3b005a03d450281c51aaa45ac593870306162d82042c05317be02140168545011a03cc25784c9069611fc593408d97be23f40f98071010f230c029408580a613341a58d55164d02060048584800b00149a5407f800a184203cc005069d01d6002893680cf0014046405d800a074a02dc0050c9d0166002814680af0014739403f800a1baa01dc005174100e634a8038805700246e94027800a128200cc4110095005e042801700322b245f98d550a962ca488480090ea22fac0998bec8023001400840218c26012a00ccdbf0102008401e804b00320e2c01080270df638845ee80d31d0a2fb2013c003010d006601380190041009e004910880331bec5f540178dee0082002c005002e0062002c00500960064230802a8033012c002852b003233bc01d8d028033077c4df4005800a006467d4005800a1a6c34e8017004e006473880591d5d00662cb8018804f012c22f80190b2e3b6a00bc027007e00147358245002e383a01fc04b08b2001473b8245002e386a00cc9bf0d361a7400c804b00ae00fc0b8880c807f015c025801900b601e401f405b80b6006434d869d00b30fe444b805880b7015c0258019000a39c42308e7680af26fc34d869d02e2015a02cc253048a386a02bc019137e015c025845f08a6001436f80590cd63b1411c82451c824fb470d4059800a39da02bc027000a399c34d869f048a382c5ae88ca804f009c025405588ae012a024c45d0095006637086790d321a7c33f8cff1996006467d85230a1605bc66385a3024619ec67340198032012434e89bf0d3212fc34d842519de23342d08cd3009614ac218805500b20dbc3a6861b00ae1b2200cc0190159016607d800d00af17e4232405599ce012c0028ce30d361a6434e869f03660fac095802d0702104c0338cee803300144df86df0cd6340c02a85ed0032336a02acd030d361a641094049937e1a6c34e84bf0096109403a8d02807b1bec016403b88b6117c67d4031835e0f7a015c6e10dc61b7c0258079256e01540b7883480330014120823b19c5005e02b80050d361b8c34e86df0d3e081c5ae8a59085a129c00b400580321a6c34c869f1a060c0430d8005040e135c66b4019805601fc33e867901ba112c00c84c7000a199c23185f2803301fc015844b01ba006433e8679097e00c417f8a3100b900c634f869b005601fc97b8b5d0d321d2434e804b168e01e401f84bf0602386c37086df09620a5472e81cf0b4237c406685971dc6065c76984b5007a0fc400f803100b61b8c4298117106a39746cc80e1007601241e682bd0cb23ba2015c04b0dc21a6c371869d0dbe009c21284a700e2122401580991d8a3a3c22b8edb0b2e16840938ee31be2016441a40998d361a6418082130cce145a013c075004d01e6230845d1d6d00fe757845f1db500f601f803d1c1501d603a871919e501d62288260805734f469784591985006603a801900f200ac45091aa8113104c025407f80fe022400289be8113022434f8699071a160434d82071c06126451f8d9f03520f1473e408996060b0203fc68100fe0b5c16a80a280ff26fc002887680d301a43218639195901b664e863b193d01a613b8ca480cf015442a404b80ce01a4025808880d3012c61c806794ae1ad453a8a568097012c00487d880971754033809d0b4e01fc00180710c0601b42b9816b0096026437d8b2100d246743e0409980fe000c04e80710baa026452b406d813a01fc03880030baa295c036809997722ce409f821700e629fa036c09d00fe180c03880030baa) (ReplayFast.packedGroup 6 0x18c63b800912a20144636406181fa00ea02ecd55000101460998c7080971aa4355805280930744112403f990a32cc65485fd197900e601c803f1f82012493e403f8242049c7e24039a4f63efc02a927880570bb41758446803f02540004017840e0bf464a884d01ee07dc07291af207209747b840138da60002005d37300e9000e03b803e8003374c004801f000224940108d9b000603ac6d540039372004a000c0010d8a002c00f800307b2025c00383250156004c2a392cf0df61a1c34a80af00ba02f2000c6c51ba6002c2b8801f00060f6404b8065002e001c19280ab0026000401584d504d64bdc8a9810f0c821bec863906b02c201e2015d2cf0015007e00586c50056007c01c857921ae194403d810f015900e66cd80130116012c015801f0d8a00e4069404b8056037a009cdd300161b14025802b0ae218b4009800301860b4a009c07111d21b1405f89250032012c01580130191012e00b80b9124a1b1405f800b000e01cc05986ab0126020c02581f1003236ac2d4894f026e225440e84670f1e0294146857d04b6097c066902d0191012e36280bf017223a42c080398016151c492801903ea1b146d5813701e60ba2000c03900020c9403889250d8a0182000c001003e014201ccd9b0096037c000800b0316044c042803905dd012e000827d002f1f9c005400180e2005c6e980010766002c632868d259d005e000802b0d8a24946cd8017017e012c06440179b361b14492801700c3034c025c019124a004e00980211071005e000802b1371000606f8efd0d8a034c49280190146005c0ca808301620184492800b000e03640f886fb009636ac2d485c301a200049b24017810602c43628925001607c4070857100be02ec2338017026a059c3ae8805129e36aa058c6c50161028e36280a3016301e49a880b10106002c059892503e215c400c80e100be36ac2d4894f112a170c40d846707de1d84476801681c3249400c80e081471b14492800b000e037c06c8efd03e2034c00c80a301c304dc6d540a381061aac00c80a3017636ac066c94f1026207442c878f023d02ee00c889d0fc220145da85c48147002c02f85710afa1bb405180a5026a119c41781e71b5502ae09c8003015623a41e080ba811b041404640a580be0292048d3c700e9002e6e98dbb1b56002449284bf01a6002c06c84cb010e0084822408f81ea0442046c151002d016e24080168057374c015804181fa015a015c0e1026a36ac6e9808f005624941d786d700821dcc12d801101a616a4725805b105a31940668b408083038409a802b124a36ac6e9808d01220104008800b019a36ec0698a79263e4b42048cdd3075e1b5c632404180821bec04840e19ba6023c1d783a704b60e9418390a9005624946d585a90dae016c0088c6501ce033406984710c4902460978dac80f70eb4189881700f62a3c9c5400b80b604ea003c9a5000e397c0488571134a03fc133841b0012002c3e585b2801702442b882670b92043c26889a5265e2e7420d800903b651f4684853d001608fc071812501c23c1c842805525f241ea048c0910a7a067c45f410b87b6025a048c9a51ba501ee017831f2612076451b938a800f374c0038924807f01ec00b401f807e1b1400f40758236168a01fc9251ba6023403a87e700b60c0a00fc575011a0ec4048810b007e18d409f8695002e120400f8d251c6504fe085857507620e949808ad705ba007469281890382147a048c0d30122249402d80d8812336ac2388925011a024409f8dcb100220140a3852b033a366a0a3c92503ea00644a7413f811a037a01ac207006900fe36b83b1020e00fa088c4cb09d9038607081108277002449240e18c92020c0704131810e022433b412f815603d403c411f8dea1874146400f801e0274067c6b5205d003e098800f08460c02007c00f025e106c06787070a8e043c01781fb14ee3072067c09d025e16b420d8131001e1604067838d0e0e1af42da89bd04423a8c52e872c819f04bc098841d2702106c00785470e0e27840679237023e3e8a09bc5a901be07c40698baf1df9029608280a48027004c4924131801204be010892481e703cc095c05f020a13f204ec09d024a047465b86fb18050276004812500420272025c4350095049e229804a824b18240254121889e012a08fc4610095047630c804a823715342c941158a9a120a00bc569002d042e0a58016820f15bc00b41058ada005a07ec56b002d03ee36a801681f301c428a40f180e24302075c071172d013e358804e81ab151c33a407f80e2095a026c04d0c8101f621c804a80b7374c003c00700b636ac4a7881b0fca01f400b84bf01a901f625f85eb08ce016c0038dab129e206c3f2848d01a5016e025840b08262c32028c9b90191001e6e981eb03e2037c003801383e6366a003c62d002601fc00b80511b76133402584131b56184c83680f3092e0d0c092805b062a034c003883700fa139a06acf1301a5023e04781af035618b41d7807f002e002436b8c6500222494241804b01aa10943098908811f18b41d7805900ae0bdc1ef83190a3d001e003808e81cf001c0b240e3800e23da070c0070aa9037e003934881b3001c4f640d5800e2332069c0071cd9033e003875a8083001c02040cd800e43b2064c00716d902fe0038bc88177001c55e40b9800e))) (q (ReplayFast.packedGroup 6 0x1e6c3f1863118121e0c0304019802a000400c8051001a017437d8095017a00445988a0f0096300c00380f5029d00664118018800b001400680230df2049405e8c0280471bec0064005803e00144ae4015803e2572002c023001a017400286f9000d001601183bb01761a2404d805d000a1dfc02f826f17aa0d42002c023002a0bf400f80bb0d06026c03d800d00ba02541a8800500ca01241e284988047005405d809b004646f40f9803323fe08bc91e8527006100ce02e8ab1006301a494540238176026c02e86a10045005605d8685013601749d782fd002a008e38b824c802b02ec04d86550d0a4ebc00684e30dde07bc8e9400d803e2574000800d0176026c04a8023002a00c449080150046025405d809b00620c240f9860d277a00fa018cc87196e32b4265834a8047000400a807b004618c404a80bb017a02b4341868503d604649b580510816011c3cd879d0eee1fc401880330072085c03f82f300e6023c509403980a6023c51940318f3a1fc401887010067321c0478a3a806330443028c06804702f404980bd002a008c38084e30202301a011cc11196e1e1c555401580ba188a007c095001e01ca003c007088d003e04a820a800f2a245d1400380a2000603b85710046007c05980850062356400a8001040e00cc00889d2800300ec05880a3000e02140188d59001e2d1c024800100f22ac41a840018ae200c40428aa900020134011801f0162028c00a8039171a000a01cc057007100ee2b88023003e02140188d59001e001c5a380b101460054076803b040e2bfc0248079007301ac0d440318d0e02c2011c0150dae00240018b99011500660188022802b017401c8019000e02142b885a300de0294343809b1ab22aa4629800f231e00040268015042a41ec0af915c80330064059403987b202140378039001e3f249448055250101be0428007168e4bdc26a8d5880d702f400e8819003e01ac00e806e80e32b34184802101f23002037c0210df62b349de8c0080d7007405e86fb1659007637d801c80cb081c51f8048803b175400e80950895007600e8125012a00b4039807d010e01ec954406380ba2cc200ec085003a175405280a3165d007600f801d0c8651c2021c5dd008d007610b86fb00c60c241a3801d005a04c4039832500850076031806d0b4e0c2435485d5000e01cc03e85e11042209441f871b003a141c22580852551018e321863f0df62fe40048c08802701c40404005800a004a02fc1550025016e0388c6e809b1404009404780e23cc2022c07126d1010e3798012806f01c441c40339626004a014c0710659007603883548033048c009401780122572006c06318ed002e03d800c8007004c00580850ae2017c27d8083003e04ac0848003021a03fc04b8007009a0064263801d02863bac00b4019810a002c00c86750df200a2005c019010a007c05d800b0136081c022809d0292012200cc0010066006401b802100862fea00cc013003e0064271809700662cc44ef879b0fa6283c5e38c6300c900de009801f0032025c0198b311822035461193bd181100ce00980970196138c175801f003207bc04289df0df61e6c51d8587051e317c0198043011900ce4ef879b0eee0bac0f786fb258602f465b40318df62dd2017c1070171004e03d801280570a4c58f401d80b600244f082fd012202dc02d80090cb600cc00692f901b6031400e8f950ae2035c84680b1014600c4006800f00f208ac037842f048600dc02a84bb1ed63cfc7c8850d008d007602d801d005e00ac00f80db0cea18bc02c81170259016e048803300b60032015c0910066003401589e100b713044e9402b815e00ac048801f00664be4103809d03720122015c0b501b600cc01580070ae201d4260805f0252016a015c009016a02dc1eb803301224be406e84c107ba3e5401c886900d6027c04c802b017d027e04f87cf167902fe7d3923f00aa4902000c9a7000102f64a88000817729d400040b992e20002059c141000102c68178000815f3b0c00040ad9a320002055c54300010296365800081471ae4000409b8d6a000204bc389000102560ea8000811700042a48571075e18c408183e9013600740fc808a812704740928cb68017000400385450ae2050436986750246002a048c75100010236000812500421d44651408b875e09c2041c007168d01268e88f7f00aa472200bc049002d00a600f820703520214082805f09f6001c5a384bf00520bf40418f7100aa46b2042c5490001020e10381a900520bf48d8407b8a960002022c571000e265c303401992ba0114000800915f215142b88751097e2b8c00c800115fa002457c8ad51aaa2ae407480810692015c4098269157d01164c5804512b901e695792bd00aa3fb2022c0010a8a01143fa8d58808b000403b8d550012274c003807b0ae215142cd809d27ae01e40228075012203040d68001000e112c2a2902f006e1a24a38865d07a203bc629870880f30004003807700f6166c0638d55013a00244e98229069a112c2a2812b00be2b9c589808d010619a403c4083800251c42b88057045215140cd835105e21c243ee80550e2901ee00085710a8a168c03d9299024635ba03dc7f5000101e637d80f700e501de067800080cb00042a48571000e29546ac81230016017a028c00100ba00f459f801f15d6) (q (ReplayFast.packedGroup 5 0x1c004802d141203d4022879b0fb61e743f88001005a2ffc00e82170d62049400a40098016000c009800b0012017403186f91669002e00b801100161bec0048144802f003402e800b0c6217541db80a1002e085c3998118802f1c04005805d0df600245ab400b8df60174008800d000628bc00b800b00ce12fc08a8210802f000c5ba40118022001200ac5df0bc619c4275812109d900460008051000e03d4006800300121bec02e8b4d0d62085c022813d0f3a029c3f880110082315404c9036801b0014001800926420004006805d000600240288007024a0054354801d002e0bac5958a09042e277c77280f50f361e7433887db0fe2016c27581210bc5005e092805d0012000c00380171656085c4ef946901e1005e003800300ba049437d801580122ffc3c38b4c801b0174002800d0006001c0048a9f17fe2d3410b81250e25003637d800d002a002402e88b8802b000c006801380ba2caa006c01d000617540038347042e1bec00683c7001e29a41038b65093204040128bfb2346199402c400f80120012006c6fb0df2013c3d1933713be29a40048a6e8007000c02e8007002603d4007800d13e21bec4f4400d801e001c0068b35002a009c0154015801e003459a8015000e16dc59e8293163e1b5c0338034801b000400a800703e6180c00785b7003a005c00684150df600dc5848059084a199494e400d802e003c0064017897e00560078023001e1be43114013800e006c00381f3103a1e7c014400f800e022403685a703e6010a006c6fb1645001e0038961001a00240c2400d9a56257402e80010026003c0068aeb011202f457e85b7000e2ae410b801510261e845808abf00ae017c38e8f88802b000400680bd15fa169c5758089004216f2009c001017a003457e85a715d6022401085bd000202f40068afd00ba2ae43588217001e169c57580890042001c409881b0f421ee43f88b010bc22afc02a8057015203f2007c00d017a0174009400d8df6001e00b8001159651c4010802d01123af440d87f1001a02445668a61000d0036000802d0a564c340558072801703ec017400780022b2c010802d01123af440987b90b5241dc02e8aae800b003437c801f12ba0004006803d001a00640028015001a1bec04a80bb00e6026c265834b18050016002801f269a081c05e80070b92002a003c00100ba001400f8207017a1c1405d868500460bf400685cb0816003c003805109961bec000805115a2016c507400780ba01641ec80070959008e00c800c802b003400a80198df6018a00ac0bd002a00640118bfb00ba00140f580470f2a1e840118c03009e001c006801d178e) (ReplayFast.packedGroup 2 0x7c00780bd000e000402e800319462d44184802101f232ca001c6fb0006000402e80bd00e22cb2001c001017a2fda000c05d001a0004005800300122cac10b85d5076e001431680a10e66019a004c05d001a0004411800902162e62004c5750003003c00080030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40415 : (runProg 6 (evenMask 217) (s40415,get4 s40415 0) p40415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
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
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h68 h75 h76 h84 h96 h100 h103 h104 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s40415 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z6893,(R u1 Z4 1)⟩,⟨Z909,(R Z4980 u96 96),Z7606,Z909⟩,⟨(R u65 Z1698 65),(R (R Z5643 u96 96) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z6360,Z2669,Z2669⟩⟩,⟨⟨Z265,(R Z4107 u117 117),(R Z7025 u116 116),Z265⟩,⟨Z1079,Z5262,(R Z7780 u116 116),Z1079⟩,⟨(R (R Z1920 u103 103) u117 117),Z5809,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2953 121),Z6538,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,Z4416,(R Z7244 u75 75),Z473⟩,⟨(R Z1232 u96 96),(R (R Z5414 u117 117) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2187,(R Z6020 u68 68),Z2187,Z2187⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6725 u68 68),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z696,Z4616,Z7450,Z696⟩,⟨(R u20 Z1409 20),(R Z5538 u117 117),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2415,(R Z6192 u75 75),Z2415,Z2415⟩,⟨Z3522,(R Z6806 u68 68),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3786,Z6926,(R u65 Z24 65)⟩,⟨Z958,Z5019,Z7634,Z958⟩,⟨Z1757,(R (R Z5671 u100 100) u127 127),Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),Z6400,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4239 u117 117),Z7072,(R u7 Z302 7)⟩,⟨Z1112,Z5305,Z7820,Z1112⟩,⟨Z1960,Z5855,Z1960,Z1960⟩,⟨(R u57 Z3019 57),(R Z6594 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z519,(R Z4450 u96 96),(R (R Z7288 u75 75) u116 116),Z519⟩,⟨(R u121 Z1280 121),(R (R Z5431 u96 96) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u75 75),Z6054,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3352,(R (R Z6746 u68 68) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R Z4691 u127 127),(R Z7499 u116 116),(R u7 Z723 7)⟩,⟨Z1487,(R (R Z5583 u117 117) u127 127),Z1487,Z1487⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6234,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3572,(R (R Z6827 u68 68) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,Z6953,(R u1 Z40 1)⟩,⟨(R u20 Z980 20),(R Z5195 u96 96),Z7708,(R u20 Z980 20)⟩,⟨Z1790,(R (R Z5706 u100 100) u127 127),Z1790,Z1790⟩,⟨Z2833,(R Z6442 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z330 71),(R Z4299 u117 117),Z7133,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z5340 u96 96) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z5872 u127 127),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R Z3069 u127 127),Z6640,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z621,(R (R Z4499 u100 100) u117 117),Z7326,Z621⟩,⟨Z1338,Z5479,Z1338,Z1338⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6098,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3413,(R Z6764 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u112 Z788 112),Z4724,Z7540,(R u112 Z788 112)⟩,⟨Z1557,(R Z5602 u96 96),Z1557,Z1557⟩,⟨(R Z2584 u58 58),Z6278,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3644,(R Z6849 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,Z6988,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R Z5236 u96 96),Z7748,Z1038⟩,⟨Z1838,(R Z5752 u127 127),Z1838,Z1838⟩,⟨Z2885,Z6492,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u96 96),(R Z7175 u75 75),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5371,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z5984 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6700,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,Z4558,(R Z7386 u116 116),Z657⟩,⟨Z1385,(R Z5512 u96 96),Z1385,Z1385⟩,⟨Z2336,Z6138,Z2336,Z2336⟩,⟨Z3456,(R Z6785 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R Z4948 u117 117),Z7581,(R u65 Z851 65)⟩,⟨(R Z1605 u127 127),(R Z5620 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2637,Z6316,Z2637,Z2637⟩,⟨Z3674,(R Z6870 u68 68),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3753,(R Z6899 u116 116),(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R Z4985 u96 96),Z7612,(R Z913 u84 84)⟩,⟨(R u65 Z1704 65),(R (R Z5647 u96 96) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2676 20),Z6368,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z270,Z4114,(R (R Z7051 u75 75) u116 116),Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5276 u127 127),(R Z7792 u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,(R Z5816 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6548,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4422 u96 96) u100 100),(R (R Z7255 u75 75) u116 116),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),(R Z5418 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,(R Z6028 u68 68),Z2194,Z2194⟩,⟨Z3320,(R (R Z6731 u68 68) u75 75),Z3320,Z3320⟩⟩,⟨⟨Z702,Z4632,Z7464,Z702⟩,⟨(R u76 Z1430 76),(R Z5550 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2426 u48 48),(R Z6200 u75 75),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3530,(R Z6810 u68 68),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,Z6933,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z5034,(R Z7671 u116 116),(R Z967 u84 84)⟩,⟨(R Z1761 u100 100),(R Z5685 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2809 126),Z6412,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4259,Z7076,(R u7 Z310 7)⟩,⟨Z1116,Z5310,(R Z7828 u116 116),Z1116⟩,⟨(R u104 Z1965 104),(R (R Z5859 u117 117) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3029 57),Z6604,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4456 u96 96) u117 117),Z7297,(R u76 Z591 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5435 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2241 u75 75),Z6066,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3372,(R (R Z6750 u68 68) u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),Z4704,Z7513,(R u71 Z740 71)⟩,⟨Z1498,(R (R Z5588 u96 96) u100 100),Z1498,Z1498⟩,⟨(R u57 Z2512 57),Z6242,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z6832 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,Z6961,(R u1 Z44 1)⟩,⟨(R u20 Z984 20),Z5206,Z7719,(R u20 Z984 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5723,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2840,Z6452,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z336 7),(R Z4311 u127 127),(R Z7143 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5344 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5960 u68 68),Z2083,Z2083⟩,⟨(R Z3095 u58 58),Z6650,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z628,(R (R Z4511 u100 100) u127 127),Z7339,Z628⟩,⟨Z1346,Z5486,Z1346,Z1346⟩,⟨(R u76 Z2284 76),Z6106,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3425,(R Z6770 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u112 (R u76 Z802 76) 112),(R Z4730 u127 127),(R Z7550 u116 116),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1572,(R Z5606 u96 96),Z1572,Z1572⟩,⟨Z2605,(R Z6288 u116 116),Z2605,Z2605⟩,⟨Z3651,(R (R Z6854 u68 68) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4060,(R Z6999 u116 116),(R Z163 u12 12)⟩,⟨Z1047,(R Z5241 u96 96),Z7753,Z1047⟩,⟨Z1873,(R Z5767 u127 127),Z1873,Z1873⟩,⟨(R u104 Z2920 104),Z6504,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z421 65),Z4382,(R Z7198 u75 75),(R u65 Z421 65)⟩,⟨(R u20 Z1187 20),Z5380,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5992 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R Z6710 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4575 u117 117),(R Z7409 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1391 u75 75),(R (R Z5517 u96 96) u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2346,Z6160,Z2346,Z2346⟩,⟨Z3471,(R Z6790 u68 68),Z3471,Z3471⟩⟩,⟨⟨Z859,(R Z4953 u96 96),Z7588,Z859⟩,⟨(R u64 Z1616 64),(R (R Z5624 u96 96) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2655,Z6326,Z2655,Z2655⟩,⟨Z3707,(R (R Z6879 u68 68) u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z6918,(R u1 Z16 1)⟩,⟨Z917,(R Z4989 u96 96),Z7619,Z917⟩,⟨Z1724,(R (R Z5651 u96 96) u127 127),Z1724,Z1724⟩,⟨(R u20 Z2681 20),Z6376,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z288,(R Z4203 u96 96),Z7059,Z288⟩,⟨Z1103,(R Z5284 u127 127),Z7800,Z1103⟩,⟨(R (R Z1949 u46 46) u54 54),Z5830,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z6564 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z483,(R Z4429 u96 96),(R (R Z7263 u75 75) u116 116),Z483⟩,⟨(R u121 Z1265 121),Z5422,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,(R Z6036 u75 75),Z2210,Z2210⟩,⟨Z3324,(R Z6737 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z707 7),Z4644,Z7475,(R u7 Z707 7)⟩,⟨Z1461,(R Z5562 u117 117),Z1461,Z1461⟩,⟨(R u112 Z2434 112),(R Z6212 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3545,(R (R Z6816 u68 68) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,Z6939,(R u65 Z32 65)⟩,⟨(R u20 Z972 20),(R Z5047 u117 117),(R Z7683 u116 116),(R u20 Z972 20)⟩,⟨Z1765,(R Z5695 u100 100),Z1765,Z1765⟩,⟨(R u126 Z2816 126),Z6422,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4267 u100 100),Z7089,(R u71 Z318 71)⟩,⟨Z1123,Z5316,Z7837,Z1123⟩,⟨Z1975,(R Z5864 u117 117),Z1975,Z1975⟩,⟨(R u57 Z3033 57),Z6616,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 (R (R Z597 u68 68) u75 75) 76),(R Z4464 u96 96),Z7301,(R u76 (R (R Z597 u68 68) u75 75) 76)⟩,⟨Z1319,(R Z5440 u96 96),Z1319,Z1319⟩,⟨Z2250,Z6076,Z2250,Z2250⟩,⟨Z3378,(R (R Z6754 u68 68) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R Z754 u75 75),(R Z4711 u117 117),Z7518,(R Z754 u75 75)⟩,⟨(R u126 Z1536 126),(R (R Z5593 u96 96) u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2542 121),Z6254,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R Z6839 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z6967,(R u65 Z68 65)⟩,⟨(R u20 Z988 20),Z5216,(R Z7732 u116 116),(R u20 Z988 20)⟩,⟨Z1821,(R Z5739 u117 117),Z1821,Z1821⟩,⟨Z2850,Z6464,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z342 7),Z4331,(R Z7150 u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5349 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R Z5968 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3121 u116 116),Z6664,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z646,Z4531,(R Z7360 u116 116),Z646⟩,⟨Z1358,(R Z5502 u127 127),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6116,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,(R Z6775 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R Z4924 u96 96),(R Z7562 u116 116),(R u1 Z823 1)⟩,⟨Z1579,(R Z5611 u96 96),Z1579,Z1579⟩,⟨Z2611,Z6298,Z2611,Z2611⟩,⟨Z3661,(R Z6859 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4072 u96 96),(R Z7007 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z5245 u96 96),Z7763,Z1054⟩,⟨Z1879,(R Z5782 u127 127),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6518,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z436 u75 75),Z4387,(R Z7209 u75 75),(R Z436 u75 75)⟩,⟨(R u20 Z1199 20),(R Z5389 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2164,(R Z6000 u68 68),Z2164,Z2164⟩,⟨(R u64 Z3221 64),(R Z6715 u68 68),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z681,(R Z4586 u127 127),Z7416,Z681⟩,⟨Z1395,(R Z5522 u100 100),Z1395,Z1395⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6172 u75 75),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3503,(R Z6795 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u20 Z877 20),(R Z4965 u127 127),Z7593,(R u20 Z877 20)⟩,⟨Z1659,(R Z5629 u96 96),Z1659,Z1659⟩,⟨(R Z2660 u116 116),(R Z6342 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3713,Z6885,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,Z6922,(R u65 Z20 65)⟩,⟨Z928,(R Z5000 u100 100),Z7627,Z928⟩,⟨Z1744,(R (R Z5662 u100 100) u127 127),Z1744,Z1744⟩,⟨(R u20 Z2685 20),Z6392,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z295,Z4231,Z7064,Z295⟩,⟨Z1107,(R Z5291 u127 127),(R Z7813 u116 116),Z1107⟩,⟨(R u104 Z1953 104),(R Z5836 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6580,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4439 u96 96),(R (R Z7276 u75 75) u116 116),(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5427 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6044,Z2223,Z2223⟩,⟨Z3337,(R Z6741 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),Z4676,Z7491,(R u7 Z716 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5577 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 Z2487 112),(R (R Z6226 u75 75) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3566,(R Z6822 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,Z6948,(R u1 Z36 1)⟩,⟨(R u20 Z976 20),Z5054,(R Z7695 u116 116),(R u20 Z976 20)⟩,⟨Z1773,(R (R Z5701 u100 100) u127 127),Z1773,Z1773⟩,⟨Z2826,Z6434,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),Z4284,Z7101,(R u71 Z324 71)⟩,⟨Z1127,(R Z5326 u127 127),(R Z7849 u116 116),Z1127⟩,⟨(R u7 Z1995 7),(R Z5868 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6626,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z606,(R Z4470 u100 100),Z7320,Z606⟩,⟨Z1328,(R (R Z5453 u100 100) u127 127),Z1328,Z1328⟩,⟨(R u112 Z2269 112),Z6090,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3386,(R (R Z6758 u68 68) u75 75),Z3386,Z3386⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4719 u117 117) u127 127),(R Z7529 u116 116),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1547 u96 96),(R (R (R Z5597 u96 96) u100 100) u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2563,Z6264,Z2563,Z2563⟩,⟨Z3613,(R Z6844 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z6976,Z88⟩,⟨(R u20 Z994 20),Z5227,Z7741,(R u20 Z994 20)⟩,⟨Z1828,(R Z5748 u117 117),Z1828,Z1828⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6480,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4356 u117 117),(R Z7161 u116 116),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5357 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R Z5976 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3197 126),Z6672,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z651,Z4546,(R Z7375 u116 116),Z651⟩,⟨Z1368,(R Z5508 u127 127),Z1368,Z1368⟩,⟨(R Z2321 u61 61),Z6124,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,(R Z6780 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z843 65),Z4935,Z7572,(R u65 Z843 65)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5615 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2620,Z6308,Z2620,Z2620⟩,⟨Z3668,(R Z6865 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4086,Z7018,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5249 u100 100),Z7769,(R Z1074 u117 117)⟩,⟨Z1894,(R Z5788 u127 127),Z1894,Z1894⟩,⟨(R u121 Z2949 121),(R Z6528 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4404,(R Z7220 u75 75),(R Z462 u12 12)⟩,⟨Z1224,(R Z5407 u127 127),Z1224,Z1224⟩,⟨Z2180,(R Z6008 u68 68),Z2180,Z2180⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6720 u68 68),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z689,Z4603,Z7428,Z689⟩,⟨Z1401,(R Z5529 u100 100),Z1401,Z1401⟩,⟨(R u126 Z2393 126),(R Z6180 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3515,(R Z6799 u68 68),Z3515,Z3515⟩⟩,⟨⟨Z897,(R Z4975 u117 117),Z7598,Z897⟩,⟨(R u65 Z1689 65),(R (R Z5639 u96 96) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u116 116),Z6350,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3729,Z6889,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z6894,(R u1 Z5 1)⟩,⟨Z910,(R Z4981 u96 96),Z7608,Z910⟩,⟨(R u65 Z1700 65),(R Z5644 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2670 20),Z6362,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z267,(R Z4108 u117 117),Z7031,Z267⟩,⟨Z1082,Z5263,Z7783,Z1082⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5810 u127 127),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2954 121),Z6542,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z476,(R Z4418 u127 127),(R Z7251 u75 75),Z476⟩,⟨(R (R Z1233 u84 84) u96 96),Z5415,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2188,(R (R Z6022 u68 68) u116 116),Z2188,Z2188⟩,⟨Z3317,(R Z6727 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z699,(R Z4619 u127 127),(R Z7451 u116 116),Z699⟩,⟨(R u20 Z1412 20),Z5540,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2417,(R Z6194 u75 75),Z2417,Z2417⟩,⟨Z3524,(R Z6807 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,Z6928,(R u65 Z25 65)⟩,⟨Z961,(R Z5020 u127 127),Z7639,Z961⟩,⟨Z1758,(R Z5675 u100 100),Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),Z6404,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4243,Z7073,(R u7 Z304 7)⟩,⟨Z1113,(R Z5306 u127 127),(R Z7821 u116 116),Z1113⟩,⟨(R u104 Z1961 104),(R Z5856 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3020 57),(R Z6596 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4451 u96 96),(R (R Z7290 u75 75) u116 116),(R u76 Z584 76)⟩,⟨Z1282,(R Z5432 u96 96),Z1282,Z1282⟩,⟨(R Z2238 u75 75),Z6056,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3353,(R Z6747 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4692 u127 127),Z7500,(R u7 Z725 7)⟩,⟨Z1495,(R Z5585 u127 127),Z1495,Z1495⟩,⟨(R (R u112 Z2503 112) u128 128),Z6236,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3574,(R Z6829 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,Z6955,(R u1 Z41 1)⟩,⟨(R u20 Z981 20),(R Z5196 u100 100),Z7709,(R u20 Z981 20)⟩,⟨Z1791,(R (R Z5707 u100 100) u127 127),Z1791,Z1791⟩,⟨Z2836,(R Z6444 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4300 u117 117),(R Z7135 u116 116),(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1137 7),(R Z5341 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2072 104),(R Z5954 u68 68),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3071,Z6644,Z3071,Z3071⟩⟩,⟨⟨Z623,(R Z4503 u100 100),Z7328,Z623⟩,⟨Z1339,(R Z5480 u127 127),Z1339,Z1339⟩,⟨(R u76 Z2278 76),Z6100,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3415,(R Z6767 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u112 (R u76 Z791 76) 112),(R Z4726 u127 127),Z7542,(R u112 (R u76 Z791 76) 112)⟩,⟨Z1558,(R Z5603 u96 96),Z1558,Z1558⟩,⟨(R (R Z2585 u54 54) u58 58),Z6280,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,(R Z6850 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3958 u117 117),(R Z6990 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z5237 u96 96),Z7750,Z1041⟩,⟨(R Z1839 u40 40),Z5759,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u64 Z2887 64),Z6496,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4372 u96 96),(R Z7179 u75 75),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5372 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,(R Z5986 u68 68),Z2131,Z2131⟩,⟨(R u126 Z3206 126),(R Z6702 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,Z4560,Z7392,Z663⟩,⟨(R Z1388 u75 75),(R Z5513 u96 96),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2342,Z6144,Z2342,Z2342⟩,⟨Z3458,(R Z6786 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z853 65),Z4950,Z7582,(R u65 Z853 65)⟩,⟨Z1612,(R (R Z5621 u96 96) u117 117),Z1612,Z1612⟩,⟨Z2638,Z6318,Z2638,Z2638⟩,⟨Z3675,(R Z6871 u68 68),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,Z6900,(R u1 Z12 1)⟩,⟨(R Z914 u84 84),(R Z4986 u96 96),Z7614,(R Z914 u84 84)⟩,⟨Z1712,(R (R Z5648 u96 96) u117 117),Z1712,Z1712⟩,⟨Z2678,Z6370,Z2678,Z2678⟩⟩,⟨⟨Z271,Z4116,Z7054,Z271⟩,⟨(R (R Z1100 u30 30) u54 54),Z5279,(R Z7796 u116 116),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1931,(R Z5827 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6558,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4423 u96 96) u100 100),(R Z7258 u75 75),(R u76 Z480 76)⟩,⟨(R u57 Z1242 57),(R Z5419 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨Z3321,(R Z6732 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z703,(R Z4635 u117 117),(R Z7466 u116 116),Z703⟩,⟨(R u76 Z1436 76),Z5551,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2427,(R Z6202 u75 75),Z2427,Z2427⟩,⟨Z3531,(R Z6811 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,Z6936,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z5035 u127 127),Z7674,(R Z968 u84 84)⟩,⟨(R Z1762 u100 100),(R (R Z5686 u100 100) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2812 126),Z6414,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4260,(R Z7080 u116 116),(R u7 Z315 7)⟩,⟨Z1118,(R Z5311 u127 127),(R Z7830 u116 116),Z1118⟩,⟨(R u104 Z1966 104),Z5860,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3030 57),Z6606,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 (R (R Z593 u68 68) u75 75) 76),(R Z4459 u96 96),Z7298,(R u76 (R (R Z593 u68 68) u75 75) 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5437 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2242,Z6068,Z2242,Z2242⟩,⟨Z3373,(R (R Z6751 u68 68) u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R Z4706 u127 127),Z7514,(R u71 Z745 71)⟩,⟨Z1499,(R (R Z5589 u96 96) u100 100),Z1499,Z1499⟩,⟨(R u57 Z2518 57),Z6244,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R Z6833 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,Z6963,(R u1 Z45 1)⟩,⟨(R u20 Z985 20),(R Z5207 u127 127),(R Z7721 u116 116),(R u20 Z985 20)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5724 u127 127),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2842,Z6456,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z337 7),Z4316,Z7145,(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5346 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R (R Z5962 u68 68) u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6652,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z635,(R (R Z4512 u100 100) u127 127),Z7349,Z635⟩,⟨Z1347,(R Z5487 u127 127),Z1347,Z1347⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6108,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3427,(R Z6771 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z811,(R Z4731 u127 127),Z7553,Z811⟩,⟨Z1574,(R (R Z5607 u96 96) u127 127),Z1574,Z1574⟩,⟨(R Z2607 u116 116),Z6292,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3653,(R Z6855 u68 68),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z194,Z4067,Z7002,Z194⟩,⟨Z1049,(R Z5242 u96 96),Z7755,Z1049⟩,⟨Z1874,Z5777,Z1874,Z1874⟩,⟨(R (R Z2926 u116 116) u128 128),Z6506,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4383,(R (R Z7200 u75 75) u116 116),(R u65 Z422 65)⟩,⟨(R u20 Z1193 20),(R Z5381 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5994 u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6712 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4579,Z7412,(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1392 u75 75),(R Z5518 u96 96),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6162 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3472,(R (R Z6791 u68 68) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z864,Z4958,Z7589,Z864⟩,⟨Z1623,(R Z5626 u96 96),Z1623,Z1623⟩,⟨Z2656,Z6328,Z2656,Z2656⟩,⟨Z3708,(R (R Z6881 u68 68) u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,Z6919,(R u1 Z17 1)⟩,⟨(R u20 Z919 20),(R (R Z4990 u96 96) u127 127),Z7620,(R u20 Z919 20)⟩,⟨Z1726,(R (R Z5652 u96 96) u127 127),Z1726,Z1726⟩,⟨(R u20 Z2682 20),Z6378,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z290,(R Z4204 u96 96),Z7060,Z290⟩,⟨Z1104,Z5287,(R Z7801 u116 116),Z1104⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5831 u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6568,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z485,(R Z4431 u96 96),(R (R Z7270 u75 75) u116 116),Z485⟩,⟨(R u121 Z1268 121),Z5423,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z6038,Z2213,Z2213⟩,⟨Z3325,(R Z6738 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),(R Z4646 u127 127),(R Z7477 u116 116),(R u7 Z710 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5564,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6218 u75 75),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3550,(R Z6817 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,Z6940,(R u65 Z33 65)⟩,⟨(R u20 Z973 20),(R Z5050 u127 127),Z7689,(R u20 Z973 20)⟩,⟨Z1767,(R Z5696 u100 100),Z1767,Z1767⟩,⟨(R u126 Z2818 126),Z6424,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4271,Z7092,(R u71 Z319 71)⟩,⟨Z1124,Z5319,(R Z7838 u116 116),Z1124⟩,⟨(R u7 Z1990 7),(R (R Z5865 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z6618,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4466 u96 96) u127 127),Z7303,(R u76 (R Z598 u68 68) 76)⟩,⟨Z1322,(R Z5441 u96 96),Z1322,Z1322⟩,⟨Z2256,Z6078,Z2256,Z2256⟩,⟨Z3382,(R (R Z6755 u68 68) u75 75),Z3382,Z3382⟩⟩,⟨⟨Z758,(R Z4715 u117 117),(R Z7520 u116 116),Z758⟩,⟨(R u126 Z1544 126),(R (R (R Z5594 u96 96) u100 100) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),Z6256,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z6840 u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,Z6968,(R u65 Z69 65)⟩,⟨(R u20 Z989 20),(R Z5221 u127 127),Z7734,(R u20 Z989 20)⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨Z2858,Z6468,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z362 71),Z4340,Z7154,(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5350 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z5970 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6666 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z647,Z4534,Z7363,Z647⟩,⟨Z1363,(R Z5504 u117 117),Z1363,Z1363⟩,⟨(R (R Z2318 u46 46) u61 61),Z6118,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,(R Z6776 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z825 1),Z4929,(R Z7566 u116 116),(R u1 Z825 1)⟩,⟨Z1590,(R Z5612 u96 96),Z1590,Z1590⟩,⟨(R Z2612 u116 116),Z6300,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,(R Z6860 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4076 u100 100),Z7009,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R Z5246 u96 96) u127 127),(R Z7764 u116 116),Z1070⟩,⟨Z1885,(R Z5784 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6520,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,Z4392,(R Z7211 u75 75),Z440⟩,⟨(R u20 Z1200 20),Z5395,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2171,(R Z6002 u68 68),Z2171,Z2171⟩,⟨Z3231,(R Z6716 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z683,(R Z4587 u127 127),Z7417,Z683⟩,⟨(R u20 Z1396 20),(R Z5523 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6174 u75 75),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3505,(R Z6796 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u20 Z879 20),(R Z4966 u96 96),Z7594,(R u20 Z879 20)⟩,⟨(R u1 Z1663 1),(R Z5630 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),(R Z6344 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3715,Z6886,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,Z6923,(R u65 Z21 65)⟩,⟨Z932,(R (R Z5001 u100 100) u127 127),(R Z7628 u116 116),Z932⟩,⟨Z1746,(R Z5666 u100 100),Z1746,Z1746⟩,⟨(R u20 Z2686 20),(R Z6394 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z296,Z4232,(R Z7066 u116 116),Z296⟩,⟨Z1108,Z5298,(R Z7815 u116 116),Z1108⟩,⟨(R u104 Z1954 104),(R Z5837 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6586,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4440 u96 96),(R Z7279 u75 75),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),Z5428,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6046,Z2226,Z2226⟩,⟨Z3339,(R Z6742 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),(R Z4679 u117 117),Z7494,(R u7 Z719 7)⟩,⟨Z1476,(R Z5580 u127 127),Z1476,Z1476⟩,⟨(R u112 (R u104 Z2489 104) 112),(R (R Z6228 u75 75) u116 116),(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3568,(R Z6823 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z6949,(R u1 Z37 1)⟩,⟨(R u20 Z977 20),(R Z5055 u127 127),Z7701,(R u20 Z977 20)⟩,⟨Z1787,(R (R Z5703 u100 100) u117 117),Z1787,Z1787⟩,⟨Z2827,Z6436,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z325 71),Z4291,(R Z7105 u116 116),(R u71 Z325 71)⟩,⟨Z1128,(R Z5327 u96 96),Z7850,Z1128⟩,⟨(R u7 Z1996 7),(R Z5869 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),Z6628,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,(R Z4484 u100 100),Z7322,Z609⟩,⟨Z1331,Z5462,Z1331,Z1331⟩,⟨Z2271,Z6092,Z2271,Z2271⟩,⟨Z3388,(R (R Z6760 u68 68) u75 75),Z3388,Z3388⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4720 u117 117) u127 127),Z7535,(R Z782 u48 48)⟩,⟨Z1553,(R Z5598 u96 96),Z1553,Z1553⟩,⟨Z2576,Z6266,Z2576,Z2576⟩,⟨Z3620,(R Z6845 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,Z6978,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5231 u117 117),Z7744,Z1023⟩,⟨Z1832,(R (R Z5749 u117 117) u127 127),Z1832,Z1832⟩,⟨(R (R Z2876 u103 103) u127 127),Z6484,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4364,Z7167,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1167 71),(R Z5361 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),(R Z5978 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3198 126),(R Z6694 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,Z4548,Z7379,Z652⟩,⟨Z1369,(R (R Z5509 u96 96) u100 100),Z1369,Z1369⟩,⟨Z2325,Z6128,Z2325,Z2325⟩,⟨Z3451,(R Z6781 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z845 65),(R Z4936 u127 127),Z7575,(R u65 Z845 65)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5616 u96 96) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2623,Z6310,Z2623,Z2623⟩,⟨Z3670,(R Z6866 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4099,(R Z7020 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5252 u100 100),Z7772,(R Z1075 u117 117)⟩,⟨Z1895,(R Z5792 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2950 121),Z6532,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4406 u117 117),(R Z7221 u75 75),(R u76 Z467 76)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5410,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2183,(R Z6014 u68 68),Z2183,Z2183⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6722 u68 68),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z692,Z4604,Z7430,Z692⟩,⟨(R u20 Z1403 20),(R Z5530 u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 Z2394 126),(R Z6182 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,(R Z6800 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z899,Z4976,Z7599,Z899⟩,⟨(R u65 Z1692 65),(R Z5640 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6352,Z2665,Z2665⟩,⟨Z3732,Z6890,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z6895,(R u1 Z6 1)⟩,⟨(R Z911 u84 84),(R Z4982 u96 96),Z7609,(R Z911 u84 84)⟩,⟨(R u65 Z1701 65),(R Z5645 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2673 20),Z6364,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z268,Z4110,(R Z7032 u116 116),Z268⟩,⟨Z1088,(R Z5267 u127 127),(R Z7785 u116 116),Z1088⟩,⟨(R Z1922 u117 117),(R (R Z5813 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),Z6544,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4419 u127 127),(R Z7253 u75 75),(R u76 Z477 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5416 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2189,(R (R Z6024 u68 68) u116 116),Z2189,Z2189⟩,⟨Z3318,(R Z6728 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z700,(R Z4620 u127 127),Z7457,Z700⟩,⟨(R u76 Z1423 76),(R Z5541 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2423 u48 48),(R Z6196 u75 75),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3525,(R Z6808 u68 68),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3792,Z6931,(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z5027,(R Z7650 u116 116),(R Z964 u84 84)⟩,⟨(R Z1759 u100 100),(R (R Z5679 u100 100) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6408,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4248,Z7074,(R u7 Z305 7)⟩,⟨Z1114,(R Z5308 u117 117),Z7822,Z1114⟩,⟨(R u104 Z1962 104),(R Z5857 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3021 57),Z6600,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4452 u96 96),Z7293,(R u76 Z585 76)⟩,⟨Z1288,(R Z5433 u96 96),Z1288,Z1288⟩,⟨(R Z2239 u75 75),Z6060,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3355,(R (R Z6748 u68 68) u75 75),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),(R Z4696 u117 117),Z7504,(R u71 Z733 71)⟩,⟨Z1496,(R Z5586 u127 127),Z1496,Z1496⟩,⟨Z2507,Z6238,Z2507,Z2507⟩,⟨Z3579,(R Z6830 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z6956,(R u1 Z42 1)⟩,⟨(R u20 Z982 20),Z5198,Z7714,(R u20 Z982 20)⟩,⟨Z1805,Z5715,Z1805,Z1805⟩,⟨Z2837,Z6446,Z2837,Z2837⟩⟩,⟨⟨Z334,Z4303,Z7137,Z334⟩,⟨(R u7 Z1139 7),(R Z5342 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z5956 u68 68),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u64 Z3088 64),(R Z6646 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z625,(R Z4508 u100 100),Z7329,Z625⟩,⟨Z1340,Z5483,Z1340,Z1340⟩,⟨(R u112 Z2280 112),(R Z6102 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3422,(R Z6768 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u112 (R u76 Z797 76) 112),(R Z4727 u127 127),Z7543,(R u112 (R u76 Z797 76) 112)⟩,⟨Z1560,(R (R Z5604 u96 96) u117 117),Z1560,Z1560⟩,⟨(R (R Z2586 u54 54) u58 58),Z6284,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3647,(R Z6852 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3966,Z6995,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z5238 u96 96),Z7751,Z1044⟩,⟨(R Z1843 u40 40),(R Z5760 u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u104 Z2907 104),Z6500,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4375 u100 100),(R Z7184 u75 75),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5376,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z5988 u68 68),Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z6704 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4566,(R Z7393 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨Z1389,(R Z5515 u96 96),Z1389,Z1389⟩,⟨Z2344,Z6146,Z2344,Z2344⟩,⟨Z3469,(R Z6787 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),(R Z4951 u127 127),Z7584,(R u65 Z854 65)⟩,⟨Z1614,(R Z5622 u96 96),Z1614,Z1614⟩,⟨Z2651,Z6320,Z2651,Z2651⟩,⟨Z3677,(R (R Z6872 u68 68) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z6913 u75 75),(R u1 Z14 1)⟩,⟨Z915,(R (R Z4987 u96 96) u117 117),Z7615,Z915⟩,⟨Z1714,(R (R (R Z5649 u96 96) u117 117) u127 127),Z1714,Z1714⟩,⟨(R u20 Z2679 20),Z6372,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z272,(R Z4119 u127 127),Z7055,Z272⟩,⟨(R (R Z1101 u30 30) u54 54),Z5282,Z7797,(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5828 u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6560,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4424 u96 96) u100 100),(R Z7261 u75 75),(R u76 Z481 76)⟩,⟨(R u57 Z1244 57),Z5420,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6032,Z2198,Z2198⟩,⟨Z3322,(R Z6733 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z704,(R Z4636 u117 117),Z7470,Z704⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5558 u127 127),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u112 Z2428 112),(R Z6204 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,(R Z6812 u68 68),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,Z6937,(R u65 Z30 65)⟩,⟨Z969,Z5045,(R Z7676 u116 116),Z969⟩,⟨Z1763,(R Z5693 u100 100),Z1763,Z1763⟩,⟨(R u126 Z2813 126),Z6416,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4263 u96 96),Z7086,(R u7 Z316 7)⟩,⟨Z1119,(R Z5312 u127 127),Z7831,Z1119⟩,⟨Z1968,(R Z5861 u127 127),Z1968,Z1968⟩,⟨(R u57 Z3031 57),Z6608,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 (R (R Z594 u68 68) u75 75) 76),(R Z4462 u96 96),Z7299,(R u76 (R (R Z594 u68 68) u75 75) 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5438 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2244,Z6070,Z2244,Z2244⟩,⟨Z3375,(R (R Z6752 u68 68) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R Z4707 u127 127),Z7515,(R u71 Z746 71)⟩,⟨(R u126 Z1533 126),(R (R Z5590 u96 96) u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2535 121),Z6248,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z6835 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,Z6964,(R u65 Z66 65)⟩,⟨(R u20 Z986 20),Z5208,Z7727,(R u20 Z986 20)⟩,⟨(R Z1817 u103 103),Z5730,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2848,Z6460,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z339 7),(R Z4318 u96 96),Z7148,(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5347 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R (R Z5964 u68 68) u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6660,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z641,Z4514,Z7358,Z641⟩,⟨Z1349,(R Z5498 u127 127),Z1349,Z1349⟩,⟨Z2295,Z6112,Z2295,Z2295⟩,⟨Z3428,(R Z6772 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R Z4732 u127 127),(R Z7555 u116 116),(R u1 Z814 1)⟩,⟨Z1577,(R Z5608 u96 96),Z1577,Z1577⟩,⟨(R Z2608 u116 116),Z6294,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3656,(R Z6856 u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4068,Z7003,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1050,(R (R Z5243 u96 96) u117 117),Z7756,Z1050⟩,⟨Z1876,(R Z5778 u127 127),Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z6508,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4384,(R Z7202 u75 75),(R u65 Z430 65)⟩,⟨(R u20 Z1195 20),Z5384,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5996 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3219 64),(R Z6713 u68 68),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z679,Z4582,Z7413,Z679⟩,⟨(R Z1393 u75 75),(R Z5519 u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2380 126),(R Z6164 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,(R Z6793 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u20 Z868 20),(R Z4962 u117 117),Z7590,(R u20 Z868 20)⟩,⟨(R u64 Z1625 64),(R Z5627 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2658,Z6338,Z2658,Z2658⟩,⟨Z3710,(R (R Z6883 u68 68) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,Z6920,(R u1 Z18 1)⟩,⟨(R u20 Z922 20),(R Z4994 u100 100),(R Z7621 u116 116),(R u20 Z922 20)⟩,⟨Z1729,(R (R Z5659 u100 100) u117 117),Z1729,Z1729⟩,⟨Z2683,Z6380,Z2683,Z2683⟩⟩,⟨⟨Z293,Z4211,Z7061,Z293⟩,⟨Z1105,(R Z5288 u117 117),(R Z7806 u116 116),Z1105⟩,⟨(R u104 Z1951 104),(R Z5833 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2963 121),Z6572,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z486,(R Z4434 u96 96),(R Z7272 u75 75),Z486⟩,⟨(R u121 Z1270 121),Z5425,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z6040,Z2217,Z2217⟩,⟨Z3326,(R Z6739 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R Z4647 u127 127),(R Z7484 u116 116),(R u7 Z713 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5565 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z6222 u75 75),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3563,(R Z6818 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z6942,(R u65 Z34 65)⟩,⟨(R u20 Z974 20),(R Z5052 u117 117),Z7690,(R u20 Z974 20)⟩,⟨Z1770,(R (R Z5697 u100 100) u127 127),Z1770,Z1770⟩,⟨(R Z2821 u117 117),Z6426,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4272,Z7096,(R u71 Z320 71)⟩,⟨Z1125,Z5321,Z7839,Z1125⟩,⟨(R u7 Z1992 7),Z5866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6620,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R (R Z4467 u96 96) u127 127),Z7313,Z599⟩,⟨Z1325,(R (R Z5442 u96 96) u127 127),Z1325,Z1325⟩,⟨(R (R Z2264 u12 12) u48 48),Z6080,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3384,(R (R Z6756 u68 68) u75 75),Z3384,Z3384⟩⟩,⟨⟨Z772,(R Z4716 u117 117),Z7523,Z772⟩,⟨(R u126 Z1545 126),(R (R Z5595 u96 96) u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),Z6260,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z6841 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z6969 u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z990 20),(R Z5222 u96 96),Z7737,(R u20 Z990 20)⟩,⟨Z1826,(R Z5742 u127 127),Z1826,Z1826⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6470,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4348,Z7155,(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5351 u96 96) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5972 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z649,(R Z4539 u117 117),Z7366,Z649⟩,⟨Z1365,(R (R Z5505 u117 117) u127 127),Z1365,Z1365⟩,⟨(R (R Z2319 u46 46) u61 61),Z6120,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,(R (R Z6777 u68 68) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z827 1),Z4931,Z7568,(R u1 Z827 1)⟩,⟨Z1591,(R (R Z5613 u96 96) u117 117),Z1591,Z1591⟩,⟨Z2613,Z6302,Z2613,Z2613⟩,⟨Z3665,(R (R Z6861 u68 68) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4078,Z7013,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5247 u100 100),(R Z7766 u116 116),(R Z1072 u117 117)⟩,⟨Z1888,(R (R Z5785 u117 117) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2947 57),Z6524,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,Z4399,(R Z7216 u75 75),Z459⟩,⟨Z1206,(R Z5396 u127 127),Z1206,Z1206⟩,⟨Z2173,(R Z6004 u68 68),Z2173,Z2173⟩,⟨(R Z3237 u61 61),(R Z6718 u68 68),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z684,(R Z4588 u127 127),Z7419,Z684⟩,⟨Z1398,(R Z5524 u100 100),Z1398,Z1398⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6176 u75 75),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3509,(R Z6797 u68 68),Z3509,Z3509⟩⟩,⟨⟨Z882,(R Z4967 u100 100),(R Z7595 u116 116),Z882⟩,⟨(R u1 Z1666 1),(R (R Z5631 u96 96) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u116 116),Z6346,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3716,Z6887,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,Z6924,(R u65 Z22 65)⟩,⟨Z943,Z5010,(R Z7630 u116 116),Z943⟩,⟨Z1755,(R (R Z5668 u100 100) u117 117),Z1755,Z1755⟩,⟨Z2735,(R Z6396 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z297,Z4234,Z7068,Z297⟩,⟨Z1109,Z5301,(R Z7817 u116 116),Z1109⟩,⟨Z1956,(R Z5853 u117 117),Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6588,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4447 u96 96),(R (R Z7281 u75 75) u116 116),(R Z517 u12 12)⟩,⟨(R u121 Z1277 121),Z5429,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,Z6048,Z2232,Z2232⟩,⟨Z3341,(R Z6744 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),Z4683,Z7495,(R u7 Z720 7)⟩,⟨Z1479,(R Z5581 u117 117),Z1479,Z1479⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6230 u75 75),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3569,(R Z6825 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,Z6950,(R u1 Z38 1)⟩,⟨(R u20 Z978 20),(R Z5056 u127 127),(R Z7703 u116 116),(R u20 Z978 20)⟩,⟨Z1788,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1788,Z1788⟩,⟨Z2828,Z6438,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),Z4292,(R Z7126 u116 116),(R u71 Z327 71)⟩,⟨Z1129,Z5338,(R Z7851 u116 116),Z1129⟩,⟨(R u7 Z1997 7),(R (R Z5870 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6632,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,(R Z4490 u100 100),Z7323,Z618⟩,⟨Z1336,(R Z5463 u127 127),Z1336,Z1336⟩,⟨(R u76 Z2272 76),(R Z6094 u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3390,(R (R Z6761 u68 68) u75 75),Z3390,Z3390⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4722,(R Z7537 u116 116),(R (R Z783 u12 12) u48 48)⟩,⟨Z1554,(R Z5599 u96 96),Z1554,Z1554⟩,⟨(R (R Z2581 u54 54) u58 58),Z6268,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3632,(R (R Z6846 u68 68) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,Z6985,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,(R Z5234 u127 127),Z7745,Z1025⟩,⟨Z1833,Z5750,Z1833,Z1833⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6486 u116 116),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4367 u127 127),(R Z7168 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1169 71),(R (R Z5362 u100 100) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z5980 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3199 126),(R Z6696 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z653,(R Z4551 u127 127),(R Z7381 u116 116),Z653⟩,⟨Z1372,(R Z5510 u96 96),Z1372,Z1372⟩,⟨Z2330,Z6134,Z2330,Z2330⟩,⟨Z3454,(R Z6782 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z847 65),(R Z4939 u96 96),Z7578,(R u65 Z847 65)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5617 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2632,Z6312,Z2632,Z2632⟩,⟨Z3671,(R (R Z6867 u68 68) u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z247,Z4102,Z7023,Z247⟩,⟨Z1076,(R Z5256 u100 100),Z7778,Z1076⟩,⟨Z1897,Z5794,Z1897,Z1897⟩,⟨(R u121 Z2951 121),Z6534,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4408 u117 117),(R Z7234 u75 75),(R u76 Z469 76)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5411 u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2185,(R Z6016 u68 68),Z2185,Z2185⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6723 u68 68),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z693,Z4610,Z7440,Z693⟩,⟨(R u20 Z1405 20),(R (R Z5531 u100 100) u127 127),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2401,(R Z6184 u75 75),Z2401,Z2401⟩,⟨Z3519,(R Z6802 u68 68),Z3519,Z3519⟩⟩,⟨⟨Z907,(R Z4978 u127 127),Z7602,Z907⟩,⟨(R u65 Z1694 65),(R Z5641 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z6354,Z2667,Z2667⟩,⟨Z3733,Z6891,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,Z6898,(R u1 Z7 1)⟩,⟨(R Z912 u84 84),(R Z4983 u96 96),(R Z7610 u116 116),(R Z912 u84 84)⟩,⟨(R u65 Z1703 65),(R (R Z5646 u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2675 20),Z6366,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z269,Z4111,Z7033,Z269⟩,⟨(R Z1097 u30 30),Z5268,Z7791,(R Z1097 u30 30)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5815 u127 127),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2956 121),Z6546,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4420 u127 127),(R Z7254 u75 75),(R u76 Z478 76)⟩,⟨Z1235,(R Z5417 u127 127),Z1235,Z1235⟩,⟨Z2193,(R Z6026 u68 68),Z2193,Z2193⟩,⟨Z3319,(R (R Z6729 u68 68) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z701,Z4630,(R Z7459 u116 116),Z701⟩,⟨Z1424,Z5542,Z1424,Z1424⟩,⟨(R Z2425 u48 48),(R Z6198 u75 75),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3527,(R Z6809 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,Z6932,(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z5028 u127 127),Z7656,(R Z966 u84 84)⟩,⟨(R Z1760 u100 100),(R (R Z5683 u100 100) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2745 u61 61),Z6410,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4251 u127 127),Z7075,(R u7 Z306 7)⟩,⟨Z1115,(R (R Z5309 u117 117) u127 127),Z7827,Z1115⟩,⟨(R u104 Z1963 104),(R Z5858 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3022 57),Z6602,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4455 u96 96) u117 117),Z7294,(R u76 Z588 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5434 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2240 u75 75),Z6062,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3359,(R (R Z6749 u68 68) u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z739 71),Z4700,Z7506,(R u71 Z739 71)⟩,⟨Z1497,(R (R Z5587 u96 96) u100 100),Z1497,Z1497⟩,⟨(R u57 Z2509 57),Z6240,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z6831 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,Z6960,(R u1 Z43 1)⟩,⟨(R u20 Z983 20),Z5199,(R Z7716 u116 116),(R u20 Z983 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5716 u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2839,Z6448,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z335 7),Z4308,Z7138,(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z5343 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5958 u68 68),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u64 Z3090 64),(R Z6648 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z626,(R (R Z4510 u100 100) u127 127),Z7337,Z626⟩,⟨Z1341,(R Z5484 u117 117),Z1341,Z1341⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z6104 u75 75),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3424,(R Z6769 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u112 Z799 112),(R Z4728 u127 127),(R Z7544 u116 116),(R u112 Z799 112)⟩,⟨Z1566,(R Z5605 u96 96),Z1566,Z1566⟩,⟨Z2596,(R Z6286 u116 116),Z2596,Z2596⟩,⟨Z3649,(R Z6853 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4059,Z6998,(R u20 Z160 20)⟩,⟨Z1046,(R Z5239 u96 96),(R Z7752 u116 116),Z1046⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨(R u104 Z2914 104),Z6502,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4376 u100 100),(R Z7185 u75 75),(R u65 Z418 65)⟩,⟨Z1182,(R Z5378 u117 117),Z1182,Z1182⟩,⟨Z2151,(R Z5990 u68 68),Z2151,Z2151⟩,⟨(R u126 Z3208 126),Z6708,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4567,Z7407,(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1390 u75 75),(R Z5516 u96 96),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3470,(R Z6789 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z856 65),Z4952,(R Z7586 u116 116),(R u65 Z856 65)⟩,⟨(R u64 Z1615 64),(R Z5623 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2652,Z6324,Z2652,Z2652⟩,⟨Z3679,(R Z6878 u68 68),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R (R Z6915 u75 75) u116 116),(R u1 Z15 1)⟩,⟨(R Z916 u84 84),(R Z4988 u96 96),(R Z7616 u116 116),(R Z916 u84 84)⟩,⟨Z1723,(R Z5650 u96 96),Z1723,Z1723⟩,⟨Z2680,Z6374,Z2680,Z2680⟩⟩,⟨⟨Z287,Z4191,Z7058,Z287⟩,⟨(R (R Z1102 u30 30) u54 54),Z5283,Z7799,(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5829,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R Z6562 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4428 u96 96),(R Z7262 u75 75),(R u76 Z482 76)⟩,⟨(R u57 Z1248 57),Z5421,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z6034 u75 75),Z2207,Z2207⟩,⟨Z3323,(R Z6735 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z705,Z4639,(R Z7472 u116 116),Z705⟩,⟨Z1447,Z5561,Z1447,Z1447⟩,⟨(R u112 Z2431 112),(R Z6208 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3534,(R Z6814 u68 68),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,Z6938,(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R Z5046 u127 127),Z7682,(R u20 Z971 20)⟩,⟨(R Z1764 u100 100),(R (R Z5694 u100 100) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2815 126),Z6420,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4264 u96 96),Z7087,(R u7 Z317 7)⟩,⟨Z1121,(R Z5314 u96 96),(R Z7832 u116 116),Z1121⟩,⟨Z1969,(R Z5862 u127 127),Z1969,Z1969⟩,⟨(R u57 Z3032 57),Z6614,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 (R (R Z596 u68 68) u75 75) 76),(R Z4463 u96 96),Z7300,(R u76 (R (R Z596 u68 68) u75 75) 76)⟩,⟨Z1316,(R (R Z5439 u96 96) u117 117),Z1316,Z1316⟩,⟨Z2245,Z6074,Z2245,Z2245⟩,⟨Z3376,(R (R Z6753 u68 68) u75 75),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),(R Z4708 u127 127),Z7516,(R u71 Z751 71)⟩,⟨(R u126 Z1535 126),(R (R Z5592 u96 96) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2541 121),Z6252,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,(R (R Z6837 u68 68) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,Z6965,(R u65 Z67 65)⟩,⟨(R u20 Z987 20),(R Z5209 u96 96),(R Z7728 u116 116),(R u20 Z987 20)⟩,⟨Z1820,(R Z5731 u127 127),Z1820,Z1820⟩,⟨Z2849,Z6462,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z340 7),(R Z4319 u96 96),Z7149,(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z5348 u96 96) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z5966 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3120 u128 128),Z6662,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z644,Z4530,Z7359,Z644⟩,⟨Z1355,Z5501,Z1355,Z1355⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3430,(R Z6773 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),Z4923,Z7561,(R u1 Z817 1)⟩,⟨Z1578,(R Z5609 u96 96),Z1578,Z1578⟩,⟨(R Z2610 u116 116),Z6296,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3658,(R Z6857 u68 68),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4071 u96 96),Z7005,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z5244 u96 96),(R Z7757 u116 116),Z1051⟩,⟨Z1877,Z5781,Z1877,Z1877⟩,⟨(R u57 Z2941 57),Z6512,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4386,(R Z7204 u75 75),(R u65 Z431 65)⟩,⟨Z1197,Z5388,Z1197,Z1197⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5998 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3220 64),(R (R Z6714 u68 68) u75 75),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z680,Z4584,Z7414,Z680⟩,⟨Z1394,(R (R Z5520 u96 96) u127 127),Z1394,Z1394⟩,⟨(R u126 Z2384 126),Z6168,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,(R Z6794 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u20 Z875 20),Z4964,Z7591,(R u20 Z875 20)⟩,⟨(R u64 Z1626 64),(R (R Z5628 u96 96) u117 117),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2659,Z6340,Z2659,Z2659⟩,⟨Z3712,(R Z6884 u75 75),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,Z6921,(R u65 Z19 65)⟩,⟨(R u20 Z926 20),(R Z4996 u100 100),Z7622,(R u20 Z926 20)⟩,⟨Z1735,(R Z5661 u100 100),Z1735,Z1735⟩,⟨(R u20 Z2684 20),Z6390,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z294,Z4218,Z7062,Z294⟩,⟨Z1106,Z5290,Z7812,Z1106⟩,⟨(R u104 Z1952 104),(R (R Z5834 u117 117) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2964 121),Z6576,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z491,(R Z4435 u96 96),(R Z7274 u75 75),Z491⟩,⟨(R u121 Z1271 121),Z5426,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6042,Z2220,Z2220⟩,⟨Z3328,(R Z6740 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),(R Z4648 u127 127),Z7490,(R u7 Z714 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5576 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6224 u75 75),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3564,(R Z6820 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3824,Z6947,Z35⟩,⟨(R u20 Z975 20),(R (R Z5053 u117 117) u127 127),Z7693,(R u20 Z975 20)⟩,⟨Z1771,(R Z5700 u100 100),Z1771,Z1771⟩,⟨Z2825,Z6428,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4278,Z7100,(R u71 Z321 71)⟩,⟨Z1126,Z5325,(R Z7842 u116 116),Z1126⟩,⟨(R u7 Z1993 7),(R Z5867 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R Z6622 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z605,(R (R Z4468 u96 96) u127 127),Z7316,Z605⟩,⟨Z1326,(R Z5452 u100 100),Z1326,Z1326⟩,⟨(R (R Z2267 u12 12) u48 48),Z6086,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3385,(R (R Z6757 u68 68) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4718 u117 117) u127 127),Z7524,(R Z779 u12 12)⟩,⟨(R u126 Z1546 126),(R (R Z5596 u96 96) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z6262,Z2560,Z2560⟩,⟨Z3611,(R Z6842 u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z6974,(R u65 Z71 65)⟩,⟨(R u20 Z992 20),(R Z5223 u100 100),(R Z7739 u116 116),(R u20 Z992 20)⟩,⟨Z1827,(R Z5746 u127 127),Z1827,Z1827⟩,⟨(R (R Z2874 u103 103) u117 117),Z6472,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4352,(R Z7156 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5353 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z5974 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6670,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z650,Z4543,Z7367,Z650⟩,⟨Z1367,(R Z5507 u127 127),Z1367,Z1367⟩,⟨(R (R Z2320 u46 46) u61 61),Z6122,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,(R Z6779 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),Z4934,Z7569,(R u65 Z840 65)⟩,⟨(R Z1600 u96 96),(R Z5614 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2619,Z6304,Z2619,Z2619⟩,⟨Z3666,(R Z6863 u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4082,(R Z7014 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5248 u100 100),(R Z7768 u116 116),(R Z1073 u117 117)⟩,⟨Z1893,(R Z5787 u127 127),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6526 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z461 u12 12),Z4400,(R Z7217 u75 75),(R Z461 u12 12)⟩,⟨Z1212,Z5406,Z1212,Z1212⟩,⟨Z2177,(R Z6006 u68 68),Z2177,Z2177⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6719 u68 68),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z686,Z4590,(R Z7421 u116 116),Z686⟩,⟨(R u20 Z1399 20),(R (R Z5528 u100 100) u117 117),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u126 Z2391 126),(R Z6178 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3512,(R Z6798 u68 68),Z3512,Z3512⟩⟩,⟨⟨Z895,Z4971,Z7596,Z895⟩,⟨(R u1 Z1672 1),(R Z5638 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),Z6348,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3719,Z6888,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,Z6925,(R u65 Z23 65)⟩,⟨Z954,(R Z5011 u127 127),Z7631,Z954⟩,⟨Z1756,(R Z5670 u100 100),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6398,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4236,Z7069,Z298⟩,⟨Z1110,(R Z5302 u127 127),Z7819,Z1110⟩,⟨Z1957,Z5854,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6592,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4448 u96 96),(R Z7287 u75 75),(R Z518 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5430 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z6052,Z2236,Z2236⟩,⟨Z3351,(R Z6745 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),Z4688,Z7497,(R u7 Z722 7)⟩,⟨Z1481,(R Z5582 u117 117),Z1481,Z1481⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6232 u75 75),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3570,(R Z6826 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,Z6951,(R u1 Z39 1)⟩,⟨(R u20 Z979 20),Z5193,Z7705,(R u20 Z979 20)⟩,⟨Z1789,(R Z5705 u100 100),Z1789,Z1789⟩,⟨Z2830,Z6440,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z328 71),Z4296,Z7130,(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5339 u127 127),(R Z7852 u116 116),(R u7 Z1132 7)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R (R Z5871 u117 117) u127 127),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u121 Z3060 121),Z6638,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,(R Z4496 u100 100),Z7325,Z620⟩,⟨Z1337,(R Z5472 u127 127),Z1337,Z1337⟩,⟨(R u112 Z2274 112),(R Z6096 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3412,(R (R (R Z6762 u68 68) u75 75) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z785 76),Z4723,Z7539,(R u76 Z785 76)⟩,⟨Z1555,(R Z5600 u96 96),Z1555,Z1555⟩,⟨(R (R Z2582 u54 54) u58 58),Z6272,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3642,(R Z6848 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3931,Z6986,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z5235 u96 96) u100 100),(R Z7746 u116 116),Z1032⟩,⟨Z1834,(R Z5751 u127 127),Z1834,Z1834⟩,⟨Z2878,(R Z6488 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4369 u96 96),(R Z7170 u116 116),Z387⟩,⟨(R u71 Z1171 71),Z5363,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z5982 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6698,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z654,Z4554,Z7384,Z654⟩,⟨Z1376,(R Z5511 u96 96),Z1376,Z1376⟩,⟨Z2334,Z6136,Z2334,Z2334⟩,⟨Z3455,(R Z6784 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z849 65),Z4942,Z7579,(R u65 Z849 65)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5619 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2635,Z6314,Z2635,Z2635⟩,⟨Z3672,(R Z6868 u68 68),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z261,Z4104,Z7024,Z261⟩,⟨Z1077,(R (R Z5257 u100 100) u127 127),Z7779,Z1077⟩,⟨(R Z1919 u103 103),(R Z5795 u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2952 121),Z6536,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4411,(R Z7240 u75 75),(R u76 Z470 76)⟩,⟨(R Z1231 u84 84),(R Z5413 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2186,(R Z6018 u68 68),Z2186,Z2186⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6724 u68 68),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z695,Z4614,(R Z7442 u116 116),Z695⟩,⟨Z1407,Z5534,Z1407,Z1407⟩,⟨Z2413,(R Z6188 u75 75),Z2413,Z2413⟩,⟨Z3521,(R (R Z6804 u68 68) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z908,(R (R Z4979 u96 96) u100 100),(R Z7603 u116 116),Z908⟩,⟨(R u65 Z1695 65),(R (R Z5642 u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z6356,Z2668,Z2668⟩,⟨Z3735,Z6892,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40415 ok40415)
