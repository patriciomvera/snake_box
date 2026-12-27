import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s32695 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828891312324652) (lf 12348883012) (lf 90117)) (node (lf 999887088878043286) (lf 100066027552796) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127007083520195) (lf 954873077803057216) (lf 127007083520195) (lf 127007083520195)) (node (lf 1925227) (lf 972854491232108556) (lf 1925227) (lf 1925227))) (node (node (lf 900799099506311300) (lf 1035930178205564986) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15503581351) (lf 9150404810258172526636) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 8634031101774372962380) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 15436177510) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 1116991671687970868) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 6272523563778688778248) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326231) (lf 7969741125347505913888) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 102258876825624) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669479) (lf 7822338321638029361206) (lf 135802102669479) (lf 135802102669479)) (node (lf 51682952740896) (lf 8781541966586139164680) (lf 51682952740896) (lf 51682952740896)) (node (lf 85771235328024) (lf 972878685722574886) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1335429) (lf 918833289358835764) (lf 118759604682840) (lf 1335429)) (node (lf 10805805200) (lf 1035913683047809052) (lf 10805805200) (lf 10805805200)) (node (lf 57730333745223) (lf 1117009263874179136) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856929895) (lf 7305604288900155785236) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017453136196747268) (lf 125351036977163) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101166882275492) (lf 112161729380396) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449747535) (lf 126458065109076) (lf 7449747535) (lf 7449747535)) (node (lf 8121139304) (lf 999900282413105174) (lf 8121139304) (lf 8121139304))) (node (node (lf 1812127763) (lf 1117012563415990362) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 8043735278220454035508) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973385241) (lf 6125012661583527231496) (lf 5973385241) (lf 5973385241)) (node (lf 3227943) (lf 891800691847757856) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 1026930672914726936) (lf 102815008792731) (lf 102815008792731)) (node (lf 32439015923739) (lf 131953610063926) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772442819) (lf 7674512144379207122956) (lf 15772442819) (lf 15772442819)) (node (lf 1105944) (lf 972868785957175334) (lf 1105944) (lf 1105944)))) (node (node (node (lf 2483101701) (lf 1116991672695062580) (lf 909835983359918150) (lf 2483101701)) (node (lf 1351717) (lf 9150539909450900865052) (lf 1351717) (lf 1351717)) (node (lf 119311039013001) (lf 1117021358502264896) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080995317913796814) (lf 7674611227969055965204) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 253969) (lf 981894679258415176) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 8486484153190006341676) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 125358956118106) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 7969714100451206758426) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 819740897712504856) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 9150566944242804670516) (lf 3691421747) (lf 3691421747)) (node (lf 51683154083914) (lf 747672309497905160) (lf 51683154083914) (lf 51683154083914)) (node (lf 3342661) (lf 8781623044573571514400) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 14630469656) (lf 15944730714125) (lf 15944730714125)) (node (lf 483383) (lf 918836583665762362) (lf 483383) (lf 483383)) (node (lf 61029942616135) (lf 6051252709085342334988) (lf 61029942616135) (lf 61029942616135)) (node (lf 810733704162213916) (lf 7453376411968333201450) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 188423) (lf 1080963975456096310) (lf 8781623070961850581072) (lf 188423)) (node (lf 12148056197) (lf 7527082324569524437036) (lf 12148056197) (lf 12148056197)) (node (lf 113813212455107) (lf 131954818023496) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175194289) (lf 5903651740395191353366) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695879) (lf 1026937272333533268) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 8855256909476329340980) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178546321) (lf 8855464095949909688410) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162383) (lf 972878684917268506) (lf 3162383) (lf 3162383))) (node (node (lf 954862087519248530) (lf 1116987273641295896) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 8486340043499488362550) (lf 1482805) (lf 1482805)) (node (lf 778319) (lf 936849886690279432) (lf 778319) (lf 778319)) (node (lf 3277145) (lf 101166076461092) (lf 3277145) (lf 3277145))) (node (node (lf 2214846491) (lf 774704902110019612) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 125356808634426) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720617126) (lf 7453250294686092181516) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1035913685531148316) (lf 1071957878195994672) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 155655) (lf 1053936880133685292) (lf 972886383511928902) (lf 155655)) (node (lf 2214830105) (lf 8855256896282189807644) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 954875276826345536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 60480320782378) (lf 8191264172823892541452) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 352267) (lf 1116994970222805003) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 918828887084367916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43985633099788) (lf 128656551526476) (lf 43985633099788) (lf 43985633099788)) (node (lf 8121147495) (lf 6494019608349008805910) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 16107266160) (lf 10805715081) (lf 10805715081)) (node (lf 385067) (lf 8486403092794760036404) (lf 385067) (lf 385067)) (node (lf 48384216547348) (lf 5682263782215928414216) (lf 48384216547348) (lf 48384216547348)) (node (lf 3277083) (lf 7453250305681208459296) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233365) (lf 112155286831128) (lf 48930482233365) (lf 48930482233365)) (node (lf 1107986675685277862) (lf 8633995060882726027318) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7181475939) (lf 8191327221019652587528) (lf 7181475939) (lf 7181475939)) (node (lf 100064618266648) (lf 936839987327434790) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1335431) (lf 12080734260) (lf 130854232637544) (lf 1335431)) (node (lf 2886000675) (lf 8412616103305648078876) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 15704342592) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856897071) (lf 6125039689778361270292) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112710479126669) (lf 128651921014848) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882259080) (lf 9150503889449974857772) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 8412697198885266473044) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 82470351962134) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 1080989262411497483) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 8855392017465150701620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901705) (lf 828750301493461000) (lf 8120901705) (lf 8120901705)) (node (lf 3244331) (lf 87967910101024) (lf 3244331) (lf 3244331))) (node (node (lf 120409073885339) (lf 954875276826345496) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550815898) (lf 8634058111277509328950) (lf 12550815898) (lf 12550815898)) (node (lf 57731139264549) (lf 6272568601973985820684) (lf 57731139264549) (lf 57731139264549)) (node (lf 125353654517784) (lf 828759099868315690) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 4630618117) (lf 100064618348598) (lf 936857581124190278) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 136349911810076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118760746303624) (lf 9150503904843137646664) (lf 118760746303624) (lf 118760746303624)) (node (lf 1080995317645164718) (lf 936849887495585812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647199) (lf 1026932874555457612) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 9150620983040286703660) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436448841) (lf 136354072559706) (lf 5436448841) (lf 5436448841)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 83418980732527781374738436) (lf 10469212184) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 9150611980239078457396) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 747672311913824264) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260743) (lf 828753601907441700) (lf 3260743) (lf 3260743))) (node (node (lf 15944663597068) (lf 16107044888) (lf 15944663597068) (lf 15944663597068)) (node (lf 4765294659) (lf 1053944574500143162) (lf 4765294659) (lf 4765294659)) (node (lf 4353927054535982596134) (lf 7453205258689818394636) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 85766202163211) (lf 8781559999676346351658) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 1237127) (lf 102263910039610) (lf 8781650096957661364312) (lf 1237127)) (node (lf 125906229502117) (lf 8412526040109193527340) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206375243971) (lf 8855464086054305038408) (lf 129206375243971) (lf 129206375243971)) (node (lf 974947) (lf 828750302432985110) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 1053958870097805396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26391299260428) (lf 8412553066105004310580) (lf 26391299260428) (lf 26391299260428)) (node (lf 1080978823360086160) (lf 9150621008329054142554) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293455) (lf 8781541976481743814682) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 1035926877187244056) (lf 1237015) (lf 1237015)) (node (lf 3557064724) (lf 918834384642506806) (lf 3557064724) (lf 3557064724)) (node (lf 122610177917086) (lf 1071957875511640072) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309929) (lf 6494019617145101828134) (lf 3309929) (lf 3309929))) (node (node (lf 2080595991) (lf 7527082315773431414812) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128261) (lf 8412697184591615311930) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273498697) (lf 828759097855049740) (lf 57731273498697) (lf 57731273498697)) (node (lf 1080949679992307723) (lf 8781541988576371720240) (lf 1080949679992307723) (lf 1080949679992307723))))) (node (node (node (node (lf 548875) (lf 1116987274916986924) (lf 936859785516154954) (lf 548875)) (node (lf 2214797329) (lf 8043618171436002656284) (lf 2214797329) (lf 2214797329)) (node (lf 1646665) (lf 1080976068271767616) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 5903633724897170210836) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1400971) (lf 112159514787904) (lf 1400971) (lf 1400971)) (node (lf 12416589991) (lf 1035922479140831276) (lf 12416589991) (lf 12416589991)) (node (lf 114362968260748) (lf 8634058123372137234508) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986798647) (lf 7453277321781414592534) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 1026940568519524363) (lf 14027071633) (lf 14027071633)) (node (lf 909359) (lf 7822338320538517733428) (lf 909359) (lf 909359)) (node (lf 14497259730) (lf 8191020976244990836744) (lf 14497259730) (lf 14497259730)) (node (lf 3211553) (lf 8781442900588476366880) (lf 3211553) (lf 3211553))) (node (node (lf 396334361072549896) (lf 125351036977176) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 1107986125593821334) (lf 8412670160794827784246) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7181459491) (lf 1071931485487693832) (lf 7181459491) (lf 7181459491)) (node (lf 9060220952) (lf 8191246172719034187814) (lf 9060220952) (lf 9060220952)))) (node (node (node (lf 1597579) (lf 1026919680415924276) (lf 972891874627551300) (lf 1597579)) (node (lf 12013838499) (lf 8633995046589074866204) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 1035947767908483136) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960495) (lf 7453205263087864905748) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835717) (lf 131950724382784) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831877675) (lf 8634031084182186917932) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 8855464092651374805076) (lf 14027448519) (lf 14027448519)) (node (lf 909407) (lf 7969930271034297679894) (lf 909407) (lf 909407))) (node (node (lf 12013756563) (lf 1117019160485757030) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 126455917625396) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762026697) (lf 8191075019440519381000) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244337) (lf 891800694129475616) (lf 3244337) (lf 3244337))) (node (node (lf 6862900449933387776138) (lf 1117004865827602456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362559543) (lf 8855464076158700388406) (lf 4362559543) (lf 4362559543)) (node (lf 55531914428452) (lf 5903651734897633214476) (lf 55531914428452) (lf 55531914428452)) (node (lf 131950724382744) (lf 8781442906086034505770) (lf 131950724382744) (lf 131950724382744)))) (node (node (node (lf 10000343173) (lf 954863185889493046) (lf 999907975907491910) (lf 10000343173)) (node (lf 12148056227) (lf 8634103132980131954716) (lf 12148056227) (lf 12148056227)) (node (lf 50033081294923) (lf 8486457146985404858440) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856913457) (lf 1071957876316946452) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302673) (lf 1080976068271767563) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 7379517383576880857140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965257) (lf 136354743648356) (lf 7583965257) (lf 7583965257)) (node (lf 3293449) (lf 7674611231267590848538) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 1080949679992307736) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 9150639001836842729524) (lf 12148170915) (lf 12148170915)) (node (lf 122060489244826) (lf 7969759126551875895304) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195211) (lf 765702103586127908) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 1117012562409111576) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 9150485882748046737466) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 7969732107153134878732) (lf 135805726941383) (lf 135805726941383)) (node (lf 954848891969896476) (lf 972870984980430890) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 9739988966106397196292) (lf 954865384912748602) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 819749694476828716) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 9150620998433449492552) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 8191075027137100775446) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1117009263874179079) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 918833285130879028) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 9150621013826612281444) (lf 6107586627) (lf 6107586627)) (node (lf 3227925) (lf 8781587012478017601562) (lf 3227925) (lf 3227925))) (node (node (lf 100615985488019) (lf 100059853537304) (lf 100615985488019) (lf 100615985488019)) (node (lf 101167217918100) (lf 1026920777310011446) (lf 101167217918100) (lf 101167217918100)) (node (lf 122610177917086) (lf 999873890375729160) (lf 122610177917086) (lf 122610177917086)) (node (lf 3187075) (lf 828759099599880230) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 8633886960198017777692) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 8486529196882861523002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 891813890684928012) (lf 66528037642341) (lf 66528037642341)) (node (lf 1116978478823964700) (lf 972874283515314224) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965375156276) (lf 999913478834339920) (lf 77978150488493595035746308)) (node (lf 88521290514576) (lf 954848888547180572) (lf 88521290514576) (lf 88521290514576)) (node (lf 40136939708425) (lf 1026937269984591936) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857655943338) (lf 8191029990041315360788) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 42334217805837) (lf 1138752) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879620745) (lf 7527172396562072010796) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 9150639015030982262860) (lf 1695823) (lf 1695823)) (node (lf 136356019617974) (lf 101165136642070) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1543675923) (lf 1053962168901124186) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 8633995059783214399540) (lf 11745452199) (lf 11745452199)) (node (lf 14497259668) (lf 675614715459846152) (lf 14497259668) (lf 14497259668)) (node (lf 3195173) (lf 972878685319921696) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 136347495432216) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 119858981978166) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 828743704692031500) (lf 15369789603) (lf 15369789603)) (node (lf 109960491499544) (lf 7969930279830390702118) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 7158066364012550996100) (lf 1053941278180196404) (lf 999917870841004100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 1053967664244621376) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058063) (lf 8781370836397368541204) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7527046280383705464964) (lf 954873077803057159) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267570048622602) (lf 128654404042796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 9150621005030519259220) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 6272613645666841002010) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465171) (lf 1117021359509012586) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833297) (lf 8412697181293080428596) (lf 132503030833297) (lf 132503030833297)) (node (lf 16644776136) (lf 828752500516749320) (lf 16644776136) (lf 16644776136)) (node (lf 3178821) (lf 936836690403262496) (lf 3178821) (lf 3178821))) (node (node (lf 8043618172539877081226) (lf 1035944469373550616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 532535) (lf 8855491097756464660534) (lf 532535) (lf 532535)) (node (lf 15369781412) (lf 7453178237092054122508) (lf 15369781412) (lf 15369781412)) (node (lf 774704900767711243) (lf 999900283755282474) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 11074183301) (lf 1026920777309929479) (lf 8781650089261079969866) (lf 11074183301)) (node (lf 125906229436579) (lf 9150620974244193681436) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 119860189937736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129789796400) (lf 7969930269934786052116) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1433739) (lf 14228185172) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 8043600170231632674868) (lf 1417261) (lf 1417261)) (node (lf 132505178595529) (lf 131957099724906) (lf 132505178595529) (lf 132505178595529)) (node (lf 3244301) (lf 8781442897289941483546) (lf 3244301) (lf 3244301))) (node (node (lf 117110136348821) (lf 94562295316504) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 7822257256844736544822) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 7969786148149640167432) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 891813892295540772) (lf 3178833) (lf 3178833))) (node (node (lf 87971467575436) (lf 1117018059967332376) (lf 87971467575436) (lf 87971467575436)) (node (lf 1017928978064261315) (lf 8412670162993851039802) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1108016365720846534) (lf 7453232280287582666764) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 981870486713761803) (lf 936849889374634032) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 9740205143287027277830) (lf 981886979388424203) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912192639614982) (lf 100067101294636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058123378647646346) (lf 116561923440716) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023635) (lf 828752501456273430) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 15301640203) (lf 5435957257) (lf 5435957257)) (node (lf 95119165653132) (lf 1026919677798383668) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569923) (lf 9150666050922397696102) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 7969732118148251156512) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 1026920777309929496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691307031) (lf 109963377180726) (lf 3691307031) (lf 3691307031)) (node (lf 5973352481) (lf 7674737322161552801800) (lf 5973352481) (lf 5973352481)) (node (lf 116557292929035) (lf 101166210383910) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 14966595743) (lf 819740898383806492) (lf 14966595743) (lf 14966595743)) (node (lf 12027628456416746422278) (lf 8634112156672061128762) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282160193960349040712) (lf 999900281742016524) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 94562295316491) (lf 111063023042628) (lf 94562295316491) (lf 94562295316491)))))) (node (node (node (node (node (lf 155653) (lf 954857684640038923) (lf 130854232637508) (lf 155653)) (node (lf 1318945) (lf 8043600157037493141532) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 13422362688) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 7453376395475658784780) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1138699) (lf 1053944576715079738) (lf 1138699) (lf 1138699)) (node (lf 15503646887) (lf 837764092986343468) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 135255098540210) (lf 7674593214670058078230) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805715085) (lf 15704580202) (lf 10805715085) (lf 10805715085)) (node (lf 401455) (lf 7822320306140008218676) (lf 401455) (lf 401455)) (node (lf 46734814781461) (lf 6493884492663606050824) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162395) (lf 8191102054232423186464) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233367) (lf 12482723864) (lf 48930482233367) (lf 48930482233367)) (node (lf 100617327796375) (lf 112162400469046) (lf 100617327796375) (lf 100617327796375)) (node (lf 5906235424) (lf 7969930263337716285448) (lf 5906235424) (lf 5906235424)) (node (lf 94567328481304) (lf 999900283486847014) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1597573) (lf 954862086109429812) (lf 1071975470918910040) (lf 1597573)) (node (lf 1335331) (lf 1053928081825726492) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 14630469696) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211051) (lf 7453178241490100633620) (lf 7584211051) (lf 7584211051))) (node (node (lf 95117487743109) (lf 125353654517824) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768164659336) (lf 8412634126500250615852) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 128657088397396) (lf 5302214727) (lf 5302214727)) (node (lf 8121139288) (lf 101165136936982) (lf 8121139288) (lf 8121139288))) (node (node (lf 10134659219) (lf 1117012562409111563) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 8412670159695316156468) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426865737) (lf 828747002958528520) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 936836688792551456) (lf 3309863) (lf 3309863))) (node (node (lf 120407194837147) (lf 1053952271081603096) (lf 120407194837147) (lf 120407194837147)) (node (lf 32438948806682) (lf 136351656640566) (lf 32438948806682) (lf 32438948806682)) (node (lf 15772442787) (lf 7969660049559096819724) (lf 15772442787) (lf 15772442787)) (node (lf 1138712) (lf 999890383721447462) (lf 1138712) (lf 1138712)))) (node (node (node (lf 4630585349) (lf 1116991671687872523) (lf 8781560015069509140550) (lf 4630585349)) (node (lf 29140078338083) (lf 125354795368476) (lf 29140078338083) (lf 29140078338083)) (node (lf 118761216090310) (lf 1117024657037197376) (lf 118761216090310) (lf 118761216090310)) (node (lf 1080995317913796782) (lf 828759098391920660) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 385041) (lf 13690830859) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 8634058105779951190060) (lf 102815948431523) (lf 102815948431523)) (node (lf 8781650092566125297862) (lf 126458467762266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3318163) (lf 8191075029336124031002) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465157) (lf 85766202163224) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 8486529193584326639668) (lf 3959857203) (lf 3959857203)) (node (lf 51683154083866) (lf 7305658325498614562824) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162439) (lf 999887085186564128) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 15301640216) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 12482773050) (lf 4362477601) (lf 4362477601)) (node (lf 61029942616103) (lf 6272613637970259607564) (lf 61029942616103) (lf 61029942616103)) (node (lf 819740903416971292) (lf 7674737340853250474026) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 319495) (lf 1116992771199516683) (lf 999913473465630800) (lf 319495)) (node (lf 15369412773) (lf 7822230229749414133804) (lf 15369412773) (lf 15369412773)) (node (lf 120410416455883) (lf 136352864600136) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507191877809) (lf 6493947550754970746902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433759) (lf 1026937269984591883) (lf 1433759) (lf 1433759)) (node (lf 26391299309604) (lf 9150404814656219037748) (lf 26391299309604) (lf 26391299309604)) (node (lf 1080978823360118984) (lf 9150612001129799385178) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3211535) (lf 999900282681540634) (lf 3211535) (lf 3211535))) (node (node (lf 954862087049461892) (lf 954862082686615576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557179428) (lf 8855274924974350483510) (lf 3557179428) (lf 3557179428)) (node (lf 778271) (lf 972878683709308936) (lf 778271) (lf 778271)) (node (lf 3318163) (lf 1071957877390688292) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 7822194192156302082076) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 128655343566906) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 7969759128750899150860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1053928083772227612) (lf 936845484885573680) (lf 1053928083772227612) (lf 1053928083772227612))))) (node (node (node (node (lf 548871) (lf 1080958476085461003) (lf 999907981276201030) (lf 548871)) (node (lf 35736342732817) (lf 9150404801462079504412) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035937878814244998) (lf 13690830912) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 58830449360938) (lf 909804097522712588) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 614411) (lf 1116994971498381370) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 954857684640202796) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 131955086458956) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121147447) (lf 828759098526138390) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 16643981319) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 8633977045384704884788) (lf 7449468971) (lf 7449468971)) (node (lf 46734747664404) (lf 5903624711100845686792) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293467) (lf 828759099197227040) (lf 3293467) (lf 3293467))) (node (node (lf 48929945329673) (lf 116553870213144) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107986675685277846) (lf 8855355989767643299894) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6778806307) (lf 972852293282758664) (lf 6778806307) (lf 6778806307)) (node (lf 100064886702104) (lf 1071947978161815590) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 1597575) (lf 981883683873701940) (lf 936857579513495620) (lf 1597575)) (node (lf 3615787041520735256611) (lf 8633977032190565351452) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 44535120437257) (lf 16107044928) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211023) (lf 6272613642368306118676) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552868493) (lf 128649974513675) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8634058127770183745620) (lf 7449731143) (lf 7449731143)) (node (lf 16711884985) (lf 1071939182068793366) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403111059) (lf 1117018059967332363) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 9150539922645040398388) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973286937) (lf 720650711733633032) (lf 5973286937) (lf 5973286937)) (node (lf 3309867) (lf 1071944679626932256) (lf 3309867) (lf 3309867))) (node (node (lf 102815008776339) (lf 13690830872) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550750362) (lf 8855419040162426601526) (lf 12550750362) (lf 12550750362)) (node (lf 57731139018789) (lf 6493929530858903093260) (lf 57731139018789) (lf 57731139018789)) (node (lf 126452897726488) (lf 7305703380186586021930) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 4630683653) (lf 100064886784054) (lf 8781587036667273412678) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 8412697168098940895260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972891882211819656) (lf 116561655005256) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1076488969238724782) (lf 972878684514615316) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 1035940073810214988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 9150638997438796218412) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843418185) (lf 126459138850916) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 7305658335394219212826) (lf 3211529) (lf 3211529))) (node (node (lf 83418980840614172431630340) (lf 1026906483658555416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840803) (lf 8634112153373526245428) (lf 3959840803) (lf 3959840803)) (node (lf 122610245001371) (lf 8781397851398063046664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293511) (lf 828755800930730020) (lf 3293511) (lf 3293511))) (node (node (lf 17594132365324) (lf 16643981336) (lf 17594132365324) (lf 17594132365324)) (node (lf 5033730115) (lf 1080966172667019322) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 7969714092754625363980) (lf 131407143526599) (lf 131407143526599)) (node (lf 85771235622940) (lf 936842187961401386) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 1368199) (lf 918836583665713163) (lf 1071975465952804952) (lf 1368199)) (node (lf 125905692565637) (lf 8633886968994110799916) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 9150611991234194735176) (lf 129207314784459) (lf 129207314784459)) (node (lf 974931) (lf 7305631311597431685142) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1053958868151468043) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 8633913994989921583156) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823225868432) (lf 8855491117547673960538) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3326223) (lf 7674755346455666966554) (lf 3326223) (lf 3326223))) (node (node (lf 84022336846697872777953286) (lf 1080962874132037656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 954863182198341686) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967062686) (lf 891787497708224520) (lf 14967062686) (lf 14967062686)) (node (lf 3342697) (lf 828755801064947750) (lf 3342697) (lf 3342697))) (node (node (lf 253979) (lf 8043591149838238384156) (lf 253979) (lf 253979)) (node (lf 55530505150469) (lf 8634058113476532584506) (lf 55530505150469) (lf 55530505150469)) (node (lf 66528037642343) (lf 7969786150348663422988) (lf 66528037642343) (lf 66528037642343)) (node (lf 1080949681804935196) (lf 7969903263730184568880) (lf 1080949681804935196) (lf 1080949681804935196))))) (node (node (node (node (lf 286739) (lf 837768496066019380) (lf 972888582535184458) (lf 286739)) (node (lf 4362346521) (lf 8412553052910864777244) (lf 4362346521) (lf 4362346521)) (node (lf 44535120453701) (lf 1117004865827602496) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 6272568606372032331796) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1663115) (lf 116557292929088) (lf 1663115) (lf 1663115)) (node (lf 11879637129) (lf 1053936877918748716) (lf 11879637129) (lf 11879637129)) (node (lf 114362968260748) (lf 9150566957436944203852) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130791) (lf 7674638250666331865110) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1026940571136852058) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 112162266251316) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708308) (lf 6051207670890045292552) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244321) (lf 101165807730720) (lf 3244321) (lf 3244321))) (node (node (lf 396334361072533512) (lf 126450682822680) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 12416639157) (lf 8634031089679745056822) (lf 12416639157) (lf 12416639157)) (node (lf 15504023779) (lf 5682263784414951669772) (lf 15504023779) (lf 15504023779)) (node (lf 4295163915) (lf 8781541983078813581350) (lf 4295163915) (lf 4295163915)))) (node (node (node (lf 1335443) (lf 1035926879402246196) (lf 999913472794427460) (lf 1335443)) (node (lf 15235063971) (lf 8855355975473992138780) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 1053962166686400576) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192090855) (lf 7674566191972782178324) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112711552966797) (lf 136348502523968) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438747488291) (lf 9150539918246993887276) (lf 32438747488291) (lf 32438747488291)) (node (lf 14966989007) (lf 9150611997831264501844) (lf 14966989007) (lf 14966989007)) (node (lf 7919747166) (lf 936831192845123606) (lf 7919747166) (lf 7919747166))) (node (node (lf 14161240211) (lf 1117019160754192486) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 128654940913716) (lf 16174686383) (lf 16174686383)) (node (lf 136354006204616) (lf 720650714149552136) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309873) (lf 8781541979780278698016) (lf 3309873) (lf 3309873))) (node (node (lf 8043492070650799079562) (lf 14227767320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362559535) (lf 9150611981338590085174) (lf 4362559535) (lf 4362559535)) (node (lf 57181383196708) (lf 6272586616372495335436) (lf 57181383196708) (lf 57181383196708)) (node (lf 136348502523928) (lf 891813892698193962) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 8781650087062056714310) (lf 11074084997)) (node (lf 15369281699) (lf 8855464061865049227292) (lf 15369281699) (lf 15369281699)) (node (lf 58829174317131) (lf 8634031099575349706824) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856716849) (lf 936830091722784788) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 1080976070084001868) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 7527091336166825705524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901283135817486237712) (lf 128658296356966) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326217) (lf 8781415875692177211418) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283283) (lf 1116978477548142616) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 9150666023434607001652) (lf 12148170899) (lf 12148170899)) (node (lf 122060489179290) (lf 8781415865796572561416) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244363) (lf 828759099465662500) (lf 3244363) (lf 3244363))) (node (node (lf 88521223348365) (lf 1035953265466703896) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 9150503897146556252218) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 738667311682322444) (lf 135805726941351) (lf 135805726941351)) (node (lf 954848892238331932) (lf 101166881472560) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 79791760533807327459983364) (lf 12483354682) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724199971) (lf 7379517379178834346028) (lf 30239724199971) (lf 30239724199971)) (node (lf 8043708269824413548682) (lf 8855491107652069310536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 720658410730946582) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 96768634470564) (lf 954862082686713908) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698586323) (lf 9150639028225121796196) (lf 14698586323) (lf 14698586323)) (node (lf 3277077) (lf 972862188887408666) (lf 3277077) (lf 3277077))) (node (node (lf 86871553228934) (lf 918834384642424856) (lf 86871553228934) (lf 86871553228934)) (node (lf 99517749035156) (lf 1035927976698970166) (lf 99517749035156) (lf 99517749035156)) (node (lf 6376071249) (lf 74773770567688) (lf 6376071249) (lf 6376071249)) (node (lf 3219847) (lf 7305703377987562766374) (lf 3219847) (lf 3219847))) (node (node (lf 778271) (lf 8855247889082935050268) (lf 778271) (lf 778271)) (node (lf 97926681115941660810297348) (lf 8634103149472806371386) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 909828289194442764) (lf 62129454227529) (lf 62129454227529)) (node (lf 810742500255236140) (lf 8781623053369664536624) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 1106053) (lf 900818890580885556) (lf 114361558171728) (lf 1106053)) (node (lf 10805821596) (lf 10469507100) (lf 10805821596) (lf 10805821596)) (node (lf 48933703852103) (lf 1035944469373550656) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207784521898) (lf 5903651739295679725588) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 80999653353768227677749252) (lf 119852807749643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 109962706092076) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 9150666036628746534988) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 891813891356016662) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1080983764853276683) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 8855355988668131672116) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 7969669054559328321544) (lf 1777753) (lf 1777753)) (node (lf 3227941) (lf 999900283084193824) (lf 3227941) (lf 3227941))) (node (node (lf 85231410240267290920763402) (lf 918844280247222296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136351858475188) (lf 125356540198966) (lf 136351858475188) (lf 136351858475188)) (node (lf 15772475619) (lf 666609715228344332) (lf 15772475619) (lf 15772475619)) (node (lf 112159514787864) (lf 8191291208715307974694) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1089541) (lf 1080962875676033076) (lf 118754235842628) (lf 1089541)) (node (lf 12013887651) (lf 8486457122796149047324) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013063) (lf 1080989262411497536) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507192058031) (lf 7674584206371291693076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046286980976582794) (lf 954873081225707592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 131952938975276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 8855491114249139077204) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 828750302701420570) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122323) (lf 1117021358502264843) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686353) (lf 8486484157588052852788) (lf 16174686353) (lf 16174686353)) (node (lf 136354006204616) (lf 7969732104954111623176) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195205) (lf 8781587015776552484896) (lf 3195205) (lf 3195205))) (node (node (lf 1286173) (lf 1053958868151468056) (lf 1286173) (lf 1286173)) (node (lf 532527) (lf 9150639002936354357302) (lf 532527) (lf 532527)) (node (lf 15369781412) (lf 7969687071156861091852) (lf 15369781412) (lf 15369781412)) (node (lf 774704907143184412) (lf 101166479114282) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 738671712145571973) (lf 1026920777309929483) (lf 1071967769371410506) (lf 738671712145571973)) (node (lf 12148121765) (lf 9150638988642703196188) (lf 12148121765) (lf 12148121765)) (node (lf 99740291179273090748661770) (lf 125357748158536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129789599792) (lf 8191291198819703324692) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1695883) (lf 14227767307) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 8412535051706494795828) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579145) (lf 136355146301546) (lf 132505178579145) (lf 132505178579145)) (node (lf 3260685) (lf 101165405077530) (lf 3260685) (lf 3260685))) (node (node (lf 117110136283269) (lf 954857684640038936) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 102266795671606) (lf 12550824099) (lf 12550824099)) (node (lf 6376087631) (lf 101164197117960) (lf 6376087631) (lf 6376087631)) (node (lf 3211601) (lf 936849888569327652) (lf 3211601) (lf 3211601))) (node (node (lf 86321998758028) (lf 1117021358502264856) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412128323) (lf 8634031091878768312378) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108016365720846502) (lf 8781397853597086302220) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 981870490002604060) (lf 972878686393663536) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 9731907717) (lf 981886982677020730) (lf 9731907717) (lf 9731907717)) (node (lf 12282290339) (lf 8043600165833586163756) (lf 12282290339) (lf 12282290339)) (node (lf 8634058124478159274122) (lf 8043735291414593568844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 7674584207470803320854) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 15301959780) (lf 3288604689) (lf 3288604689)) (node (lf 96768634421388) (lf 1035926877187342388) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569875) (lf 9150666053121420951658) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 8191093047033168429088) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768341) (lf 1035927976698888216) (lf 18143619768341) (lf 18143619768341)) (node (lf 531454995955236886) (lf 8043681236124437119030) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6308954192) (lf 7969885227341442498568) (lf 6308954192) (lf 6308954192)) (node (lf 126452897726475) (lf 891813892429758502) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 10671579287) (lf 7379517370382741323804) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 9150620990736868098106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 101164465848332) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 94567328645164) (lf 114361557975108) (lf 94567328645164) (lf 94567328645164)))))) (node (node (node (node (node (lf 286725) (lf 981879286095626284) (lf 909835988728627270) (lf 286725)) (node (lf 35736342749213) (lf 8412535038512355262492) (lf 35736342749213) (lf 35736342749213)) (node (lf 127007486173379) (lf 1053952271081603136) (lf 127007486173379) (lf 127007486173379)) (node (lf 60480320979018) (lf 8781541968785162420236) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 106507) (lf 1080966172666970123) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 8043618180232095678508) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 119860458373196) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 8191102048734865047574) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 15704342539) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 109963242962996) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 7453115184498247565320) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195163) (lf 747685506053357600) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346057) (lf 1116994970222805016) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 8412634131997808754742) (lf 135801968320663) (lf 135801968320663)) (node (lf 1859683) (lf 8191291192222633558024) (lf 1859683) (lf 1859683)) (node (lf 98965106622488) (lf 101166210678822) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 1138823) (lf 954862086377865268) (lf 122058139566174) (lf 1138823)) (node (lf 2617548835) (lf 1080949679992602652) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 15301640256) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856929839) (lf 7969687075554907602964) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112709673787525) (lf 126452897726528) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166211170440) (lf 8486421102795223040044) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 131955623329876) (lf 6375989323) (lf 6375989323)) (node (lf 8121024600) (lf 1071957876451164182) (lf 8121024600) (lf 8121024600))) (node (node (lf 10403094675) (lf 1117012563684425818) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 8486457135990288580660) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972287513) (lf 7305604282303086018568) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162411) (lf 972865486348386336) (lf 3162411) (lf 3162411))) (node (node (lf 102814874558611) (lf 1080973869248479256) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 8412697182392592056374) (lf 102816351084699) (lf 102816351084699)) (node (lf 8634112179769926238370) (lf 8781316788803793485836) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 119856096296984) (lf 8781650069469870669862) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1409392645) (lf 1116991672963498036) (lf 7969930297422576746566) (lf 1409392645)) (node (lf 55528894275619) (lf 128653330300956) (lf 55528894275619) (lf 55528894275619)) (node (lf 972891882211819656) (lf 7822338331533634011208) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8855513644349823500462) (lf 101165002424340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647185) (lf 981896874993221643) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 9150566939844758159404) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 128657491050586) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 7674584209669826576410) (lf 3326211) (lf 3326211))) (node (node (lf 46732801187861) (lf 900805692213133336) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 8634103146174271488052) (lf 3557187619) (lf 3557187619)) (node (lf 51683154018330) (lf 7453232278088559411208) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211591) (lf 8781650066171335786528) (lf 3211591) (lf 3211591))) (node (node (lf 17594132414484) (lf 15435874328) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362469408) (lf 1026922976333267002) (lf 4362469408) (lf 4362469408)) (node (lf 57731273252903) (lf 828750301761896460) (lf 57731273252903) (lf 57731273252903)) (node (lf 837755296490422283) (lf 7969885246033140170794) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 581639) (lf 1116992772475125814) (lf 8781650092559614853200) (lf 581639)) (node (lf 15369281669) (lf 98967589650476) (lf 15369281669) (lf 15369281669)) (node (lf 129206509478091) (lf 9150566955237920948296) (lf 129206509478091) (lf 129206509478091)) (node (lf 16174948529) (lf 828747003898052630) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695903) (lf 1026937272601968724) (lf 1695903) (lf 1695903)) (node (lf 26391299309580) (lf 837768491032854580) (lf 26391299309580) (lf 26391299309580)) (node (lf 941365585509941392) (lf 8634112174264247173210) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244303) (lf 101165405372442) (lf 3244303) (lf 3244303))) (node (node (lf 7822230220957683957892) (lf 12080021528) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557179412) (lf 9150422830154240180278) (lf 3557179412) (lf 3557179412)) (node (lf 6376087631) (lf 999900281473581064) (lf 6376087631) (lf 6376087631)) (node (lf 3211625) (lf 972867685371641892) (lf 3211625) (lf 3211625))) (node (node (lf 270367) (lf 8633850931400998748188) (lf 270367) (lf 270367)) (node (lf 55531042054213) (lf 131953878499386) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 765688909446594572) (lf 62129454243941) (lf 62129454243941)) (node (lf 1053928081825431563) (lf 972874282441408560) (lf 1053928081825431563) (lf 1053928081825431563))))) (node (node (node (node (lf 155659) (lf 1080958477897957420) (lf 108864000032838) (lf 155659)) (node (lf 2214830097) (lf 837755296893321244) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177416278150) (lf 1035940071326974016) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407411962059) (lf 8781559983183671934988) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155211) (lf 109960223064128) (lf 1155211) (lf 1155211)) (node (lf 12416508069) (lf 11543248940) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082829) (lf 136353133035596) (lf 114912724082829) (lf 114912724082829)) (node (lf 974951) (lf 792716002353086486) (lf 974951) (lf 974951))) (node (node (lf 14026940553) (lf 16644104312) (lf 14026940553) (lf 14026940553)) (node (lf 385063) (lf 8855337974269622157364) (lf 385063) (lf 385063)) (node (lf 48384216432660) (lf 828743704423596040) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326235) (lf 7674638256163890004000) (lf 3326235) (lf 3326235))) (node (node (lf 48930482233353) (lf 524312) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076626847213796245654) (lf 9150503894947532996662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 8781623031379431981064) (lf 7181492323) (lf 7181492323)) (node (lf 102258473893899) (lf 7453376409769309945894) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 1204363) (lf 981883684142137396) (lf 972886377069330500) (lf 1204363)) (node (lf 11208532131) (lf 9150485866255372320796) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 16643981376) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960551) (lf 828750302298767380) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293049477) (lf 128652189450304) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827026571307) (lf 8412670155297269645356) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 8486529211176512684116) (lf 7449862223) (lf 7449862223)) (node (lf 136905708208312) (lf 8191246163922941165590) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12013723795) (lf 1053968765970890854) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 119858847760436) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120901657) (lf 7305631303900850290696) (lf 8120901657) (lf 8120901657)) (node (lf 3178801) (lf 7969885240535582031904) (lf 3178801) (lf 3178801))) (node (node (lf 120409073901723) (lf 1026932871938015256) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 9150566945342316298294) (lf 102816283967642) (lf 102816283967642)) (node (lf 57181383442500) (lf 7453160222693544607756) (lf 57181383442500) (lf 57181383442500)) (node (lf 126453166161944) (lf 7969786166841337839658) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 4630814725) (lf 900819985864507399) (lf 8191327255104513048646) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 8634058096983858167836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118761216090248) (lf 8043735289215570313288) (lf 118761216090248) (lf 118761216090248)) (node (lf 1974385) (lf 999900282278887444) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1053954470104891403) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 9150666019036560490540) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965261) (lf 128658162139236) (lf 7583965261) (lf 7583965261)) (node (lf 3227913) (lf 8781397861293667696666) (lf 3227913) (lf 3227913))) (node (node (lf 83418980840616371656237060) (lf 1035913683047514136) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 8855473082258443518004) (lf 12282405043) (lf 12282405043)) (node (lf 120410684874907) (lf 6494019600652427411464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342663) (lf 7305676355290286866468) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397525) (lf 1026940568519524376) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1116994970222854202) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 8191075021639542636556) (lf 131407143526567) (lf 131407143526567)) (node (lf 918820090991050763) (lf 8781587021274110623786) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1630343) (lf 918836587893719098) (lf 1071978764487688286) (lf 1630343)) (node (lf 125906229436549) (lf 9150395803058917769260) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509461699) (lf 8634112164368642523208) (lf 129206509461699) (lf 129206509461699)) (node (lf 974899) (lf 7453205264187376533526) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1053958870366240852) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 9150422829054728552500) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 9150639022727563657306) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 8781559990880253329434) (lf 3178773) (lf 3178773))) (node (node (lf 10256524826167014998022) (lf 1116991671687872536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716973625493) (lf 12214337590) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610177917086) (lf 936823494653018120) (lf 122610177917086) (lf 122610177917086)) (node (lf 3285391) (lf 7305676356389798494246) (lf 3285391) (lf 3285391))) (node (node (lf 6375596059) (lf 8412526031313100505116) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 8855419042361449857082) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129454243913) (lf 792710507210866700) (lf 62129454243913) (lf 62129454243913)) (node (lf 1116978478555529244) (lf 7969930285327948841008) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 548883) (lf 98965106720820) (lf 999910180299456586) (lf 548883)) (node (lf 87045020344130017658339344) (lf 8633913981795782049820) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166964805) (lf 14227767360) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857656139978) (lf 828744804740546580) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1155085) (lf 1105984) (lf 1155085) (lf 1155085)) (node (lf 12416508041) (lf 1080958476085624876) (lf 12416508041) (lf 12416508041)) (node (lf 13758972044) (lf 9150611993433217990732) (lf 13758972044) (lf 13758972044)) (node (lf 16712130743) (lf 7969786155846221561878) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252833928) (lf 1035947770391609434) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 8043699249423435006004) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708308) (lf 6493929528659879837704) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277089) (lf 891813892027105312) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 128649974513688) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 8855392018564662329398) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772459235) (lf 5903624713299868942348) (lf 15772459235) (lf 15772459235)) (node (lf 9328656408) (lf 909818391173873702) (lf 9328656408) (lf 9328656408)))) (node (node (node (lf 1597587) (lf 1035926879670681652) (lf 114356189265988) (lf 1597587)) (node (lf 11476983971) (lf 9150503880653881835548) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 1080983764853276736) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090831) (lf 7969714097152671875092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6346382602072256233604) (lf 136347495432203) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 8634112170965712289876) (lf 16040730831) (lf 16040730831)) (node (lf 2040049) (lf 8191327228716233981974) (lf 2040049) (lf 2040049))) (node (node (lf 7748434236364146507923) (lf 1080992560946429963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 131953475846196) (lf 11879686289) (lf 11879686289)) (node (lf 14564360392) (lf 6272631650169745866760) (lf 14564360392) (lf 14564360392)) (node (lf 3326257) (lf 7969930276531855818784) (lf 3326257) (lf 3326257))) (node (node (lf 8043618172539944263818) (lf 981901273039798296) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 532539) (lf 8634112154473037873206) (lf 532539) (lf 532539)) (node (lf 1876194) (lf 828747003226963980) (lf 1876194) (lf 1876194)) (node (lf 136347495104523) (lf 936849888971980842) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 10000375941) (lf 12214255627) (lf 8191291228506517274698) (lf 10000375941)) (node (lf 99517413499043) (lf 9150611967044938924060) (lf 99517413499043) (lf 99517413499043)) (node (lf 50032947060803) (lf 8855392028460266979400) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454063665) (lf 999880487445495828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695889) (lf 1117004865827602439) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 7822239241346715402292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858317001) (lf 131956831289446) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178765) (lf 7305703371390492999706) (lf 3178765) (lf 3178765))) (node (node (lf 99516339626117) (lf 810742494416699416) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 7379535399074901999670) (lf 12550856883) (lf 12550856883)) (node (lf 120410617757850) (lf 828759097586614280) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293515) (lf 7969786163542802956324) (lf 3293515) (lf 3293515))) (node (node (lf 720662262378037388) (lf 1053967664244621336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 116560715481146) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 828753600296828940) (lf 131407143297191) (lf 131407143297191)) (node (lf 10470088732) (lf 891813893100847152) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 9740205138888510980100) (lf 12482723851) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 7527091331768779194412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634004080183119200394) (lf 9150639012831959007304) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 64877763379250) (lf 6272631657866327261206) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 2214731785) (lf 1117009265149542484) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 12080119860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 9150666049822886068324) (lf 14295916739) (lf 14295916739)) (node (lf 3326229) (lf 8781650062872800903194) (lf 3326229) (lf 3326229))) (node (node (lf 100065692762246) (lf 954863182198259736) (lf 100065692762246) (lf 100065692762246)) (node (lf 101167217803412) (lf 1080963973643763766) (lf 101167217803412) (lf 101167217803412)) (node (lf 6376071201) (lf 1071931485487398920) (lf 6376071201) (lf 6376071201)) (node (lf 85770966892555) (lf 7969786164642314584102) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 10805829787) (lf 9150395794262824747036) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943860034904068) (lf 8855464078357723643962) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500738633) (lf 936849886958714892) (lf 66527500738633) (lf 66527500738633)) (node (lf 837764092583575563) (lf 8781650074967428808752) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1138821) (lf 918833285130780679) (lf 1071971072872398928) (lf 1138821)) (node (lf 88521290514576) (lf 981870486714056732) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729796874311) (lf 1053958868151468096) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071985919098699946) (lf 6272586620770541846548) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81000833945388945089052676) (lf 119856096297024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589961) (lf 8486403088396713525292) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 119860995244116) (lf 5436465223) (lf 5436465223)) (node (lf 66528440295513) (lf 936849887629803542) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422724115) (lf 1080983766665396314) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 9150503893848021368884) (lf 16040452263) (lf 16040452263)) (node (lf 5973385289) (lf 8191029983444245594120) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 101165808025632) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 954873077803057176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (node (lf 116557292929048) (lf 8781587019075087368230) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 872488965) (lf 1080962874132037643) (lf 7674755370644922777670) (lf 872488965)) (node (lf 15235113123) (lf 8634031075386093895708) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 1117018059967332416) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994831) (lf 828753600833699860) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7527046286980775231620) (lf 13422878792) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96218878664867) (lf 136350985551916) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972615) (lf 9150639019429028773972) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 7305631313796454940698) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 1117021359777448042) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 8634058110177997701172) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 6272640657369000624136) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 8191327234213792120864) (lf 3227973) (lf 3227973))) (node (node (lf 18143888236565) (lf 1080980466318344216) (lf 18143888236565) (lf 18143888236565)) (node (lf 532511) (lf 9150666024534118629430) (lf 532511) (lf 532511)) (node (lf 1876132) (lf 8191048000041778364428) (lf 1876132) (lf 1876132)) (node (lf 810733703893778460) (lf 1071957877793341482) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 1105927) (lf 1035927979182309430) (lf 8191327260602071187536) (lf 1105927)) (node (lf 11611185285) (lf 9150666010240467468316) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 126457259802696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129386946608) (lf 8191327227616722354196) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1302663) (lf 14228217940) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 8486322028001467220020) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724066449) (lf 8486529214475047567450) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293453) (lf 891813891624452122) (lf 3293453) (lf 3293453))) (node (node (lf 810733704834072708) (lf 11543085080) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824083) (lf 8043618185729653817398) (lf 12550824083) (lf 12550824083)) (node (lf 778331) (lf 891813890416492552) (lf 778331) (lf 778331)) (node (lf 3244369) (lf 972878685588357156) (lf 3244369) (lf 3244369))) (node (node (lf 87971467526284) (lf 6641602571436743295004) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505150531) (lf 9150539925943575281722) (lf 55530505150531) (lf 55530505150531)) (node (lf 1071983720075411622) (lf 828755799320117260) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1026906486007955484) (lf 999900284157935664) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 13490004101) (lf 1026922976333217803) (lf 13490004101) (lf 13490004101)) (node (lf 15503515811) (lf 8412535047308448284716) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 8412670172889455689804) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7969732112650693017622) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 1053941275965259828) (lf 1433647) (lf 1433647)) (node (lf 981901281160872082) (lf 5903588682303826657288) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277079) (lf 8781388857392947822624) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 1080963973643681816) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 8486403093894271664182) (lf 101717107957911) (lf 101717107957911)) (node (lf 6308954144) (lf 8191246156226359771144) (lf 6308954144) (lf 6308954144)) (node (lf 85763786211335) (lf 909828290939273254) (lf 85763786211335) (lf 85763786211335))) (node (node (lf 14966579355) (lf 7527091322972686172188) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 9150639005135377612858) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044872) (lf 1071957875780075532) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 918828891043889196) (lf 118759604551748) (lf 918828891043889196) (lf 918828891043889196)))))) (node (node (node (node (node (lf 548869) (lf 1035922481624170540) (lf 936857586492899398) (lf 548869)) (node (lf 35736342732825) (lf 8633895967397272535068) (lf 35736342732825) (lf 35736342732825)) (node (lf 927851487757353094) (lf 1117002666804314176) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 60480320978986) (lf 7969903243938975268876) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 221195) (lf 1080966174479351866) (lf 221195) (lf 221195)) (node (lf 127005875364007) (lf 900814488306450476) (lf 127005875364007) (lf 127005875364007)) (node (lf 43985633099844) (lf 125358016593996) (lf 43985633099844) (lf 43985633099844)) (node (lf 991351) (lf 8781397859094644441110) (lf 991351) (lf 991351))) (node (node (lf 14026940557) (lf 16107044875) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 8412616116499787612212) (lf 3154468903) (lf 3154468903)) (node (lf 48384216547396) (lf 7969624018563054534664) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244315) (lf 8781397864592202580000) (lf 3244315) (lf 3244315))) (node (node (lf 18143619751945) (lf 109955995140120) (lf 18143619751945) (lf 18143619751945)) (node (lf 828762948696850582) (lf 8486421108292781178934) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6913040483) (lf 936823496263729160) (lf 6913040483) (lf 6913040483)) (node (lf 98965375057944) (lf 1071957877524906022) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 1204359) (lf 12080701492) (lf 1071978769453793374) (lf 1204359)) (node (lf 2885984291) (lf 1116978477548437532) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 15435874368) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584211047) (lf 8781343814799604269076) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 126453166161984) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882275464) (lf 8855355984270085161004) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 136353669906516) (lf 7449731147) (lf 7449731147)) (node (lf 16712130777) (lf 936831191234412566) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013707411) (lf 1053967666459263076) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 8634031088580233429044) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426865689) (lf 6051252706886319079432) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195179) (lf 999887084515262496) (lf 3195179) (lf 3195179))) (node (node (lf 120407060603027) (lf 1117002666804314136) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550815914) (lf 8486484158687564480566) (lf 12550815914) (lf 12550815914)) (node (lf 1876069) (lf 6051207673089068548108) (lf 1876069) (lf 1876069)) (node (lf 125351036649483) (lf 1071947978162110502) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 2483134469) (lf 837769595577647158) (lf 8191291226307494019142) (lf 2483134469)) (node (lf 55528894341157) (lf 131951865233436) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362699792520) (lf 8412634141893413404744) (lf 114362699792520) (lf 114362699792520)) (node (lf 1080995317913600174) (lf 891813891221798932) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 253963) (lf 981896878281670732) (lf 253963) (lf 253963)) (node (lf 129205167038635) (lf 9150611975841031946284) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465229) (lf 131956025983066) (lf 5436465229) (lf 5436465229)) (node (lf 3350935) (lf 6494001596149522546714) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 954848888546885656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 8855464075059188760628) (lf 3557187603) (lf 3557187603)) (node (lf 50033282596890) (lf 8191102041038283653128) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227975) (lf 1071944679627227168) (lf 3227975) (lf 3227975))) (node (node (lf 17594132414476) (lf 15704342552) (lf 17594132414476) (lf 17594132414476)) (node (lf 1597507) (lf 1035930175722225722) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7305631306099873546252) (lf 61029808136231) (lf 61029808136231)) (node (lf 837755301926486044) (lf 8781541985277836836906) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1122439) (lf 102258876825611) (lf 999917871512141912) (lf 1122439)) (node (lf 99517413499013) (lf 8043591158634331406380) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 8486529204579442917448) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124760752) (lf 6051252714582900473878) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695919) (lf 1035944471588290644) (lf 1695919) (lf 1695919)) (node (lf 24741830492172) (lf 102266661453876) (lf 24741830492172) (lf 24741830492172)) (node (lf 1080978823360118928) (lf 8855473103149164445786) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260687) (lf 936833390257668122) (lf 3260687) (lf 3260687))) (node (node (lf 954862087519248516) (lf 1026919677798285336) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 29140413874196) (lf 900819985864589366) (lf 29140413874196) (lf 29140413874196)) (node (lf 14967062734) (lf 101164197412872) (lf 14967062734) (lf 14967062734)) (node (lf 3228009) (lf 8191327236412815376420) (lf 3228009) (lf 3228009))) (node (node (lf 6375612447) (lf 9150359765465805717532) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 136351925076026) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 8781415867995595816972) (lf 66527500755045) (lf 66527500755045)) (node (lf 1053928084040663068) (lf 7969885249331675054128) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 286731) (lf 1116987273641295883) (lf 1071965575314260038) (lf 286731)) (node (lf 4362346525) (lf 7527109337371195686940) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 1053954470104891456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 5682272796012252938260) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1269899) (lf 112155286831115) (lf 1269899) (lf 1269899)) (node (lf 11208532105) (lf 1026915279751872556) (lf 11208532105) (lf 11208532105)) (node (lf 13960323274) (lf 8486484170782192386124) (lf 13960323274) (lf 13960323274)) (node (lf 974903) (lf 7305703369191469744150) (lf 974903) (lf 974903))) (node (node (lf 11879587985) (lf 16644137080) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 9150485879449511854132) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 7969660047360073564168) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178785) (lf 7969786161343779700768) (lf 3178785) (lf 3178785))) (node (node (lf 396330512580509704) (lf 119852807749656) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 1107986675685179542) (lf 116560447045686) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7181459523) (lf 999873891047030792) (lf 7181459523) (lf 7181459523)) (node (lf 102263909990424) (lf 7674737338654227218470) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 1335435) (lf 1026919680147488820) (lf 108858631045188) (lf 1335435)) (node (lf 11476967587) (lf 7822338307344378200092) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1026940568519524416) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960527) (lf 7305631310497920057364) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479093893) (lf 131948912050187) (lf 112710479093893) (lf 112710479093893)) (node (lf 58826892337187) (lf 8486457131592242069548) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448523) (lf 8634103163766457532500) (lf 14027448523) (lf 14027448523)) (node (lf 7986864223) (lf 891795196571336726) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161207443) (lf 1080990363735162982) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 125356405981236) (lf 11879702701) (lf 11879702701)) (node (lf 12691900403601361141784) (lf 7969714090555602108424) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211569) (lf 8191246169420499304480) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 1080976068271767576) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816283967642) (lf 8634103147273783115830) (lf 102816283967642) (lf 102816283967642)) (node (lf 57181383442468) (lf 7969669056758351577100) (lf 57181383442468) (lf 57181383442468)) (node (lf 128652189450264) (lf 792726999885283370) (lf 128652189450264) (lf 128652189450264)))) (node (node (node (lf 9463472261) (lf 900819985864507403) (lf 972886378143219782) (lf 9463472261)) (node (lf 11611185315) (lf 9150566931048665137180) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 8412670170690432434248) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 101165002719252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187975) (lf 1053954472319729740) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 819754092523339828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448785) (lf 131956697071716) (lf 5436448785) (lf 5436448785)) (node (lf 3260681) (lf 6494019610548032061466) (lf 3260681) (lf 3260681))) (node (node (lf 99516339626131) (lf 1053928081825431576) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 8855491096656953032756) (lf 12550840499) (lf 12550840499)) (node (lf 122060489244874) (lf 7305676339897124077576) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162443) (lf 7969759141945038684196) (lf 3162443) (lf 3162443))) (node (node (lf 88521223397517) (lf 1053962166686400536) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 109963645616186) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 828752500785184780) (lf 127008828350631) (lf 127008828350631)) (node (lf 918820095219302428) (lf 8191327239711350259754) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1122313) (lf 954865381221548043) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 6863008545114027376684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314800843) (lf 8855473093253559795784) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 7969714098252183502870) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 1080980468130512980) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 900818886352961588) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 8855473108646722584676) (lf 6107603027) (lf 6107603027)) (node (lf 3195157) (lf 936833391868379162) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 837769590141796376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101167217918116) (lf 981884780365217846) (lf 101167217918116) (lf 101167217918116)) (node (lf 14966964382) (lf 972852292208853000) (lf 14966964382) (lf 14966964382)) (node (lf 3252619) (lf 8781415882289246978086) (lf 3252619) (lf 3252619))) (node (node (lf 253975) (lf 8486313007608072929308) (lf 253975) (lf 253975)) (node (lf 97926090784102505085681668) (lf 9150566947541339553850) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 101164465553420) (lf 66527500755017) (lf 66527500755017)) (node (lf 1116978477548142603) (lf 8191327243009885143088) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 548899) (lf 98960341893131) (lf 972891881070067792) (lf 548899)) (node (lf 88521290514576) (lf 900805692213428252) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729259987013) (lf 981901273039798336) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139946) (lf 7969669061156398088212) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 42333143932933) (lf 524299) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416589989) (lf 1116987273641459756) (lf 12416589989) (lf 12416589989)) (node (lf 13960323212) (lf 9150621000632472748108) (lf 13960323212) (lf 13960323212)) (node (lf 16577781943) (lf 8781442895090918227990) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1053962166686400523) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 8412634130898297126964) (lf 16040468655) (lf 16040468655)) (node (lf 14295908500) (lf 828744803935240200) (lf 14295908500) (lf 14295908500)) (node (lf 3178789) (lf 936849888300892192) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 131948912050200) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 6272559594774731063308) (lf 15369789635) (lf 15369789635)) (node (lf 109960223064088) (lf 8781559997477323096102) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1597603) (lf 1053941277911760948) (lf 1071971067906097220) (lf 1597603)) (node (lf 12013854883) (lf 116558702215196) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 1117012562409111616) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192090799) (lf 8191075026037589147668) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7526974222789667537028) (lf 136348770959424) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 126455380754476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 8855473099850629562452) (lf 13893198023) (lf 13893198023)) (node (lf 2031856) (lf 972859989864153110) (lf 2031856) (lf 2031856))) (node (node (lf 1220629) (lf 1080992562758418538) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 136351522422836) (lf 16174686381) (lf 16174686381)) (node (lf 16644776148) (lf 6493992579054663139336) (lf 16644776148) (lf 16644776148)) (node (lf 3350935) (lf 8191291205416773091360) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 1026937269984591896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362526767) (lf 9150620988537844842550) (lf 4362526767) (lf 4362526767)) (node (lf 15369781412) (lf 7305604284502109274124) (lf 15369781412) (lf 15369781412)) (node (lf 136348770959384) (lf 972878685991010346) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 11074117765) (lf 981884780365135883) (lf 8191327257303536304202) (lf 11074117765)) (node (lf 125905692565667) (lf 8634112140179386712092) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 9150539933640156676168) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129789796432) (lf 1071938082557165588) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1302667) (lf 1117004866834595916) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 100067638165556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178595533) (lf 136354877866086) (lf 132505178595533) (lf 132505178595533)) (node (lf 3195149) (lf 7674638252865355120666) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670533) (lf 819749693805658136) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 7527109351664846848054) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 792708305771692040) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342667) (lf 792723701350400036) (lf 3342667) (lf 3342667))) (node (node (lf 87971467575444) (lf 1080989262411497496) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235375299) (lf 8043735281518988918842) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 7305658327697637818380) (lf 135805189808295) (lf 135805189808295)) (node (lf 10470121500) (lf 909828291610361904) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9740205143286557491204) (lf 12483387450) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 7822239236948668891180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478226456714) (lf 9150666034429723279432) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023651) (lf 6493992586751244533782) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 14630838362) (lf 3288473609) (lf 3288473609)) (node (lf 96768634470540) (lf 981883680853590068) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 9150639029324633423974) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 828752502127362080) (lf 3162391) (lf 3162391))) (node (node (lf 100066162565254) (lf 12214255640) (lf 100066162565254) (lf 100066162565254)) (node (lf 1499191) (lf 1116992771199598646) (lf 1499191) (lf 1499191)) (node (lf 6376005665) (lf 7453376393276635529224) (lf 6376005665) (lf 6376005665)) (node (lf 98965106622475) (lf 8781442903887011250214) (lf 98965106622475) (lf 98965106622475))) (node (node (lf 10805829783) (lf 6863008536317934354460) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 9150611983537613340730) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 972878683977744396) (lf 66528037642313) (lf 66528037642313)) (node (lf 837764098019508268) (lf 108863999754308) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1204357) (lf 918833289090400308) (lf 999917876880851032) (lf 1204357)) (node (lf 10805821584) (lf 1026906483658850332) (lf 10805821584) (lf 10805821584)) (node (lf 44535120453641) (lf 1080980466318344256) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 828747003763834900) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 125353386082368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 9150485875051465343020) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 125358553464916) (lf 6376005711) (lf 6376005711)) (node (lf 66528373178456) (lf 972878684648833046) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 5570207763) (lf 1117012562409111559) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 675614717875765256) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 1071957877122252832) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 13422362648) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959775259) (lf 128655075131446) (lf 3959775259) (lf 3959775259)) (node (lf 15504007331) (lf 7453151215494289850380) (lf 15504007331) (lf 15504007331)) (node (lf 116557561364504) (lf 8191327237512327004198) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1409359877) (lf 1080962875944468532) (lf 8191264204709729747014) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 8855392004271011168284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125705) (lf 1117019159478976576) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411994799) (lf 828755799856988180) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 139275) (lf 13422911560) (lf 139275) (lf 139275)) (node (lf 102816082665643) (lf 8412697176895033917484) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 9150666041026793046100) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7453205266386399789082) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 774704900767711256) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 8855419039062914973748) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 828753600028393480) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260741) (lf 972865487422292000) (lf 3260741) (lf 3260741))) (node (node (lf 18143888236557) (lf 1117009263874179096) (lf 18143888236557) (lf 18143888236557)) (node (lf 3959873583) (lf 900822184887844922) (lf 3959873583) (lf 3959873583)) (node (lf 1892455) (lf 8781343810401557757964) (lf 1892455) (lf 1892455)) (node (lf 810733698323546123) (lf 972870983906525226) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 73735) (lf 1080963973643681803) (lf 972891875701358672) (lf 73735)) (node (lf 15369347237) (lf 6715425585324827770924) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 128656283091016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194321) (lf 8781650059574266019860) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433735) (lf 1026937269984591879) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 8633895980591412068404) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 8634103167064992415834) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326221) (lf 936849887898239002) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 1026915279751708696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6863008549520194945170) (lf 8412553067204515938358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376087583) (lf 909828288926007304) (lf 6376087583) (lf 6376087583)) (node (lf 3342673) (lf 999900283352629284) (lf 3342673) (lf 3342673))) (node (node (lf 1302559) (lf 6715389547731715719196) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 119859250413626) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108012517094375590) (lf 7305676342096147333132) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1026906486276390940) (lf 101166881767472) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 13490069641) (lf 1026922978950807610) (lf 13490069641) (lf 13490069641)) (node (lf 12282355879) (lf 8855256905078282829868) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921925) (lf 8486457149184428113996) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 6494001593950499291158) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 1080962874132135988) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 6051162634893771505672) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 828753601639006240) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346069) (lf 1116992771199516696) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 6308888608) (lf 891787499989942280) (lf 6308888608) (lf 6308888608)) (node (lf 85770966892568) (lf 936849888703545382) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 14966579351) (lf 7822239228152575868956) (lf 14966579351) (lf 14966579351)) (node (lf 113812943986883) (lf 9150666026733141884986) (lf 113812943986883) (lf 113812943986883)) (node (lf 13282196226605860028488) (lf 909804095509397516) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 918828887084204043) (lf 122058139484228) (lf 918828887084204043) (lf 918828887084204043)))))))
set_option maxRecDepth 524288 in
private def p32695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc60f190f8856b022415a476f83c6452a3b6c06d14191dae0f191328ed3021489c4767886a42da03ac05f00e901c602f807080ef017c03b407380be01ca0cdc087033509d60318274813f021404f40a1810a028215bc089056d0676043819c833f021c0cf43fb80ca0fea04dc0850135116e045845a87f301941fc43fd80ca0ff213cc06304f105be030816e82db01840b6416b80c205aa22cc08b08b11176045845c813b021404e42bb81120aea22fc08b08bd0ae604482b88d7f1dbc35f47638ede1d9a38dc76f0e351bc63b786f08e5b1dc439646b98ee21ae23a7c7710e9d1cde39b876a8ebf1cdc3af47418e6e1d023b0c7630ed11cee3b687608e2b1db438a46bd8ee61af238cc7730e751b163b9871880331b1400c46c18d82006235fc6bf00311af635e80188d731ae400c512b81ea017c89550e180c643828adc1e122b53f960488fe4a1830164860508d80da4232239c09308e502f604680bc8173023405c508180d6420223ac09308e911e60498478851301ac14442d781220b5a167c091059d0b4604882d085a7024416950838122420a16ac09105a91026036840882f301a40bc408180ce020205bc08d016d02d604680b48177023405d417380d205ca83ec08f20f906ce04781b28363023c0d841b7811e06da205c06d08151036036840ca15b0f3c856507380d641ca718c1d31c6144ae8958070a2b7021c08d81bd033545662d08038a2af048c0bac06902e905de03481769c63040c10b4d9f9c6206fc0de8d9e9c6337240e08e3086530c0c07d83c30651455603481f702ed454e0e9821a881f01b4207515183f215ba8a7c1f9043e03542b747578e6e1d5a8a6c4db091d1c0e3b88702a24b021407882e1008e026a391c019224a1c8a8a5c11902f605aa8a4c3430ce9451e0fb80e8865b0c6c32540cb8196194c19650df80c6437a13bc06304ed1b9e37380ca941b044c25880e88e3b1c7404f49f793ee0ee45065145866603a2379c76d0de5450e32984d2a2830f0c10a513f8e861b2289ec1bb042d438618390e08ea31dcc3a8513b81220c4c0744477812611da87fc33901d11d1e08782188dcb032c87f816c8dc3032c37086e50ee21dbc364874700e6001c1fc447b812611ea37fc3790dfd44e601e809ea26f1d6426946eb8dd6032a89ac0cb0dc21dc43648074a267017c0c0816c8e5b1b84065432d8e5a0cb2871d0e304ed01e602f8078a20b017c87b50ef80be010c21880728dff017c37f87630e4609d4009800521dd1bfe02f86d10dfe4412878c019019643c435e472b8ec61caa898c123225944be07384e8a25b01a40ff81728e7b1dbc39e474d8e6e1d3238ec71d01951b8e37180caa1e70e7c06590f3033544ae88b8214a2531b3436c42b5873e0ad2893c089056943ee3af87370dbd1b7639587630db926ee046810505e243ea4a7c94f027a050451e494f937605144a751258ec61b02374c6e90195448e1a18364a243179c35050d982064362377c6ef0ee61b2a88fc4b501d14476260856c8d8f0404363511b8212085a88cc34306c51c963b887248e431dbc39051178e261b363b786cca22b06f410a511380c2032c87f816ea223044410f510f80a242d236bc7730dad437686e832aa1f7015c05a47278ee61c9a38ec6e10ee21b52363c08d009e02d2361c74d01961b1c37546bb8e3a1c8c35d86c30d921d2c87d510d8dca032a87dd0fb00e9442e3b78746a2131c8c3b1874aa20f03a40168172a20b01c4001816a8e5f1b5c3b9872ea207024c880c4af01d143f687e80ca8df71dbc37d50ff8df61dbc37250fd8dce1bf40b547338d861cca87dc00707f5436604681d321b11bde3b886f6a1f3018402080f5030243de03890db8196436c36447098eda1c22875d0eb0e3943d63b8871c8e0b1dcc38247438ee21d0a879c70521e31dcc37141b5811e06d2877c16b00e243b637b90eb8ee21b22874c7730ddd42ae04990aaa1cf1b0c39150e58b121812871c72301961b0c37441b9811e06e2870c22904e906e609581b8a1bf0ca486ec0cb0e5b1cb486dc7710dc1436602a80b4a1af131424750d5811e06e211cc6870d4108de11b82390d05434e0548496a1a3065c0e2495f8426257a867c34d06e14336073856ea19708cc01c50c987520eac1ad82d0a18f1a0c862c033006a16927f2c31905a113ae235848e89c7138c06a84ea9c0338041708fe4a18712f485250c186d6049c0ae5093879e424a85fc093096e0f3c23d50bd8246057285dd0bb1b0610746bd50bba16e361c2108d78a17303540728218a16f10cc20d8d7e880f01b420350b580ce042404050b38e921bf63b686fca1630d3c1b750af81b6038401c4233846208cc34150ad80da12dc20350ab897211ea854c0670222110404050a7896642960fc8568a1471a4c35650a18aba15fa84fc10903ee086284ec12302bd088606780dd0439086e11080d10435426e25984e8a133038c10e5097821e0cf284ac3170c91424e04984b708e5424625984e901a215b2847c2630b7915ae0fc82168acf15ac0728566a11b12c421e8406a11709b412c8038a1131a2c843c52d0d45421622b8540a10708d416750818baa41ca83fc1290266075a83ec133036541ee34586a2a0f313d427b8038a0ef1a8c3368362a0eb0c9432e5073846a0c6414450718a522de2837c32505c5) (ReplayFast.packedGroup 6 0x449e17f9126a5eb07a4090816ea5e7040c0e780b4a5e30f5c34151078a96424a4b3c0590b75208e25d860d07ae11d23cec17307211e163c2879d1296050451c479d827a05144db478592ce27b409f8b228eff1dfc3ce81450f091ef641187bd02821f42411c13f027a208a4bdc069220d255e4ab8099128125e64bd85e712f14bbe04c81caa5db1a2434f52eb8be208e28b0c44922c21132974c5310a214b9e3388366a5cb0f8c2fa85aca5c717c4970c5af0cd21a8296fd2d30cde181296ec6870d3d140e33785030b614b6e2358494a5b3164c2da52d788ca124a96ac35302a60dca969c55d0a814b4605982f6a307024c0489182a59f0c7c32c52cd9a7e3de420c8f7aa59704dc1b352c9811a024413482f8a58f096c1ba52c58a521a8a961c093012219dc30d4ddd85c23772265c4cb0cad4b06049808f0aa54afe266857aa57b0c7c17452bb8be21a8295cc5270f5d387e13185b69b3338b470f81bf1b314ade0a08364a56b023404882f6a5671a2c35052b184be0bd2957c34125514ab61a08364a557023404781daa55304f41b252a7848e446222ac45108aa43c2952c5890b5d38761588d97812238746cb81bf038238aa6cbce1d011a02446cb81bd1b854a8e28f91fca54304dc0ed52958126023c94a479fa5424a8c3c381450f3d4a8e09f813d10494a863c087c102821f4a94fc1db253b04dc1b2529b8b120ac494cc4570c154a5e046808f03b14a5627985549c3b0234048808f1b663ae40e18e1ca5270f041da884aa39f128c8e7529184b60be2947c4ef0aba4212946c08d011e3aec6da81c31c3d4a2e2748492a51315742a1528786920d92942c02d01ae05e2941c51f20f54a062778508a4ff07046e5527d8aba21ea361c6c307f149ee87790ed02d508ee11d823d0d0549e62b780d109cd49de08984e6a4eb022c252872c99fb03c407d8cfca4e749cc2b985791e4d49ce81c85771e4949c608282ed017149be087926d83f203a2935c4bf081949a618982eb24cf08bc167526580a60202931c5f50be231ba634c5eb0bde179c634526189de150a92fc5890b61366e240847f1b35470e8e183f8a4bb14fc22c512785ba449a92dc05902c5449e04d86dd224d49662ea8288a4af1c2436d809ca48f07a4090819a8333011c923400b894e180c18580f30902027436a87250e9e116c22e800b002e47540cc82ba9d0f0a447435129a252026a8b5c04b22d51bbe217850500e61bbc0a452558d7a1b2a372c0610dc9494e11382df224d49462ce924f8d2e1a0a926c0d501a6191a925c2ff044e0b6c15b5249895617041fd524789020b8404f872f8e5e0caa922c1fb025605e2914c4b72451490e303924185560e9a91fc6690d6548f608280b8a4770d541d345658aca18bc35952398166077291bc5870ce948d62c385aea467096c1b74167824a06c20b0c167003e0582918d20d0a2148be2798510a45b1304324522b820e139a914c3cf0811489e05982faa44b19c42d85223820e02e2910c67f0b75487e2ae857ca43b13cc289521b869e0eb290cc4f30a2d485e042808905c948561348372a42706a40ed52118a3e1a8a907c68723e5483633e85b4a41715642a852098c461822903c46b0a9d48160d48550a4070cfc1b252018aba15128ffc6870d4547f6284866b0d4547ee1098582a3f3055c28b51f78b32165c01c51f589e6153a87fc33121fd47ce28d86a2a3e305641b942e5864a0b928f7c145039147b6131836ea3d70b1c30b51e98b2a16da8f3c2c7074d47961a183a2a3c708bc16851e1811602148ee51df811602248eb51dd899a12228edc087010a476610781c6a3af162430550e789de151a007c0630e96442c873910d001e09da8eac08b094e1cb28e9c08d020603a28e8c6d70e89473e1e68425239b0fec8e5d13f00e947260e1809aa38f166c30a51c5808610641fd91c3a27e01ca701ce0d0b8e380a8e0c04f016d46fe0fd812b036115262a4907ca37b166c32351bb82620d3c0d851b98d0608cc01c859704dd46de1e181e5225546d60f7837902d546ce0798049090a027a8b9c64922e6191a8acc5a322b146c6259856ea07f14f42b3503da07e127c254903ca07f415424e903ea35f00d40938129081e172e2e585d10d05438629e8570845308a4183839f05761ca439090e0a35b043c10f50e186f243828d5c0e3043d46a62078446a34f0f4c1e88682a1e7022418490f2a34b007c0b951a3896210228d0c4ef0a81467e1a6836ea33b10fc040519b807a10ac242919980e6465e894809ca32b07fc0bc51938b2a16d28c8c6630679451e0349146a31f161c2d8518d861644328c5c39f06121c0c392918900260aea8c4c39f03d6066a8c3c15f02ce049c1b751858c92191c8c1c59b0c3546061e483f8a2ff18d4074517d82e600d4203517b897a103a8bcc4bd081945de2ca861aa2eb1bc436c51738b36177a8b8c703033945be242809ca2db12c420351378e5a44da8b5c505029145a60dd815ca1f30b6487c51678c3616542d1826ea2cb08cc137516387920fea8b0c4b1081d457e019812d06e209ba8aec1ed0e59452e1a083628493092438d8728a273044427251338996121a884c12302e543e60dd80b4a1c7104429c438f8206087a1c3c3870cf60e3a85bd10907f528360fb821e8e3b021438e477380c6438a35dc0650d75)) (q (ReplayFast.packedGroup 6 0x2c1c62781451451178698a85e098e332e41f38c9698d317942f985f118e1319e6358c6918cd44a601e9128a677110497c5339844a0c3413a51c18202470299bc05121394cd62798550a66707f40b3533181e6128438e532f8b3e00e2996c3cb08fe11627f2c2351fc944a6076912900e138c60fb8e30a657013421485ab07e14ca625c93278a9615b2321c5a108d218521c2c09300d20e141c182370d060f5c01c422d845a0a22320c64101ce190a992c2c705e54c5e34486a0a5f70d0433a4ebd8b8e4bea6ddc1cf016d364627785069b1f18cc2ee4d8d8a9606ca6abc1c3037a36ea6a4c1f102d9350e0f8816a9a830c941e24d199b1e10ac21890488dff07bc37f48a589fe14d23d5c1c301de02723c4c045038205223bdc6f10e0d1aee241809c8b0301140778788860319f428b4211a41a145a007c41101c2033c2c08ebd262e13a4007806700da4c4c6968d7f00d6350c32f8d810b8601b403588a4801f104407080cf09d201ac0348067095208446a08d191ae64c4c0f88d2b001e355c3318d8d1b21003e2e2830101f6003c1fe8011002e1aea108c4110952038406784e900d601a403383c9082e347c98981f11a66352432f806d00d6019c2ee8d9100ba0c3c2e387ab0ef60ff4885821122194c5e75e806d00ce4c9498b8d6aa64b3e8c6b984131b0d4c5e6bc84291afd3e8e20e93169d7b10447d1806d1d7a1aac29c532385c2027a6c7cd8f20554c862fa86a4a63f13a498ec6b50a75108e2118d5d085e3fda211c423082a356a7d1cfa3263201b44984fa388223e8c03680671af54c6e210842d1ad524c6498902d087240ba498c42f12614c6620c8425084640ea98ac423084a107c82f4ea980d63aa2988cd7f082a35ca6bdcd7b1ade105c6c5517583524c026c7c437205d24c6218904e8f6719b41b245e18bc210d421b904e8bc3411421c90488b034c4422587b3082201b403385810a7235ea2c0c44b22ea1ecc6c785811262363498a85c70bc1363630f806d00d61704452c5dd0f56084c45249318822038406780671b1a13a44984d8d8822112c29c8d8ca62f105c6b64d919b22105c6ba4d8d80ce360c32f8d8ca62b01ac0338d488bc3187c225806d00d617742f04eaf8b2616da754c067054524c66b684171b0d1bfe18686fe8f6724c422580691d5e106475493130f663ca2757c44b00da01a475793131e621ece0c082390f6524c6208844b0872109429c80e101ba01b42b7904c8bc31a9449845dd8bc219dc2ee531381ba033c10f50f7807a43da988c44b22e94c3e74c81811e253af675e84310832403275ecff7084a400270ac665054d371e7d982dd1fa91e260e187889b6f36dc75e81c11b8d36de0e181bd1b6d363e70a8437086a363c208844b00da14e4827530d8d0e1aca8e6c46b0c2938562258e1522eb14a44864e1580da363c0338d7b08223852871c0b3092d385622585389b1f112c033841d083e106c8718d8a9a3b0f3422c479181ba033c10f8d1c8f1302748ba8148889738543c487910302112c3cbc51b0af91e466c780dd019e087c3c884c500da019c8e684470f2d473607080dd00d215bc7384f9b802e00148e64e158f12225470a8f9a9b1f03743c880e10ade363a984c04300e647161f890518e321b2a68ec06900ce34726c7c06d00ce363c82884371af9363e20f841d1b1d112e8e287910896385403680671b12107c826444b8f22131422588bca38b1e442628fa3089701b4033844aa37b0f248e247919c2a1e42823ce7d1a76060477c4fa38f4214ac45e47918f2222543d08f9b81ba033c0338213043e34c2742c5df237a17823c8c8950f221e8406e80cf00d2084c10f8e708f231e4444a80dd019e087c3d08213030a3cf270cc68d0c4e1aca70ac0e101ba15ba68bcd630306345a3c8c0e101ba15bc3c84d1d9a223474686806900ce351e0bd8d169a3b01a468880671a5134466888181030e3852688ce2d02fa39a23c8c6ab0f220384067901911fb1ad427447bd83023c6a3c8c78901c2037406785310ade1e443de821f11f91ef606e80e10ade009c00d8d1102c60e543de4d1180d2019c6a38d1d02f634426a3c0692612061c70c47bd81ba03842b78d4700d2009c00d87bd1f364c240c38e851c313e6e034806706f2347247ec06900ce34c49848e708f233e8c3c480dd01c215bc6a3806d00d6019c3c888fd1f36411c33182a6a6173594750817d1c993e8e06e80e10ade3e8c3c888fca61303740678027003605f40c0821f1c6e3a161cc81629a8f0374067806b00d2019c6a38e850302087c7814fa381c2037c036806b0b7e19247c8d0471f463e442e08fa4a08f411c82885c320a5411e2e285c720d93e6e036806b20c6411c2e28f9a8f23038406f806d00d61a4c2ef85e10d6a46f23c4c7910f1222360358069070d1e461cb87898f220ee43c448498352075a3dec21310911e5e3cb821311191dfe3de877e84d309a4910d22106dd4c1e3678749083e0fe400380728ee7184430985d88d770c043b942778d7609da982c67d0d0208fa981c2d726030d541d452ff83f605ca97ec3c9082a0fe297dc30f04ed4be6027810101014bde011802b006200dc83c8514a24f1cf43a9470ba15e1022384c4bf08111b6e07280d5043d066e1cf82dd0db6066c0018013224d1b6e38587090e561b6c15a80050135) (ReplayFast.packedGroup 6 0x4e4e8eb8ae9076a2be29c6c1f3270e4e3461453919cae4e2c9c74c738a3e052a636cc6d18e54e3e16b80df00714e361da8be2a5470514951538b845e16da9c3c55126f31a041d45273a5d632ba79ad2ad173d3c8e0a292ac9d63147c0a28508968f475c3048623168d396e5938b5115be4dbc83d4e5784d616ea40dc0930072019c036881b1ca3136c2234e119ca21ac47264bc98cde141a50ac1f501d1284e1208368869305141b241f383e60d223eec5b50b0a182a1d1c14506d10d26470800126f64ddc2319379092e13140ca82ab089e0d24274865f0cca1ad47c482fb04823c8c227937307461f748eb8a152232284a50ad0df23ca2f123eec7dd142a437c5e483e51871285688c8a149793051472b86b11ca90e8e72d83a323ae437c4f643a3968a2c2c9c585f516a10d260ca82ab09b63c8c18c91bf032a0aac1a483a3032a0aac8eb9387028a0aac0ca88a9105d0e8e0ca8f35028a065479a88a917910d262e88aeb07460cfc1a48adf07221a5441dd36f1075206e007881a80030004470c25f0b79000616181af092e118c23382ab0126113c00088e12719342e8eb92091961000616181af092e118c2338093271e000427480cf24e531d628e851f18d528ae28e851f23ae31aa44fc51d0a3e31d2417d1d7241230ea3eeca2b21be3012000c497105e131423182ab0126113c20884dd206e006c9bb80011d61017628f890c800301b4035806900ce01747c487dd113e051410790df1c2238dc7148e2f1a1614840f8830d095203b4000538f898a118c1558093089e136c26f86b5206e4dcc3ee90df113d20be16181af092e118c23382ab0126113c417938da06e49ce9398038a71727c457e8b451616083c1f28f289e47397479191d723ca2f629c4c25f0b6d4e1e8f28a12932308244c847e3841226523eec7dd23ae1f8a45dc00f1175238647491d711c11dfe3bf8e58a70b0514454c20f0389227e44f91d711514e0e6519381a3ae327a72dcaef15f22c042fa8e5a863308d418c82d6979347945e4537f828a083c716537d887617729bdc021003e0b5c07181b0a6f3034c06882d7006606c29bbc12502c94dd61078c42a6e7147428f8c62a6e314744cf536d828a1432939c11304ba0bea87ec33505f507ce2318467091a02c405581f2a06f0afc0d680e883e70bbc04a81f30b7a0654155844f206e475c51c91d9183140de51e91d918393c8e8f28bda9cbb2c8c8eb8b2683e70bbc2de81f29cb338d472c85771cb907ce04a8f2303e53f8e2848f998ce60d9279ad1e514293c8e0ca82ab089e3ac48f791e5142a475c5094eb1832a0aac049844f057e06b40748eb123de475c3ee4eb1a3de1f8a754d1ff18813a9e18d864683e70bb404a854d032a0aac22781f3006606bc16b831b0cce3a9c75491d9241227ca754d20915fd3a9e4f88afd041e3a9a719c51b1c6615cc2bc92730a0a38da719ce33206615d47914ea7838e27c241dceb10d0e3cd22e8c60b0ce216241d18ae883e70bb41558093089e07cc2e88667107600e411d82bd058603a40fa86b70d2a1a9c3499273206e103c1f28443160920ee41b9209107517467c4831b0126191c35a8ea70a6e1742753c53724e507ce0b282ed05de0aac049844f1d4e4db40f981f503620afc074882f905e475c41b41f38556024c2278e3303e63aa401c823b0d0a1a9c3338f358d463ac65a9920916a1396e96e8b0083e73f8c82e803903e608d416191bf1d6138ce2828e5b0aea38ca758cf3520ba3fb472c90611f323ac407d8303095a018c1bc811902f643f29b7c51f0a4225b29b6c0931d4e0c6c2e886470d6a14da86fc20f0b05174618d8fe3007208ec161864b0ba21a5c221903707ca2c1281bcae907822b6a7f1c06700da20bc22283e510353a9e17682d920663f8c7538f8983ea0872753c30303e605947298f23078603ec9b680391d4e08d481b8f89095a437a9b6c77f1ca53a9e18d83c3007203a411a823b03f63e24753864b06f205ec34b897083370c0c0cd50f383d643ca8afc12322bd00460258010a62f179c98b530781f24c1a93cc4b324f146be25f91aea64719fc1d450bb898a42ea3c4c11b0f114c6602393229f4710947d14931a63224c296fc62325bd05be0f8816ea4c7179c931516f81e645ba8e4c0452391466e079919a856b0c2415a532d89364cb2994c1fd265136360fe8d8c8f5701143d5536b83ee05ca97fc12b25fd33f607b8cfca6d3179491a5259863a49623b7c0610edd1da60768768a6cf0d3c1d3454983fa1522841c31921054d369a680b690074d9c042808905ce200a9b3c803048e238a9b2d34b26ba02e29b1c05704dd4d8623b8475006e0f5490282d4a6bf0a74333535d8042008c9adc2d101ce11d213bc5c704ed4d663378546a6af06a42a9535583524d4e2a8868107594d469a680b9017a03549a18476a69f021c04491e4a69b008c02a921908f14d2e06980d505a200dc23a534989820c6c07453478b1a182a9a2c24705cd4d0e0d493348dc30d541c4414b8be21a92008c5050295000637080010022470a9a0c67f0bbd4cfe8768072a67b0d3c1d44f9b820e02ea13bcf9b04ed49fe197826e9d830f9c92f4d579aae49fc76049d793ae26bc1f389bc8bef17cc2f685f719e142ee20f8d1898db189c3118c6c8bc3178485d47678bc2361c3b38d8aa62b))) (q (q (ReplayFast.packedGroup 6 0x292c5edc44f2765292e6548a4b271a2fa2528c2ab149a29445ed8a3d17e7065c8f24a51996e29349c58319217e1ad45f98a5114b608e42f385dd14ad2fce2278a2b217e2ff45f982390bce17745fc4a4d97d62934655938d828a448a9c5c4bb063620ea9acd3590c1517460f9814b0ba232de57482d701ce2d2e23d8aeb87ae16d2574c23d27151746155844f1cba2bac8eb85d115d22ce40cb89ec95d72bac59e89f11457065c873483b85ae00dc23d438596422d2c593414b94560e140a582ab089e20ec65b938d24124ee496c8cb4a71b482465e4cb78556113c65d934725b232da41dc83b145607cc1c2814b27624e329dcc5eb04714ede19f8f44a763147c8ff538d857e0b0c155844f271a48246768a5b028a4ab45dd90e726070654981538d889e33ec9a392d919f120ee51582ab089e4e345158385089e0aac41d527383f604ac0d94d0b848216ea639c11109d1052e1c28a2b03e60aac22793b11a16052c65d92731979052e9bf814b14b631cc528414b828a4edc28f92810296337a9dbd3b319d94ec65a393b0a76b4b7c5a053b196a22d145a78c73164d48468eb860b14aa19a490853818f661a82602c19511510e1651581f3070a035407284af097623846024f45832a0ea279bc5932751301610e82ab18093cd610781ca980b42fc2278c051a17342c90491d727663382602cc051e6a32ec6558a3d183a15741078f451e6e193c7a14f35a7024ecc52681450bba0a0c79a539d8b0e17942d65381a6fe4ecc6198a4d19be339410786270bca3d1a9bfd3b319d541b6277850a980b301472e4e5f964e30169d98b3c96974b7c594494fa6fe32ea1c2c1f3145642fc155844f08f63a9c01a802307ae05941c2848d129e16d45a393a91cbd253e262847b006a0f5c1ea8ea705860afc85f8b4b275241b41758c0509d203440d983a906aa253a602cc0527021a0c356835508820a24153506d85f60cd42748c0520da4e0634a894f929e3cd2836c6830d5a0d54220828905493016355939d08912d2e57e8b3d13e21574107857e870b11ec01a802302ca0f5c75390bf0556113c24b82ef0b764ea49c090bf1d4e11ec1eb844f07aa00d4011816505de0bb42dd93a905562d2c60282a120e60e141aa869507153016355821b18092d2e5a28b4b169e2cf431385e50aba41b29d6c2a705d60a929d4c6930bb14e7614d829d05f54e065a38e5fa3ae342c9048ce119de294c2ae862d028a397a9bfc62719693f767ec8f0b0aee3f72637c6230c5a31ba9b8c6230c5a32da754c55d193939662909370945731d45154e558a52312a63ac4bb09ae1d9e19b86668bc317843b34b07a3ae2c1a515c337145530164a78e59270528ae0f9847b07ae16d40f986b518ea3aa41778e55089e0aac10193a708f600d4011816505860afc24b84c509b64c0c60293811456160a602cc0527564dcc2c14e5585de11ec01186b5006a0594227849709b64e949ce8e55089e0aac8eb847b006a008c0b2937f147232a4107855d1b9a3b0c0e08e36a6ff113c15591d705860afc981937e9cab0aac72a82ab14560b0c15f82ab26064ec29cecc0505860afc981939ca74b113c15593a69d530b0c35a8c75057e0aac22782fb012a4eb41019303274e3aa49d493809d533aa49d593a514894e9e9d38b32a75b113c0f9847b006a008c0b28c750d6a0bec24693aca75f083c2be53ad85860afc1559303275a4ebc9da91d726fe0ee45c8537f87364dfa9dace551c664ec29d9c4ef25a54ec68eb8b7120f630f29d7cea9273b4eac1cd939c9d533074620851f1d514eb656f93ad23ae4e6a9d6d1d715f12b7e57e83b915bd4eae1dc8b92a753475c52193a5828a072a9d1c0ff226d4dfe9bf93a1877228129ced37f27394e6e1dc8ada98eb0cdc63a4e55a74a307263ac1f3032a4e6c17d8e5504be0aac22786b52742475c24b84c509b631d49008ca898eb31d486f93a29cb338cc72c53a18556113c9d093a5a3ae30629d0d1d721ce30ba72ad3a505f6065412f847b006a008c0b2844f092e131426d86b51caa48046554e55980a227c86f93a0980b288c61c8c1d186630140a2855d07ca39529d2c47b032a0f5c155844f274a16d49d3d1d7165d4e962278b2721ce2cf29cdc1f308f60e940ca83d707aa0aac227809505de12342dd939927364e7e8eb939f274a476451c53a5a3de4e8e8738a4aa73f4804617539ba7364e7c8ec8a3ca73f4e6c9cf8666a743439c526539f865a49448f7939d8772281a9cdd20118654e6615593991cba475c9448b38a7332c9c59e928989de4a220f9d39103e52fc68eb860917ea18845f853918126119c0598e572722076c2a884fb27320bec1178059271d4e6618982d70042058a9c8ce5708c6119c0d381a301664e449cc82faa723024c9c85399a7260cd489d53938052037c16b5391845e09749c74e5783524e1a40dc05905f507ce0f985510cfa13ec9c3881b1cad4e3659392091651395e23382ab0126113c72b93912701395e5ed83b51839206e0f993870632154427d867d0cf213b423184670126113c9c6881b1cae3a9c9c89392a72f0ed45f253958c464c329c9c2ab23ae176c904934719dd395e233809327220aac22791d70d6a395a758c3b517ed395e5218eb119a1206e23382ab0126113c40d9391168d206e23382ab089e4e4c72b938b1035) (ReplayFast.packedGroup 6 0x23a69ae8aeb08ea2ba48574893a5464e9a3e8c057016d14ce35a87d1112623a451b88e90a662b5460a9377874e0cfc1b1824105e64bb618f9211841e0f1256acaf3074e0d541dc8ad495b72b6c56e85e725d947f614185de91d314cc3bf88e8a06f09042de477f866e1dfa72dc62d15f531d60a28a5291d323a49d88cda91d314cc3e88893089e4ec463a8a5511d228d263acc75187a23a46094c7598ea05144548e39832a0eaa63acb49163a23a61f3848b11d2497a49cc107016d23a6120809505f1239e19b824105e514ce16185330d6a24e41558bdb25b2239c4748e3891cf113c9a388e71c7131469628c50927314cc1618c75276224e45ed8e39812616d42de83d704d600e2719c24106c5389e1548da5a3820bea654ce271c7206fc6d24c758a660aac227860b0b0a4e225edc4fb035e15425a1c4af08e92c1e5a293471685294e7cc850a8a670aac22785332705294635a8cbc8a671ad42994a2b99964d1c66645338a660aac3e88893089e28ac8eb8a510a3e336a528d1d714a205148fe8c9907ce1432528d1ff14b528ae29987d11126113c6668a2b0a3e3342515c2ab242233440a291fc8a671ad429949eb87ce141a4ddc35524a114ce22787d1055639745ec891701264e1c4dd84af08ea00ac81b810d09c214cc583852313d617d44988b1707c235ba4f5cbd90a3e4b724ddd387074a153422787d105561d9c30f84bb065a11d492886091cb5245e1e784b708e923ae2579392912706a42a8935309f60f54161847501aa039485780ad14551f46000935500b91dfe12f82f2844326ec2de405d80020174227923b04421dfc3dfc3b9171d1dfe60b87798aba0eac0ca85448443000411087bf00ba039423d886f006a008c0b2844f0efe1de23dfc1f507551dfe35a8497012a48ec1d581951c6647bc8738a0320f6293a3bcc05d0002113c1d5819510de125c04a90e713d6476457b422180020eac02e81b3006a31d423d405d80024d4c0d681af032a118c233805d0ef2224c3e887bf04411de6049814ba1fe1de41798231074d017600093530d6a052c00d93770442123402e4221866e0bda02ec05d044214dc3bf486f891a199417b414b812600042319353035a06bc233814a8f7f02548ec4779a1fe00e42e8c0b105ed052e87f82f305ee02c41278038800300043bc8a530ef200040a582ab089e1efc2e88a5111c6475c47545d18f7e1de42e880008f7f1de4000814b089e1efc6548bdb271a238a3dfc91717b623aa3bcd3910003052c00082ab010e1de49bd87bf23ca21ba9bdc08723ca1f123dfc087010a47ba3bcc7bf23b6205a3bbc3d5026642bc23d400191c200040a58087010a0aac2279399273e245c9d988ea8eeb03449bd40018586052c04380850126119c9c381af000202c401c87770ef247bc3ba400180024e1a5f8c4af0a2213d4279847a905f1a6434141f383e614e44174beb895e13a20f9c1f327a64e2c26d93bc905f4f540f993d327160c6485f82ab089e4eec27686790cfa178c5f5882f076a2fc25f5d2d317d54eee0f993d327764f0c0ae8512a7ab07cc9e9938b0a2213d423d84d727794f4e0f982bd167a4f0c16180b3279a438c257847b07ae024c83c93d10d6e4ba435384e90d0604441d281d8a7a31ad49e7c4db0a714f3604993c6a797054401c42bd857a0b0c04981f3167a4f0c83c881b27930d741d453c7a0f214429e2c695072e1ab29e1c02301624f0623d84af092d4efe1048582a77b125c1768666a72712ec3b349919322287a9c7c023016211ec26b84969cbf12ec33349a38a5214b44d142bd858607cc59e80931cbe41e415e537b8366035401a847a9cbf007c0118b938366039423d42bd83e60af423d80e50366007c65b42bd804632da0f9c09309e6119c231855103e64e4c5c980b3034e068c8fc938f045e0af417d80e90226438a583cb07161532de65b881a972713cc2a88b93196f049428b4b9389e615440f9937b103507ce2318467012606a40d781f309e6006c40d4b4785de0bb414f483b826e22a240dc15d0a2d07ce0d782c309e640dc01c80ab092e145c089881a829707cc0a580b3172620ec9dd90d5277a076a528cb471cbe0aac2278cb7016629429ded25b02c60bec010831305ad4eee019803505ae4a7e073847a9077038c072883a9cbf2f6c5f5cbeb076a30ca5a3ccb70556113c5a38e5e97b32f645a84cb18c5a33725c9c14b03e632c42e8ca531726174405982ab089e2946528860b0ce24d640ca929ea76b19cc2a3530389ba03a259ec02b16792e4e16182bf089e33145ed8c1d077248049818b92996307cc0a5844f14a632c46548bdb193e4e3615591d69953294c155844f271a4ec48eb8ca8a71b1ad42278ce1a3ae338a658c1f3029602cc2e8844f1962480496981950ce64a7a658c6b519562fe69d88cec97eb19cc1b14bf3866e0bea5f1d3b516a52f668eb8b48969700d401181628ba3294c2e84b3d81c211ea529d0e3149b12bc5a54a4b87ae11ea515c21f03b11746155844f1cba113c15593b3167a475c59c414b83e6052c155844f0ba2292c5268bd9196e475c9048cb114a628ac5fa4bd98556113c65b8a51a3ae48246704a4d829617445268a4505562fcc5f14a4d83e6052c52685d094970aac2278cb714a2475c5258bf917b22fcc51c4bf9996e294422782ab23ae)) (q (ReplayFast.packedGroup 6 0x4ec45a0400180da000402e48eb89b6438a02ec8eb08ed000602e800118a30cdc9684c19a7662b0a5c4cb890772303a602c3e70a15300616883a6964709249d98ce895e74ecc6714adb848e4a9256ac33f07592abe33d867f0bb1200e0d983aa8e970ba42448c050c09158e3b0874a8a6741ec56d406d8ac601b472b8a36812f187c333406d8d6a200c2b1844f00da32f412492d9197101b6299809701262f6c0368687155e4b146294aaf812614cc04b8bdb00da2aba40ec3c5103a0ba2557c44f0d0e09242da859318a12a2e1b18671067e490430548df8d0e4b12401c6b5100520760e183689007113c29980970ac6200c40e8a8b1842113c6518c9f048e4a942fa8c0109b6306412390e50c3e2b54333481d889e14cc04b856315e6200e58f8ca3103a2aac28d81bb1006237c6598247254a497c2168b2318ad237e72a86870d420924326841109b6083c1e283bb077a0c7c19186670c3e439498688df0bf215843b1910c903b20748ff8cbc903b47fc6598aaf21c9158e35a85631cae20749d8844f14b6092496c8a5880db01b4515c5b503524c8a411c6970719207629980970ac6024c5ed81bb00da4ec451581451046113c35a8c41180e147428482490ce630fc40e8366904728ac2b181450a66025c0498bdb037601b435a9373041e0714411850898fb13b42a84a2ba7621ad459b406d89b6125c2da86c70cfe39440368a2a9647136c24b86c708992c662c98b178d2e47f2515c4970b6a16f433e867700ae46e22b1d3b10ac628ac72b8b1895ab125c18f809505d128ae9d885630a66113c58b8a2b16462b54123844f0d6a475c155914b2476282a591c6b513e92c5e72b8b1694574e349aa48e9820a199a2b1c53311d2158c9518a2b1646306e12383a296ff1ad46204b238d6a2b2a515c6b519e5158e299809711d2113c5158b231836475c15581450d6a4d4c2b18195048e47bc92f8367012a0f941a0849709b62dfa60dcb23028a4ab435a8bb29647113c5918bd9a3ae2d26155923a96471ad46684acf86d20d94339866d0a1616ac3504a2ba54623a65998a2b0d6a23a4567928316012c0e19d914491d3113c47490e516060ee45714b038a3e2abe1078a518d6215f2515c6b506aa113c4748a19a482475a474d3b116911a261238a78812f23a49aa80970d1228f448b844f049228ec50c8a3915d611d425784bb14c128662278a3d049228ec48b90e50c3e17741418a19077227fa344c097122e14cc2278a2b1562320404c8a5115d611d425784bb14c21ad465a8cbd0d12122c3518aad047210b46294a518a66025c5158ab11902026448b844f195e122c24483e3098a314c5288aad8d0e1a8c28d84429457025c47489170a66113c5568aeb08ea12bc25d8a61155e092463f80991456306a557c249155d2ab604b8533089e245c5568b03089e2c8c63e824721ca187c64c809909122f641744c998d6a320a63ec6b519652c8e35a8ab296071ad45954aad96061a1c1248aad18fa02642458489098a326412390e505d2187c5914c998d461a8428d842d0886313a63ecc7d18fe091c87283630c3e0d042ee828317012ab61248aad155e439430f85dd15160a0c1dc8a76980b187c5ecc4c516470c7c3334b0394c62c4459180990b12439430f862d164a122497284c516060ab633385dd0526111a04bc8e926aa025c1568a4496331ad452d42ad91d24d5404b8917089e0ab45758475095e12ec53086b527622c4e1248a58855b14cc4749355012e4ec456a844f16260ab458bc6b514a92c4e35a8a3495ab1ad44f34a65848e452a156c3e723ae122c16f8ec0812f23a42998097055a1ad49518c9914ca2b2a535c3d525e10ab62278a6b055a2b52534c2491591299604c91ef032a4d4a530ceaf112717741458666903b09047574097812e23a4299881c904713b40ca8550903b4a8c40e81450d6a4d4c0ca91ef013222a4609481d828a158e35a9353180a2a5a04bc533012e2994156c44f1626026424484c50b6a16f44118241257a199a124c58d0c5a181204bc0970a66113c12482ad07ce122c04c86b514d90ab635a8b1c84931ad45a4409791d214cc2278893073a29a415683e721ca0c2c2458ec10132025c113824924a50ab6534844f112602245308af1055a4394317881d0c9a4d4c0ca851f041e15f42c1856323b24b7407985f5226d29a657c8b1714d20264515d353032a4762474c533163223a45158bd919460aac22791d7012628e49b081a901ce43225ecca2b0a662c6447482ab1cba32b47f282ab122e113c5ec4e5d889e14cc1558b1911d228ac72e4cad956232049ad8cae97b3475c9a38609195a187c2ee4b458d2e1b82515c533163223a49b28fe50556245c22786b514564ec45a28a5b193233cc0d481db07ce154409b84ed0a152d168eb860b0c1229542c2858d0c3e06a467885e3160f19e42a84a2b8a661ad458c88e90556113c5a28a2b1882475c61e4a2b8a662d1435a8b1926ba06ec0b288e90556245c2278b0714562b2c64c935b19e528ae107844f0556475c0a281bb26ca4d2c7f28a2b1f121ad46ca8ac701323252515c44f23ae245c2a886790cfa0f5451584750976178a583cbd915aa475c304860b160e187c2c293a8a6b7091c04c82e6968b14cc58c88e925464e9258cc033006a4d6a56aca6b168a2c641f380990915) (q (ReplayFast.packedGroup 6 0x2eca3baca4d1cba0d6c3ba4779889e0d54929902b0eea1de43d991d7055629a41d68247032a1d2c9da88e9849233a23d9c24919e11de634b859f0d051dd65748517092e07441d6453380020884036844f0a661dd49e98a590a2e04dc91d877911d11dd622791d7055629643d980930a22145c09b88e91672125c02a80b501a61dd48644b398a3613142ae857a91d34ab45d647b3889e2f623bfc055020a02d2299c06d0442000429993d314b2145c09b923b0efe4ab45d94533844201b43d98cd0844301b41108479004600dc59e8001241e4f32110c06d0a6600cc01b847b01ca08841618c51100508860368533006e11ec26b8001044223a459c844f06b600dc23d84bb217e125c6e084ed0cf219f45fc92d3167537061ad844f0a2e07446e04b39806e11ec0738093089e094c59c9201032a43225fcc5e315f33f941d34a618cfa19e45304533800201b459e8533271e2be405993cd27a2125a57cc001012601b459e8533271e41e49e9914508f600d440d4533800208840368b3d012623a472e9253253e2be49279079279a146c2c48e5d17f214ca57cd39b15f14a7e25784db09be199423d802304de0e6c04082a897f347e459e90bf0126113c24b851702a2074401c83d717f2187c3024bf997f20ea2929cb3d01260d5481583a9244a41e4927c0af092d489624b81d10a2d40ae9e88bf09cbb2cf45268aeb15d2125c23d80af228923a6000822100da113c3d98b2f21ca475c30f82ab1cba296400087b3165e23a45f884db0a364b742fa907b15a13976227822100da1ecc5ec8b2e844301b4110886e962719cc969486f88f20f543ee800084430884000844f23ae0aac43787dc95bb19cc3a54a55a4024b4c0ca866f057b2c4c1d5422180da0af4000822114aa4f4c6284a5580da000456e90bf0fba13d423d84d714a92b763438ae915ba21be34083a68443000459e90bf012639749c793d310de1a1c52a849704420bcc12b907915b939763d98a4295d32bac94f8ae894c30a142f142bd80da113c0dd82bd0b12298423b847901ca00d45c94dc1a71a0eb25c9c80316270aac3054a6180020af40368589089e182c87282ab0c3e2984437876694c3113c872861f0b12182c15581bb14c22964474c4970a2e015447480b494c3483c5f84a598d0213d427b8b93075d1f7628885170a3604dc0a542bd80da42fc15e847708f206ec0728035100612bc3ee8a548fdb19bc84247dd8556113c3ee42bd837642fc00087ed057a21bc3bf8a558d0e1a8c28d85290886316a516c433085a108481548b38cfe0e9a420c4970d8e111a3f6c1bb217e1ecc3f684db15591fb646f8c5a8f672934575849708f6039c06a80e515d202d400f88028e97025c1b3406d8002489403692d92686113c3a587ed16251d2e96c8249187d094e2cc82530b6d052e3d986a280db00049a1806d09e615449128841089e22cc3a5814b14aa279c516824714c243942f4861f14b2452c5058283196f42b42ee4a55985a1fb62798551032a1fb23a5c8b30b1200049a1806d09e615449128841089e295451a8a2713ce091c3a5925f090a144428d85830426254a52ac00109e64d0c5ed8551116601b4912884114aa304c54b8099048e4d4428b821b133205741048cb694ab0004912844f14a932de4f68dc094ab13cc2a88195249d22ce9128cd0908306544fa8b010fdb083c04b81c483e71a5c1418390829732dc26d851700aa125a04bc1370a2d01b6912806d08c6119c00084f30aa206b45ed93430126113c0f9886f02961fb461e88b3012d1fb6049844f26ee29543f68096829721040a549bb94a247fa04bd0ff012e4392473c35b074d01b600084f30aa206545ed9343089e01b49128e5d187a162430590e5055618b44738c3f13762ddc28b834125953976279844f1cba493c1dc8a0aa49f083c45481370a26146c2be8cd10d62439272ec4f3089e0d54920924e93770d54279869713761a0c23a859f01aa3974857524fa3ae4d1c3058cf10b0a493a912ce5b0001480e09b9202a3fb04dc90e483b8d0e1a8c28d883b24392056956881520f5396e34384f315bb1a8c528c51b0a21205609b851b0a2501b6036881515f2245c22790e523ae187c72d82ab155e0e9a40ad39b122e113c87291d70c3e18b415583a70cf619fc2ec83b915b901b6036835500024d0c5ed84f30126113c40a824914a22bea72ed34d13da0be2036c355000213cc2a881952686113c5ec806c94a31a5c4dd868308ea167c06a8039269a2fcc4f6c4f30c13016428b406d93da083c1d388a9055604dc30485130a362942000c00119461ad40364e5186aa1a543414ae995d20b42036c06d25b200042278249194101b6000806d1ca2397465351b986aa0eba72ece55089e39728a2c09308c200e41ae83a69cbb162430582ab0ef139568ff852d136939460008c9e9b2313bc6644cad874e2fe633d85d880031ad4000806d089e4ecc5fc4b23a44a0d8a000c6b5000129864f38adb14a900060368001217e2bac23d84bb08f2135c530844f27622c8a64cc19505560eb259dc24916752d163168af38d1a1aca357c3e10a3a364202ec28316890006000806d089e017464c84ef27622bcc2c490e523ae0aac2a090e70d5e065456a8674993342fc22793b1158a2bcc12390e50c3e18b4674914b0bba0a0c5d6405da766) (ReplayFast.packedGroup 6 0x295c35b80012299295e2b38a5701512c360b98386815302a4556c5970b6902a6589808d015e02a4586848f09d203845564b0d962602bc0468b3d155b094c5a44a5786ce000424a808d015e29162da867f0b32165c06fcb4901be3002511c58d0c42181a1b3cab906cd207e25c856e8f67177c2ec82810c8d0d9e3d9881f06ce0d3c0ac851725560dcc27a84f704da422c067931314890d9e51187b306ce1226298923086cf1ecc1b386b5103e20ac2b384e309122c14474c4d10af5122641588e914ae1a4c85f848894af2c6c59f8b4f161a115c55648e996362cfc5a78a81169921be311906510571574596481f8d6a23a4108848f092a055c40f80a925d213a40708a570b691ece1b3821102b21ecc437882b181f20cc8ff4bf996362cfc55a8b4e97c720cc96e483781be0b42419c52d12c920ae5a88b41163a115c5f1481f8d0213d41d481d116251ece2b3836725b21ecc2da867d0cfe16642cb8517075211e40a8815702b2023c01c90af01be20ac40f88371066192c5f8c55d0c5a115c82c4a45817207723d9ca450f661dd42dd834f04b209b40ac83a90eee145a5ecc3a90756024459d4bb3811e02441d54b938a5a14a44cf4b89819a035c5bfc21f252d2d2659d8039034a0ea259dc35b06ba00e259cc68b16d9295e2cb8a57011a2c4a1c7c1d7071e076a589d3c109292bf608384e895d30c4c1684a6987b200e2437d20d0a2e21bc534849486cf0d9c55cc4f3252a4d0c0d4855509721e742b74ab588ae2952518c45725bd20ee29591fa8fbb3e642a1465b8b1a18b4921436790761f745188367198e33143118c85156a133432d832518450d9e1b38495011a02bc2da88f714ad28c696c86b519d233b42c6862d14621de241dc7dd06ce2ae42ae8ae91076295422b8c8b0c461acc334866b0c0e150c575c2ab1c7120ee66c855d1076150c0ca8afd099a2baa57ec55d1076150c0ca857b0a364de42884aeba6022e22574c48f092a13142bd851b0a2214643408acb83a20ea255cc55d25b21ad45228ab914aa2d1422b8c96957315745bf83b917760d541d481951076150a558c52d13812ab6264905495271a5c14185930bb52a2e28d8518907713b4339883a9503115c1244a6983a228f252bc67d0b32165c9e58516948b125451e81d1042128f699185b48fbb47fc3ee851b0cfa14642dc8137142528c65a486069447146c91849f18bbe176c25f840686cf024c1b384b9265215b43cec0e321910d9e1b083668913164c3ce43678eea12244f89343089e092452a8a230c4623a430284790b0a19c41ea8517026e342c1b34a239756339c1a085931a160d8a4f8c5470d6d20ee94e85168f6719f441d479d9e6e177c25d831d0c8d151e34a8355074e0ea47f281a1034a1e72244cab90eea151c24487b313e2333466c8c29048e452c83782ab144646e41d18a069447452c9d89369032a336c9c28a070d2a295c14183970dc127c665d8ab1147a32bc1238c1d103b0c9440e42e786ce0b9c04a92a08f67395c22787750a8e328c3d98c19276630cc9d98325078a084c4e747b39cae1eca4f2c0991e69271e19292108913271c2a38775089e27c45228cd92762245c22789e5028a288c5498489181d288e10781cb1572026464449e593ca288c52d8a31064a133432d861f0c4e3cdc52b4a4599762ac46408a3d0913133404c848893e31dd42a389c71946336496c89f1148a30a410781cb012a125c6698ab9098a29863138a19864a196a4f8c1451489271e72b87750a8e113c96c87b313464ecc66249a3995626ec65a47b3a6fe32ea2a3c54709e615440ca87b30a8e4d0c522499585c20da22a3c775132a268c2a385170a22331428d8137089e271c974855d0af633642688c5e938f2b2c679824716260d9a2a3c44f0a8e33124ddc55d1c31268e662920d0a2e04dc2278f9925a526563ba869b0d6d23a6906886f8b6a20ee28b867f07ae0ea423d812501ca12bc91281b29007091c97147ed80aa02d23bac77500da2cca3bac06d0eea1ad466d47758fda1dd443747ed80da00043ba86b519b626ec35a84f508f6135c66d90bf23fe2ab44d147758d6a1dd23f1c20903891ece3d987e3027a26523f1c7e303891ece454813d138d1dd600084f30aa206549a1806d0eea2d4457e883b13e11dd60368001268613cc2a881951cb6296c62088a9027a276a3a5c5390a2114ce5328bba80db1ad403642ad848e1d2a110c55d198101b61108b3700da0884299847907ae0f54011803708ee12ec2578b3d217e000422787750f664f3428b85b50fda0aac15691d70c16163467847ed866e0bdc0e883aa8f6701b4299847708f200d40728221089e200c15587b323ae338464a8b930aba1fb23d9c06d0a6611dc0728479006a0f5c1ea8001089e16ec1208517026e4b9c5c9477580da14cc1108479006e2bac23b80e705a20f5c25d90bf089e1dd466842ad855a14e23baccad14d2091c5454533844214cc59b454789da4b4a299c5330a8e438c00093cf17e1151e2998001044201b459e8093089e1dd434084f508f6135c92790791432151a3bccbad077230da2a3c06d000213d423d84bb0d0213b411090bf0a8e4b645308a4c8a8f01b4110844f0f662ba41d681950a8e23a23bac44f0ef21dd45268a5916261d2c1238a9707722a0252ccbad14ca2b12526cc3d0772))))) (q (q (q (ReplayFast.packedGroup 6 0x312e015834f1895313633e84f513e129662ce932e948b167c72e402b94b231340158a450aba31ec4aec52d12b931ee12383a906c631960ca8c558ce6150a629d07b14f100ae52c8c4d005620ca626d1ff14b12ac69b78b1e948b291455c8a59156247fa522ca590d0e2914351851f19392b7628f8aaa812f091c04b836894b32964173854700562cdc2ae83a9032a2af42a1824709da2b72625c547166d29661d481a90a8e3322015c02b01bf0b9c9d88a58805705641b9826104a2295c6258a570056037a625c26104a2305e83c851695d70944130803895b71a5c141859d0802177a52cc2e7182e47fa479c44f0a810b9e17385338a8e000466842e78a8e2af447985471896313456d833f06aa14cc52c9289032a13bc2c4867514aa2bac347860305ce2b8a56dc547189623cc56d8ce919d92b6e2a38c4b189a23cc629865b03760ea40ca9289168230dc1238adb24be0f941f69241048e4d1483782e30bfa03c404e86d70ec9314e55a8ec1048e2d02626cc4b11ae0d3c2a38ce91991312e2a38ca696a33f9415145338a662d4252cca591681311622d8c338e9e1b52618c0ff0ca60c1486e4c1d867613843334c178a5a26ca5fac39517e930361aa8af90dc1302605781dc97f3115c8eb4bf582b20dc2335c66b0a852bae2ae923f15d52e7e2908b3f82823f8a575d28915d6181a59ec14106d11e761cc86ac8a8f1e7454683b90a8e29e23cec79d032a23cc35a8b3d167e0ee42a38ba0970f15746634b3f967e0ee45c385430cd61acc3118547173d2e1e1928dc113812cfe1928dc115bd2cf635a8c2b14be308c2a18c290cd6396a570c3b9175d21be3118b1485cf091c173479d90de0ea45c492030f392b7e2ae89c094bf1574611486f87520d3c5c4835d06aa1a0447985670d6a20ac1d590c906260c6c06980e301ce087c4dd92e909d22b7c43783b914be2b84593c623064a3fd2437caff15de1344437479d8f3a0e3a590cbf50a852c562c48606962312e42b44b0b89aa4c0a561c24706c5299e2f4923494c305049564a4583520ea251ec2471d8128ae8d3840e9377075c0ec892180aa058a481c9bb1895000600088f38352395c64583a90d02207e40f855491af06a499e483781ca13921c2c12f02e90d9e088821f04b3039427340a9864a3702014c44f21ad0006054869b00020d3c1368a57145600a40158836815302a466d8903148a2cca054c0a912060d9c64b825907090d9e0548367070b248400043679206291458a83670d6a2cfa1b3c623099a299c50c8af6815302a44818367192e096400086b709b6123c59e8a2a84b328f42da85bd011e165c65582591056112a1b3c367070a000446b88f31455235e1c280010aba13bc515908511ad0e164818367148a298435a838494c313bc674835514c21ad45fc4a618aba421479b8ad2948b0d3c45d49b5897211da45dc39923d91476257847681531474054800106ce22ec515451d815200044da8a450a3924864908a2a948b003c515c34f04da295c656483ba1d21d1228ed3b118c90e165888b21164e115c1c240a98a3a1ad4054425984b220ea28ec3670a3a28ac63d8c45181215744dd89a3135128ae28e8c850a3a240c4da8af1077233a41aa8ad2936b0d3c67449a3842615f228ec3670a3a268c4da84c913763aa42bd49bb8a5626ca4dacc5308ae4b7c35a8c5493470d9c48189a3069e0ea40ca92890a3920ee1a78a57106f20dc9b3451d86ce147441d8c168a3b147462c426d82aa09b41b9451d86ce240c4d183e10a3a33141a78a570a0e13b4286813706e609b40078cab0d061a4c32d8cc293472cb44d18b2708ae1ad41c249a38d5e2ad4585490386c2240a41dcc4d136a132441d490394564b644dd8903148a29841b38ac3198618b42c6860705560eac0ca89a2958729542ae8457168a30341dc8b8694c30d9c1aa9301032a29846478c310cb6339c5608623099a2862530ca550aba4a2422b8b4518fd291664b8a3d011e29124ddc6b51901268e4d18b990772308a4d1ca552512115c60483b91701240e64083671206268c2c98c1d032a3e624d1cc810b26483472849038d6a0d9c5618903134629844dd81952646342a481cc97147a023c4814ac38d6a0d9c8159301032a268c530d289192233ac6728c3315861334530502b86aa295c64b89038b6a240c6554c1d983a4a2461983b9175130769d58c1c97731a3462e4bb58c421966192865893772ea45dc89bb1769342e685914a9f330ea42db833f1c653cde311868f0d65396e31186b29c7312e423a4c81945600060008b2d0002320459b4001800238e472d8cc89cbb09f42ef4e5b9cb6336c9478c8c9cb70d9c6534e39990238e428f86a30cda40dc1b14c318cb630c2647c65b191d39561178ae89c730d9c72a4c8180024ec46404ca3832a4a22640cc8106ce2ad46514c8186ce32026e0c21307893206640855d168a4b6463f4ce99e8a4a22670c1d703b6040c05c4cd38c46195a65dc45726b132d628f86a30cd6141a657c2650b7932b62da8cab8b32165c5a44c97804602bc58949a3934632ea000c0011cae06a46458c89991215ba645c0d70f3932262598463091d31460468093019a036c9454c19a0be3cfc2bb9066969f2cec1d342c9805208fc16480e8969b4dcc5c98ca6906f20dc5a44a57811e0ea2000c3670ace) (ReplayFast.packedGroup 6 0xc3439653bd807a01ca9ddc44f0a9d4ed60fe81b09c1f07fc0bb4d099c1e060468453b18112021c6d940cb860a032a9d5c7410dbd28864a6821314414e9e0848a0ca74b0e3c0fb81d6a73f014485e522180a2058a553c109043d2a960bb817501a2007c0404aa3896e0f3c20749499546084c1078948954726341048a1a86f70184031837a953311ac2aa462b8c5615843594a898936134a53ac6790a211ff63fe8a7507722a2245dc39904c64882400c34f0d051ff69cf8aa9072a1a548cf90cf00b21ad4553834d0ffa200445d8aa30be6179454c8aa515b60a0c575915f07194e7e1a68393274a4e7c55253a587260d343fe88010d2e0a0c1c691ed154617d454c8adb06de09848af8aeaa73f179c8f68aa2a73712e42394add95ba2af25fac34d17e94e662cd85daa72b18d430b522b88e2153a8a1d07305414406246922aa1f301a45ec812b00711d5629f8ec88e57171c2e1900c88bb0b2c15f8000857307d404781112201002e8c490f90569001e07f9142800b180c18284a70902002c16e8007000a116c15b872b0ea9002e24082dd0c060c1407f84a70016027c36a87250e9e0ae40cb845ca7271d3400c513580be44d239ac0ff0656134c3af8734a72300fc08d81bd01ea06749698072a71f11fc995533f83e239ba989c4a925f9466624e92fca2d3128c1e683f8a22f046c0f0819c9cfb10bc241919885a70b4c167823d0c292436257848d1f3602dc0118057264a11d2377c03f0ddd23de1e484150a0a0fba46cc6111d4d21ce08384af091a02dc0118472904f060473e444b86f23e02070c0f50ede00fc99f402784820a9200dc59b23d5003e070920f01c22434225800f004e006c298816288971e84486844b271d1e460be81871ce1112e1cb879081c303848ff911701c3209c070890d089623dc90e88d90a421e82413c0e100d2019c3d093131a1d0386013801b02c6038447b844b0fab243488b91fe81c3038406e856f026e009c00d882722d213cc89187d5240a21ca9c7c8950772214a3decea10f7a359275ec4ab044a3af29c6c44f0c294e2e3088474a22f14b43d0421581ea085488b8072a70f106481a48f78aba23da9c1c67f0cee0e3292ad25500e94dfe05b82faa6f71a5c952867f07214dde8f582c711651c8e112872326714c1e0bd9306a07b156481e53738166125298cc0f12631472607791c8a16f048c9b544558116115275ec5c7216e3af2983c1e31cdd470e215804300e5000e0c09307083e1bf43b580150006470a4cac99507894dbe19b825b05514d9612f8eaea6c30144040535d8e0a491a9a9c343255149be18b926ea6a3164c70f534d81c6039432345e38c2e420c2f1534b811a024c24a5347811e024c2aa4d7b926235ea997c6a320c94c8e147838ca6070ccc31b8666a5e31a5c14189f08203040405c419b81e2066a973c29107214b9633f867707154b8e13d823ea5a71c1436552cb81ae15ba962c5d30d0525be1da896ea57b1b6c0ee52a58d2e177a951d193000122f65c991fe801f003c45e52a189e613dc86a529f8cfe19dc1c4528f8c6618ec16b528b81a646aa92fc1f521a9494e0ee81d9024a496a921c35921a93eb617c82fb06620b5a6a3c1dd03b2053c7d64d1185620b8a686cd111a52351c686524189ea145a7dbc6330c2d3eb604780389e97420c65b4ddd9f5237747a54f559f6e3f6c16e8df69e9f3ffc35890029cbf4ca41d44deb88f6378e26b8e5e9ba337447d68deb05be3d526e8cdd105b60b846f14dd19ba20b747a74a6f87720ed4537523fa362154a648c1a719210c4e18982d2a44b15bc2a9520d86260c5c30b520386260b3a41bc0d1106d45be7ae8df705c23f6a8a2c04922dd435e11782d4a1930d3c1b84ab599922ad466d45b988f2165c2dc4e1781ce0b3a687cd1b1c6a343c0c08e169cdf04640b64d1ba192346c0c38e6ea19305ec0be8d2ea07b129481e508b8c060ada837c3d508e541962ae8cc8a0b3119c2474fef9e7a0f0c7f75055a3461c24333502ba03e1ac48114ce98d2e33ac3414b6596ca33a25aac3b516a93fd661083b517b93e661c68f65825e1a0a72ec41d086e357272dc61b0c6e0b3a72cc5b70cfe165c2cc83731c03053c01c4d0b86a20d4c01c4ceb86ae0d6401c4ce9979a0f045bb4bfb97fa18b45fd4ce78d624072672d079007205442894ccf8166124a666c681071133161da83b916b533063468bb6995b3f6c1e18f18920739644814b6587720ed45b24cab83461552603c695180d325e09381290d05301e1ac83888d5f304c61b8c210d5e301a648c4fb0aa12b961e08ae4991f097c17c4c8b8b2a4e22643cc150a4e2632642caab0a462a6a4dac6810a2101b64da806c99033c741e18fde98ff06a42aa4c5385a20c6c1898666981f09ec1c64ab98bd233e255ac457191929562778cc68a532bac1b7402b87ce00aa156ce011ec9037e3a8875a80570f94624400181be00ac0008ccc81bf037c55c82ad00560004660855d14aa2ad48ff9395089e321c2948ccf229a316a2a3c52d138514ce28f8c9e85cf2e6c84489c2855b14cc015cc0f0a8e0b9c0158355067e1a041564c0f80560d3c60782e6855b0ab44ae8c528a8f151c173802b06aa0cfc5618add18a5151e173802b069e151c63dcab123fd312e32a90dc85cf151c55e8c4b05ce00ac19f86810559)) (q (ReplayFast.packedGroup 6 0x23023d9c39f09fb02446cb8e2b1c2606043c043af884a234a183c0db01ae4a542b441998d261ad4742400592662c6442583af22ee036c06b8093011e2fc434a83970d6a1ab42b78553121e4d2c46591770f66024c9a580db019a139c06c80050c8a0234048830709fa17041888d4f1f863eac6ef8fc1051e193c07981991e9913f6049808d010602440478fb11da6379c7e38fc91f9a0c0c0f580f100ca128c20e8655090244da183c08f0126154c8bb8d25060e189c27e4307a2ee4d2c18344fd811a023c40684fd1b7e0b7476c480d90f60ac448c44fd873e21a4441855d164d0c1e404880d100a28c45504005811e024c2a980db01b21914066808d01060244153941b09ce232c6ce8937060e001427e8c8f00ca17142518ecd1bb63e947ce80f105ba07b46254c8f811a020c0478f931dd23814829904b00c603c416e81ed094a312a002c091126e024c6ce808d011e170c2e080051d9524de49b85c30b823db25f8cd4b121e212a49bcfc70b8a3dba499cb19075e45dc048808f19fe24f44998c8f066e204449b85b70cfe0eb444582b11a020a4c14e8bf09a03036c06c80911a9e17043258d52926f0ebc4258cff1632323c19b8811126645dc49e8091011e0a2c14c8937056246e44454c8f81b203340468091191d33fe06c80cd011a024435a8c8f991e0cf25f8cf6b0b8a3eca58cc84b16320eba49bcd4f0b8a34f2425c0cd01b224dc425833d0d6a360249bc3af011a0244647485d90ca217445b492f9b8e37c2469cdb71ab1232668088c919fe0b6c68148c985ba0b7c69b484b875e360442583b510962ecc8bb80db01b2035c049808d0122023c44186b505ee15bc32388870fee154c93e8b2690972ecc43483c1109521761d8888a8f67023404892b089fb3ddc2e28fe8875f0ebc49784fd1b0115c633d934089fb1ad4049808f09fa19e43d985550ae11ece27e80930cf2023c2ab92c30d264d2c32088d289fb036c06c80d70126024404784fd230a18642b7941b0aa6234c00e80d910ba036c04984fd0122461430c80cd1d0a1ecc147867f06de020406b80db0ade00b42988b8924421e7c708485d89fa036c06c80d7019a0234016801d0122023c14e829b07320a5417a80811d0a45cc2988441154e48840ea879f1192217495688349193024c0468491012236d44648d9b1c7639046d08f971ca513f606c80d701b600940668093011a00c4016801d012200bc04786ad07320a540408e8522e615bc5ec86190aa60d7c2d2868309fa501c469492f875e353435a869501b6036406b80930122023c1cb86ad230a15bc30c85532832506c469c8cb125e232646485e511a524be049892f126e2fc448e492f8bca249c5188912919724bc49689151462232aa0dc093011a124c2208c50a8330a0c7424d4d8122023c45b91b91a8b0ed444543af9a9a0ebc6a293cf91020ed44534d45875e295c2f28d451a97222c1da88b69a8b1ad44588d21876a221a52bc87f076a228a1d7c3af121f0d5452b43af9a9a243c1d785c510ba0ee445343af81b200bc14480db0122023c69e8d211a8a192ca0b867f075e0e7c423c8690772211a6a2c0d9005e0a240498d4501224f3c6a585c10c3224b2a0bc0930122186a9e7cd3d0c06352a742c0db01b23a126a6cd4d279e505a965c0db2595505e0188025003a023c5ec9415998a22629e7c693072e35da6a6c0db01b2035c0668d810d2e353290dc6971aed360643283b9116d35de14185df0cfe0e226a6c2830bbe19fc4bd83909a6b0244047921a9a4b203449b82b1110d34066808d3505c235322b8c0db01ae15c2487c90f011e34940488d4f012635dc06d80d901ae1ad48c2856f0aa6360430c93cf0c062462a09c5310a31504691491a30925503e2768516a81b0a8ca05d2f905f5502601a84f9276b15549da854ea80f4ba427a8b12a80b00e40d78bd8a2ef02440499176a807096c17954018be6132a1a3c34702720d929ffc465091d429659583e7163909e62a590a4844b089413c53fd8ce20d8a9fdc6d70f554fe689f8076a7ef1d0c39c53f59546123a9f9c6d701394fc60f78e6ea38703e48e153ef8eea153a9f6ca41028227d29f5cb370282272a9f4c10503b923de02588f6819703fc06553e7a5fe0e429f2c43f080d4f8e64b8038a6671554999854ea7c3091c97053df85860eb29eec055017949be260926ea6af11ac9ab4f8f87360a826ebc1fd075100167c78f931ee600146eb530d807a44d2183c30b060e0bfc7bb51278aba4c3282dc3cb08b6449c1f84101809e04027dbc059218205740d783a89a77166c7db4d17a0b6345c69d53db891a015491153d9824a04a42a853978726467a8e2c633238d416e0e18d3aa08719e46664bc7978e0f045b94277895609da820c0430796120c8e28f949f2f0b7c2418aa09f2b03b403a4f8d86360b5a75dc4b1081919ae2ae866b0d6538be1f185ac9c4b4e5c6154db59b3a3e5482085c720b536766ce8f8d0b823e5a6cec5c50b86410a6accd591b39368e6d18e25037e38d26acce2f037e388269dcdc5037a36d268bc1c11d75345668b818d03023a7a689cd13031a060474a4d139a763452413cd13031a209a69dc1831ab1344e69d81831a254f5e019815ca7ab04840b653d3992e05729e8c23b059d4f3e6be853f1aed08560f1818104294f0e29e81b2a783) (q (ReplayFast.packedGroup 6 0x23c1d047ad800a1e4469a87f10f4a4a54438878f027e081c1c98e2c8f4b1fc494a869b011a023c3d2887107421e3a3d2c7f1252a1a6c046808f076221443c583a18a4e0e823d1c7cb1b2e34d443487a322ee4b2445682b10ff51e8e69a886901221f4c44587fb1a760ac4456479f915a227444887ad10d11e069a587810f3e1e8c3d287d31a6a1fec456889d1122228c94d88688f4b1e449a587810f3e1e8c69a8093011e1f4c3dd87a50ffa20244028783114e1fda3d2c7af0f4a21fa3d7c091011e231c436879b10ca065c1038eb88f4b023404780990f4a1f3c3d78883040e065c6d847a5811a02443d2880d040e370a3e7c0990126023494d84570f1e081c6e447bb8fb61f1c3ef87cf0fce4a6c3dd487f8126023c489887f0f52249c453c197040e115c75f47ad85621eb2445c0051146179c45347d3811a024494847a39a6a024469d8005279e179c52b479f8f024d2c0a58791000a00b400e809102ba20c43cf85e71a7620d23c0d34b02961e44016801d22ee1e040ae879e8f0345dc9a587910126024469a92c90f461f4c3c087c70f9e1f9c3dd82b108ae3c2410987ca8fa734d43c88093011e1f4c3fe88090f061fdc22b819704123afa3e9cd350f22024c04687d310ca0264445878f1106115c1048dc891171e44046808f032e0ac46d882090f5d219643682b1119d1f4e69a8091011e1eb4436879b032e082475c47ad81260234048808f013237846d98457032e220a3d1cd35011a02443d287db118e201404c880d0412370a3cfc82d0f82208441c84570f450e8629b83a08c074d443f043a19aae368a0a5c3a106c21e44016801d0c064a543cf81bb02ba1e8c0a5934b0f59052e3cf813d000a180c00e802d06c206ec0ae8a8b02951eb600280910f4a1e6c22b87af22ee1eb23d1c093011a023c6cf88651d7e070c6dc479f8f224a5c3eb460386c2007401681630c061e44046808f03aa1e7c00287a311160d941a18341159e21c448788508f5b1ea469d85e70f59180e3d180050f220d8400e802d02c645dc046808f03aa1e7c45b86030f02149c3e948b7a57223b2301c8651b2e45dc06d80d9011a023c3018ca906d20904757864a8f4700143c887a290cb024c046808f1b3e388a3d1c361003a00b40b1808d011e07543cf814a8743001448485eb07421e8c5c4814b10ca04f496c87ac90cb4b643f047a38742001448485f10f221ea40a5808d011e04dc09e81d50fbd0e86002886507421e8a445c7a90a4e2392432c361005a00745c4815d1515217620784429097001441f85f10bd620c4423d2d910692116002891d0be2244a414c52d23fd0c1e00e802f060d204600288a30be222c23dbc00510fe17c444343a18a4e2372002c0050742249440887b68fe34a54012808d006200b400e802f10311ede3db929511ea148406b8025019a0234018802d003a00bc45b821f04261fc440cc15f1a8e058a3f8c08d011e075471a813f0fe1204694a85368f6700940468031003a00bc6a343a1800a035c06683a116fe1fc21d0c53d000a1edc06d80d7019a0234016801d011e06ec10482190ada15746e68ec30382065c71b888b1a6a0572183c33704dd066606d80d70126023c9124005800a036c018840f000a036c018840717660664183808d01ae00b4066821f0a620094018801d005e351c0af8399219e5052183c6930f390666016801d033214c45c4815d0a3106665d9889901ae033410f801d005a058c046808f03aa1e7c0cc887706861f041078d970742386a0ccc0d7019a087c046808f003a00b40b181d50f3e0d944144005860e00140cc87b3116d1f0e1c9834d23d91ece1838005033234d46a24799807a44fc7ca4199869a0e4c06d80d901ae033434a897b071500161838d35108e0c1c0cc800500de1ecc3cc88b68f670664183800500de1e641d888648f3303640178289019a0e6415282a704b61ad419e4199860e34d43cc8199050650523ccc00500de0c1c3cc8d3510b91e6669a888b07260d341419233254a0a9c15288110b360c7c1208d11127918862c686210562181a27ec03d0bfe3e5439b86d2860f00141838d4d09f91e5612082f489fb0014183884510ca1edc27e92af0fe113f60028307108a21941a0929d25550c1e18387990f2a2e2406b80cd042e0074016815d01ae05e404784fd0f6605f40c38e608f670ee43c544fd81260234041808f09fa364c7118e211c3603b401e830903ca109425191348f2b035c016879902f20c1c0378b890f2a206406b80cd005a0074047815d042e1f2c09e8d091c351e6618380db01b2035c0498091011e1a541cb86b5121e35dc8c2856f0aa61e6469087b3076a22023d9c5ed012602340418091011e189c7698ee91b7e3bb418483bd094603b49864799811e22c4453889d0c4e157477a430797120c1a3c8c0d7019a087a1d7c4251a310c1e06b80cd042e0074016815d01b6036406b80cd0f661e7c4bd9295011a023c3e18531060e1e443c083af0f311e46049817d030e1e447368e6b0a7e212a3e1c06f0f86062c68d47c3a78a1e2c1dc87948f670074016815d0126023404787b311a6367c3d1889901b2023401782071b2a38b4076803d072e473c2df85c5051238a23d9c01d005a05743e087b30f8e243c95687c28f67035c01688c102f21eca460c091072e0e7c71f484b884a) (ReplayFast.packedGroup 6 0x19f42cc851723f24f2a6a9c6270cad17461d285d11675353e29b844c9a9b14c49174d4b84fe0a0c3224d47a4a60bea6a2c31d054d148e29193209a7b41cc1d34cfb828a071267ccfbd1bfa0b747f04cf799ee33e43168cfa99ef188c3138cf69a6f3c7c75281811ad13496042805f01da43da428c4b510a1348604c82e89a37166c2cf82d69a33186c30a8caf863619223e7ccaf0f9e36a268bc2cd047d345677f8e81030234fa688c39f1ed50e561ca919e9a1312742694abb957a1ad455d4d0780920fbc9d5809c9a074ff42d748f591ea19f454c4d01889e47d267fd29f0bb50d7e8ac861a846f0a0c2e9887b046e0d7a4b4c42912d129a60ab8a6899eb06040c18d0699e306248b54cef830e4e4227ec4310b5613f2662c67f0b6932c64d985a5218a00840ae41b1836206dc0fe854e995f02543e78e7505c23a22654c09505ba3772623d1a7080d2c96010803302bd26e6069909892d312142d58c468f3f1e7c4dc813f028a25a24dcc9b9027a2c92647c5ab00ee41441f94c71895e11ca377c11b0ddd31a6252925c98cf076402a81d6989f016402b81da97e7472c8b44bf1865a0e9a5e3c39924652f1609281b29273015449c4b7f824a07d40d94b6182062d7e02a80b695730e5486748cba34e102a2fbccc516d917be46585f7157217d42f78cee957317dc67a85a70bee2ae25aac037059e0b5418d864296a7168c47a4b29809203bc0df925703392c9e16382f896330f5c23c4a899962337a537c25d17e5298e8e28d3b21261dca52bc5b5195e47da51fc633003528ee31b917e93e7136c24b49ef9f760e7c77249dd84b64e5a4d9c035004605724c0c981027e05044f94981947e04f459449378a5a24da4b7c4af091a11da4aac51f1941253604984b924d9234e4698ded1ba60b6c6f2493d94ba04f45a949378a42329a499ce9d1c9205f46b0492d83ea446a492c9251395249e1aa9242924b147c4d9491d8cf21a041c549198226426a3e9cd150fa524561a9814f2429244e1aa890fa40a397c63f4909858e186a47ac46b0c3523be133815b06e523b6247849511cb041c05a479b8f360ee41e0898091bb01448ce48d391a63ebc16f8f5691a70b8416e8f50919f0c5c8c848cb98ce498c6348c76918f190432484bb0c35000e07a8002918311948e348b7869e0dca458c08703911ff6021842b0ff920361128041101922b61e88516914f1274209916291471094924489d83ce49d2436c11310d9224625c8278911718447c64887898215ba441c4b30ad1183630688818aa211ea43fc5cf0bae1a0a43dc5cd258921c62508311221921b618b911e90d303d40c6807286170c2c845486580460202430c4132301214633184e89097166c30885da90931754423c43b1d75211621b80f9093e44d241fc43b215920e625f840e906b043c8a3483189360f2c22d482d863a12fc32248258caa1eca1bec37d0b95158e2b185fc90330f2c9c748138ca64e8a408c12d1ec9203687580749013019c08580e8900f0224184910c900b0f3c8464275802609d23fec0f900e91fee18d84bb0c22192a3fbc54b217d1fce1b790cf00b2057a3f5c33728051f9e68b8d988fc33ac461e47df8fbe2dc41e08bc48fbf0ee41da8b5e8fb72f1c1dc83b516c11f5e5378a7107822a0a116c22d05511f4e78c8d29030a39a23e7c7cf05be0b6c6d547cf9b4e0b7473b47cb9842289c0a28b008f8f1f1c3e589e3028227723e5c13d027e298a3e3c95b127e05144aa47c1a61e356a3ddc3c924911ede6388cf082cb01540b247b388fe2a22183c30705f11ec687d84d28f5b375c3ba47a9835a4cf23d2c63327311e8e00a83f88f3f253451d814113dd1e6e4b789708f2309049924787842625d23c1c56d033203a23c0c10d26c1180e2d58c4e87630ee45aa43a1883e104c6b94197885241120a5c1592555009614182a6800b0014046808f0f22052c3c083a122ee00941d88197105a20fc41c87f10bd6075441a87c10b26365c9c482b10fe5065e01283a10f021e4400281970fe2180c48e85eb1d5e24520cbc3a125920ec41ce91770f021e440cb8004876300943c883b11a6a21ec3d987c70f5a21a21d8c02502961e44002882d10261fc44248786804b0ec401283a10f02001469a88870bd64d444404025804a0ec63c0814b109500963c88025073a0e848bb8781000a4b240cbc7a50bd64d44046808f03aa1f844968e1d100d00963c0814b0f2200940468031003a00bc0cb83b1107e351c3f543b1832e0e840a58791000a00940468031005a007401785eb07622062301c26307410ec642381590c05065e09b839d074200b400e81bb032e0574964934b03920ec43cd80990f050ec69a5853d22ee1ea43cf92c90ff50e863c080050f7634d43db83a1108a23ec2f887b10f461fac0cb83b1026e22c43d4c20703890ec63c083a1108a1eec69a87b7000a23ec2f887a30fd6065c3c88811251a0e4c1d888608f471eec3c887b287431e043c88005011a023c94a87f103aa1e8c3e585f10fbe0e843d447cb811a023c3f881d50f620e843f547bb8f02052c002883f0be220c23d2c08d011e07543f58d251b2d1e8e00288ef0be223923c0c791252e1e440a580050f021e8c3c3c7c1252a20941d087868f471e443c087f1000a34d43d187d70f4a1ebe1c990ce87431fc494a869b011a)))) (q (q (ReplayFast.packedGroup 6 0x45765518446a2b31a048fc8ceaa27f14b44e4513b82a600e267fc697062e33fa88fc35527ce0ea2142c2852549446e7dd8000a22f27b48b251038a8e47fa1c6c1230719440613090ff8752432487dc12502bd43de23488ec9c6b11c430a414b829638d277cc23918b617c46304bbf9c6a144a584c63d0c7e03a21d8c3b116ce0ec41e08bbe847708ec16a4a9d9612299454e4e8594ca2a6a545c1371515099e7f4851284ab20441c340678a2e019c27b84f504ce095401c4e67865e0cd40744d27a01a37ec80d8e852001209e4138d271df206147334d27904e349a240d0f721f6120423f8deea1f73fe42428df2a1ef37d480884831ff50bfe17f8f6a9f633ec40ed50eb8a721462865c1592191344e6898f0e97a333ac1c64b0f97a2448c58750bb84fa4c1273cce79161d426615282a102160202845d2ff274941f692293a4a0f305643d74d45862e351273cc247153d2c965928372801f003c73c4a15801e2852782c00f1e093bd60078ef49b2f003c6cb4e35801e38d2708c00f1c2138160078e049ab3003c6ac4d57801e355a2e8c00f0ba12c0e0078b0286bf003c1af4a69801e29a24a6c00f129929660078a589477003c51d5061801e440a436c00f10d9305e0078c1699d3003c6745053801e5012828c00f23ed1e0e0078782a09f003c9e34b4f801e2d3a826c00f24dd295e0078a569cb3003c72c4ce5801e3392685c00f1a1533ae0078cea9617003c5854aeb801e2baa59dc00f16752f660078bd8a097003c9e65045801e44ea7f9c00f21fd3fb600791d281d3003c0744039801e00e27f4c00f20f131de97f838a989331dc6248fc31fd10ae600780b32472438c9b982b903b53fa626690308bc7166c2f14fcd848e340a7e4c0b305f13e5e1f3939c89d7003c54c81ad240e11ac27584df1f2e28ec16586189f8f02942494fc398ae00ac6354fc1801e3bd491580389f771a0c7d9c00f22b114a600785289693003c5a44fb1a4be07720b2c00f011a4f1c0b24fad83a61b760ae81610252144215ac04705be089c04d86dd0569380600781551c0122ce16388b312110ce600780b305f2489c19883392472076c50a84d7199e119425c84631f623eb445b87749f6300cc161925e902320440b94e9f87920fba033c06706e523260ac88c923e1374677b8f5f0aee3d6a267c4cf21e123263408512912b056428b47cf919237440c287ce8fab14f423940678d02145a007c067001e0e643ea488d84b647c2429c26323d11e860608072889743b46c940dd88963a7a067c15900d7145c340837080d3146c83d4067911a225406e80cf00d601a403388530f42087c1098d1506f239a27d7d1cd0cfa481a7d5c2cd07593e9616383aa9f3313cc83e43a18742361c9c390489aff185430d831b27a10e8685d83a11afd3e5e26b84df0f05000e812900d0952403478e901b1d46000c6b34f958c9e19547f94f8d86320bca50ac08f1429032e25080ca9edf3dbc6fa80ff1bd13dbe07880f31fb13db67a1857920c53d9616d8dce832f105c0cb4f57a076413c209905e9ea33c7432a8f0a9e9b413482e841d20cd3cee07f80fd1e1536e6042808b1b713c2630a8f089e733c6c6fc81bf1dc52f2e1e08bca924b24dc4924f1188022aba786c50500960fca784c31905ed3c163418ef589f613e401c45c79e8e3cc42e38f049ddb242425d91ea9dd30c7c3c84ee58a7248ba769cda325a601c2765c0d501a215ba75fc5a3058a185a75cc2c705ed3ac625d938a826b06bc27d8134904b03fc21488249d0b21848e891b29cf302449a44e77810e457273ac0d101ca13a2736c77523e939867308f390ae63062735c06700a24f8a730c57518311cae814872b1f0925ae9a3867d282d25464c08951028a25aa729cb8f12ee149c5d148138942204a720d0610ca23fb271fc67d0c2901c601f80f5030e01c271bc4191c6d38ee08984e89c6f460402193f89c6b1a0427a84f715d647c2715cb93139614ac6314e298cf619fc2ed4e2381662c4a710c2c50b464b8a70ec4f702b91e560fe81b48e2f02543ca424b8d721c5c1254dfd81e637f24cbca2515fe04f44cb4e1b897611ca702c5b523ee09ac2de49f79c0a27da709c5ef20413846127825d007138161da83c113f137f6240849b0e3925b62088074827f25b49f6813f027a2caa4b6c9bf12a605144b64df19d4639e42d58e989bdb0d0c95b4de79bce3c343288f3a9bcf19543278f109bcb0c341848f6a9bbf265c1078950942f4dd452e4945928a084c50b4ddb832a482a6e9c67f0cf61a0411d83191f1a176a677c1e119dd0e8620e83a09b8f119ca044dc381ee01e26ddc1f9043d2436083890c800f1284003419b83d6066a68ec4a31a39366621d8d989b6f11fc418485182262142430c49d10c120b62ea882c919f044c4674db583ee44426d8c0ed277936ae01e8f949b5312bc88048d9897623626d3c17f267d368e0de911696c3074c5b04da188821e025bfc1cd16fd367e04293b0837307ec0dc42c986b60b226cec3591f3130c62508c309b37007c8af47778a9a1dda6ccc4b1227108b611682a68207040c6dd4d9780b2432a6cad22f02c1364e0f493d48e4300d40ba42758df61c8413a91b49b03152c8554d77863618448f1472f81e21cbc04d47bb882e1eea6acc15702a22962014c57b005215026abcaad0b6a) (ReplayFast.packedGroup 6 0x2e420acc4b50c8d019e002837b251a1384196815900cd0cb628a88df06f60eb427083370fd6278c26d914d0cce378c19644e186f60cdc34d8515075a27fc1278005251a097427044d98d32325a100c21b04010eb646f83ad251a1a1c8f9917e875b0dec19b928d075a199c26c89ad0a3a096c3f589cd1ba622348e0451d86f60cdc26c928d0a2a1a6c00289f904ba1472270c68709c113661bd8337075a199c31c88df251a13644fe87ad000a093c5008b491fd22964200844707b20a3c23b8571121d1eb6946837b09b21a1c4fe8337000a0bcc16184e089b3237c1bd83ad066e4a3400284d904b61fac1a788ef25aa0bec16180392382100422344d986f60cdc1d686670c72237c94685150d36001451e825d049e3fa41cd84d906ba4744153807f035513660ae8c16875b0dec46f83ad140a0dec34d83ad066e4a3428a800509b227f44fc851d8d0e093c270d1f3209d136628a83ad06f6237c270928d0d36001426c825d0fa2093c7f484e1066e26b46bc831926fa144226cc33713f10eb61bd88df09c20cdc94683ad04b60d3c47782fb111a02da1d6c37b11be1364270928d000a14744fe9205075a197c3d682c3049e09f41ad823e8f5b00145a48fe908020f6455787ac8a3b001446f928d06f6138419b897514de136412e8fe90356384452c840107b214747db921894df0cdc28a869b147b0e6c7134a398bce1f6a503d33d26ce068422e80e8940b0cdc12d87eb139a0c6421e865f0bb9280601a801f169127fe7c787a7a0e60bca1d6c3370a2a1a6c00280e90c760a0415f87a71c523e3c20083ad034a38424fec0ad14dd278e19b89e30fd527e67c68f8e93c741cc12d8da493bf06b44ea85530d02375a4eac1ad0aa927367c682a2935b0cdc17d82f7049e4a3a4bac021049e4dfa0d5c035003e2d3c5ec82bf035603a24b8c43b07b1255e2f389c292872494351426d84da098c72c48338aba330a1bdd28d23fe146c13291ff06f64a344a1851512ae179c4198249168a18b42278559077247d48934957877214b44c949438a2a14b44bc484189b621048a6453392aa179c299483395c230e234ec1af279104d61ae813486f70dec946800523fe146c34e8159177d1a7694691ff06f64b64000851b0d3a145441989432246446409b851309da45242d487de92872f845ad8a650fad216642d826104a221624a0c69b1249216e1b7837502aa342a42cce011a160dc23d3c0050bba199c14091d286f71e9c1bd851507721f1e41489408f4f0dec28a89f92112250a1bdc69b06f6237c28a87a7069e1f1c8ff851b124a45fc1dc83a9032a14b48ec881592ae25ca3e3c5150f4e1cdc34586a30a36321c1bd834f000a0ea40ca87c7026e22dc128826104cd1f1e4a481c48f4f14548ff87658a5a1e6a39bc82912e11bae1a790b10bf3478c1d344f186a22c921bdd2d906f613c42b2c3b915e913c628a8ad686f70dec27885650772287a2b2ca6507722782278c37b0a2a28021bdc5650f8e4b4c1a085bf0c9a237c20886c10bf21d8483d83650a3604dc09e813902860d8c90e837b04860ee4547437b86821a2c1bd84f08d830d04345867586c616a440a867489e326b44ea87a7139a157436084f12109159696985bf0c9a237c208851512ea17e45c28a7d175e216c42c8b710eca1cdc343834701321c1410783c5076a071c1908323077a067c2b286ea92eb145453c87c7048e41dc54583688f8f277c58f89df0a2a1f1c4ff8a3914ca278a3e3c9df0a2a1f1c5c883410f0a0d923e3c9df0a2a1f1c8a5851506d204f44ba47c7848e1f1c53b49df93be14549418ad693bf2b3c969851513be452c28a92d3159e1f1c4efc9fd140a281c51e89de959f3c8c0a28515159e2e6a3e3c3410f8e0d92969c8df09b6125c36386870d46146c226517f89b64534917917ea4c71fac12d833720e650327d1c6a30d162e7240ac4ed102935e693182f291bf237c3458b930d45237e46f851516f135ae08382f6875f0ebc7d18d6b085235e272ece5d1ac2109480352c594b2176a95cc0d5067936966d282a2a56f325c0af52b1825e0e2a955c05700b2077294ed20f04cb00142de82650a214a5e89f86a284cb13d427b8264a5230d5432d426584a6099401c526f849215649dd517fa17e110a662c0d301ce139a28ad17f000a094c52b801f251a3fa428a88bd82a2145a28ad28d22fe001452b801f04a63fa445e908f24de483c28a48bd917a45fc0028cc514ae00d496c920f0b7a458414d85b50b7a458433b9322a51b1a6c49291fea4eb083c510526f8246057402c85bca4db38e43ba52638fa20bda828d0510b69497e26f84d701d143168628c9690832a8c420525d96060a8a92bc11b033d45fe8bf9102a4870cdc992517f8bce45fc8ff852d138948ae99a84b9244932c665893d285a70b4c30c522589e64cca90ad22108991f1e3c282470f8d0a1e34b838907160a1c0b8897aa41713cc34152058cfa356428b51f79fd233a28f6c44d00a214628e9c4d909c203a28e8c87b0ccd473e16182f2a37311e40588b12a24f449c617513b82b644ea8dac56f236707f42aa519f9d3a06046b040a58926153c0528ef498ef0d5463b83a8a33b1984151517fa2fe4646414898ca2ff0a0c8ff852d0d2e447c1da8982a22f13cc88b51778962311a8b1c125036d457e260831701d1)) (q (ReplayFast.packedGroup 6 0x366c0ba48018bc6098413182511fd239742d0903b0d6a471c6b98299021a199c319880124a1495606e8cad16cd494633386330b42396c1d883cf247b1f6c3ef85e914dd471e81d86b50bc609841288e5d21ee168401a8fe9238e0d3c34185390d324714319922f079e224c41b8cf8a38f40ec35a85e304a2098472e8035043605d47144e5b9cb6185281dc5e304a2098472e85a1006a3fa481d834f0d06471c6b980d11d963f0467c51c7806a16847f491c708e227547e0856f098218528e3c03519f2038c6c5874b0d2608b281dc03502ea168413182510c02086c82981b7207635cc14c828f01a60b3c11491c70d26177c8568d7ea38f16846c142299c5614e465680dd04522ddc5ba85f116e140ee81d9240a0a700d48e3503b806a05d42d0821b06d648ac3418e290f363ce634985670f7a47446d74e298a7218726c5c0e301a20cf267cc1b3075127de92283a8932749d44c945e38bc60dd48c380512162202610d91570a6a18763e9879a8bc747a41b78375024e42c41a8913b245606dc0ad867f0cf61a0430e8d7f08da11a484985e322ae159c1008b031012034c31b8f8d0c2e420c14f48098512426230ec36f06ea049c8588351227648ac0db815b0d02362c06980d101aa0b3c0bc92050f3642c4167815b017a138c10d913b245615b430e82890c921034714880913ee1f6c3eb862719f127de5c38f951741187605e84e32162086c84c861d215a38a414988d3843627dc3ef83b10fae17cc46949f7970e3ce44fb4e298f7a371c1d74d8ba1621e6c7c6836f06ea049c8588351227648ac0db821b22ae159c3de8201170e27446c58dae9c2f103470b903a93a32c248298e28930b276c4e8898513b226c494d89609b233644284522b88e24892902c67f1f42342a8e8cd8b170d473e58485dca38f11c49da512783e23b8a82fc9250a6e3bce2b38ef29fa309fc5864fa38b423edc85786489f4311a430d4f8f83a6125240fc81f0aa13bce832901e8baf0a9c2eb84489d6f31c48498442997f0f9c65f4dcb8d8e368424b4daf9ace3c740c08ea29b1720cc2f282209b0f10041e9882e88c311841ec4d83859e3fc2114cfa11fa23adc1148ef297ff2a8c23684e708852ef65ff83c1177935ee25a92769ae74994040805106e935be6368cf9153535b648b8d3b245110d621a8d6f087210b42198d6c926335ec498931b1f1d32168ff8952886b35bc21a842f084e361a21acd73086a40d2292cc85156614944b04cf59b5e33d46e54c4989c631226b7cd6f1b0610a42158d8a9b07360c218905e934b199415445e38c66178a43fc9a5099a266a1b9c68109ea44ec1b9461d8b360f6443f85d71f460d3c9e8861ca1fb49a47f650f9a5fe0e1a81dd0ad2075384e9ca847290031a644004c6f9c56384a636cc6f18d939766858e5ca177132426889aea15713445c3509d9f02061474044238846376a842d0850b86171480750859ef617047c3507da03640042428dfaa0d742b46e3505396120a048e3846d01d140ee935861c9fe3231c30b4fed9f6e425446385a1215d3ede30b861901263eca79fcf3f1b16060475b4d6fa07640c421b8d6e9f4717549354f959d420de47c14f05806a008c0af4e559a6a0d3c78242eb85d6395262cc4b11c750ebe2ae8c5887430ebc1d04f8f92624c424f8c28d13e136e66dc8f8f086e10a46ad4f8f9ace10ac8004f8da4ca02040ad837480d301a48358ff10ca6417a5e4cd35069e432473e8bc89e4719fc1ec4e7d8cfe16742cf8e5da2760dc26edcddb1ff9274e2f689d29cb3272c1048a489c8304442734e0586de0dc402c909c9bb7358c20c90089ba742e46394dc79cba29ba6dcd01b1ac210c47fd4bc98a1e1a0a2d6cbc90b59369626893be99ff0f0c3b78e7e99530d546e38cea899f494452c8ce887bb0f7426743078122023418382f6991f4ebc6ed88a8987300dc19b8e11239d2f868ed87e88f0b1e147164bbfa1561dd24c0d0c502bd25464a88981137924564dc8fec912b4b2448a8e048297052c44a4a259fd20b0c9824991842628924a5c94b041e26425d7c40b07a214425cacd4d280d2c7e0768b1e92f314544bc41ab805a06aa5c8c31519fd183633e860c970b04446dd4b4f810e36e2534c50f14d11c8e0318722964b017c92a40418082323a3f9c34d0fe5204e1828812963f012473e42c9805e0b22570c31f19511bbe0c586ee8c1b0f5c3064acf9766414a13bc30f04ed2abe5d990f894fb4d2c6ab4a7797662d3a50fd15720f9252e50f8213129529be800900d0826406a51ec1a515d502ae05590fc940b0f6433c85de84fb09f411f4a0185f60be419782d693ff489423a80e502ce48aa4aac9550d490c4e18982a084cf0944130836d04cd27e689d8aeb06e927361418388935b12d42234975a20242c24aad2b30f59223634d89250d4917ae9cb815315d514760338238875b019c35040699f2a3902033c51500d2019c132c7ad23fd019e03385eb0a2a0eb47d192d904c90eb628e82658a2a019c2f88b9b00d31a2c3518067075a4b64446806904c9223603385eb12aa41ea033c0670a2a2232477c2f12479237e0ba915709ee144a446c88d105320a44be488d8d16019c94b437b86f63fa23d6c51f171d147628d8264803300643a083f289c34abc4e143ad8be2151a1bdc2c321750cb628a8b950be2) (q (ReplayFast.packedGroup 6 0x420c2ee41b787c20f9464a406b87c60f94641406980d60c5413081b70f360c54130806b036e01a4134831504c6090435a8200866740848e8901e84031f7c3ed85870b5e1794712406984d201a418a8261043601ac34990a30d6a0ccc1a8836b21f60ea4100435186e20d4c0ba8d0d051e10fc2b8420184c2057c87d81290402207c1a885f70772297a100d157040215641a8ce250bee0ee479b8c288667166c8c192b706e20d4c6858175080234341478570865f14cc350426984d20d3c0359101062909a63cd831504b6098c10d806b04d240ec3e9892505320a3c65680dd16d90c5685882d38bee0f041dc8bc284d301ac29b423b8b56252a114c67d282e3fa2035c22904c20944035832f045209a4035825104c21ad411d904e81b71f7c51c8b6480d701a4134822904c2096c128853100d634d41a790c91fd2054c06d84410532199c1698c53074d0b4e7d98633105d036e03590c9045209841288d351fd244ec1a789f700d214c428d826904b6361c22384c50cca0a9c69e8bc91cfa0a0434283d90dd611c472f80db15be15ea06dc21b265e1ef2035c06b045201a4298826904c609441b5850f01b601fc220843f05320a3c333861f0476054c89d82d3276a48ac227851d06290b4e8ab91630ace0804169846081b701a4287822906d6054c298826904a2036c89d806904c2096c6c384470cca0a9c84184610cbe3eda134c22904c20944134832f045209a41308251066619e47f4879d04750cce1348510865f34d482742d3a27616848e7882e84530dbc11489b48477001411c8b6481b74a5406d422986de0d44858837500d214c411486b7066e1fac95a82a11c4e44ec18c8469229908a6034823b088226941548113045108ee858837500d214c41b7835102b64b5411d826905a6420c1498667063a0a2469d8460862b33448728bfd07822eea169c36f06a242c415092030cc23edc230426980d214c435b423b86ea01a41b7835104760334069913b088e0a94200828884770dd403490b106de0d440ad92d5016a08a424b8447054a0aa484183330512100469d89f913fe036a114c2a505520c5419e41b7869e43fa085d0fb075102f628d869e80d3086c03480cd1a6a35cc05e87f101b74a1406d80d7043615b408587bd252649f2085c78b07821e3a05ed2851a1a1e6a034c0bd0a3a01a4919867b069e042c3568b64821714d403492c724660d4489d825b069e08a49b781b70f364b1c1349233069e0d4c0ba810b076106de919825b0d0208a49b7867f080a0aa2085c21b1b8e0f3c9128567036d01a611d8069069e25d2034c23b017a0cbc03483710cf61ab423040698a3a086c1698d7300a24cdc3c0810b230e057c131828f006a01a435a8b4d195a03745bb406981aa147492680692146102430e4069969a01a45de432f8a6a08ee05e851d043608ec384834f21920ea4375813713ee06540698f8d065e1ad43e9895311522662197c34f0dd6034c7c68333065e34f4153470984761ad405e84618a3a2d9211dc0bd04760d3c85890c90dd609440a9913b01c6039c67c922f08c229ac35386b688c315bc8fa432f8e422f2211dc23b04a209847f48511065e35cc11d825104c2397405e810d051e098c92680d504821184390840d0c3b48f41d84461806a4b1438483b0865f08ec197825104c2413a197c23b04a2098472e92410476098c1288261065e118439086a70c391c86349853888c308ec1b5826304a209841d88fe904821184384c7df0fb61c2491a461d84361e6c2f78dae88c339f4341432f8e42397211dc36f017a0cbc6b985bd0d0219ec11d84608bc7083c4c34461a5f203448dd810b0d023b2c40f88d2865f0dbc1a892d513f216f41d8837506de0aa434091570cfe10146e3832f081a039c95c440589c631642308e3a865f362c10d8dc7079e1014912856f0f3606de3de8daf170e17cc3ef40bd817a48cc12d92c7069e08a40db880885a7455c10d861c845335cc97c810b05f506de05e923306a60d3c3408351258e056c72e9053036e096c0ba856721320804114940b055108a61a8832f066a274414440bd84521ad440082290bc6098405e894506e2057c0928e0504c60ea45a6853502be00d410d8f4b076108a62f18261017a25141b8880102be0494702853504520ea4851826102be049401a821b05a629c43c0861c8453178c1308801017a25141b8815f024a0ea440085e304c202f44a283711c0a057c0928601043608a47144945869e342c5aa9204817b251435a89451002178c131826104a2138c77090a32076240c05e8d0b0072102c1b88125075229c648183b12146098c2f08d731d963d347ab86ad160e474205ec0bd14e13b8640085348e131f6c2f487de85a71024384922901ce0b4a4a2c5e304c202f413182511002086c29d8b4d238e40ec5388d0b00720dc409292511bee3c6477081bf128949465a6853b04360ea47a5cf4b081649443c08dda9e9734ec8e286331e9529c610d803502be29c2928c43505320a3c82a8cad01ba3d5c5b885e916e5471e4008b4d0a76178c13191c71df231228e3c21b0bc6098c4008261017a138c81d91c702be04941b5853b0c0210d4114c26304a235cc14c828f01a608a41d482cea38f2d3429d8a71a1921e6c1b8867b0d0243246868d7305320a3c0698cad01ba4f447aa8a70a077) (ReplayFast.packedGroup 6 0x34d41cc827d06da0a5c1d48aeb0cce04d409984c50a2e24942bd427d80d20e64156851d04ce1a7c1a78af90bba29342018401183a34d445b85cd25aa44ec0ad8a5904fa0b2405a82ab1bae27cc23a91f50ba71474404889317f21de22e6c8b7069e34d427883a906e643ec581898a84cf1a7c1a78d3504ce1abc12d833705f622dc97c80550546174c43d85cd06f64ada357c34f055a1a7c133863b074e01a48f18eaf0556187c1cc86af0a3a2c5440446af8a3a3342133c2ad0a3a1a7c034834f1a6a0e64133825b066e1fac9b288b705f6199c15f890d1272497c6eb89df1c5614e483290671ece40e42d58a4c86e7038c6004267869e0ab457c8d3500d20e641b9853904ce01a41cc8539196e0ab428e834f116e4b540ad922f061f14e4715821b13ee33e42b3906501a23e7c82b90691e7a3d9c75a8081061e022c25387711b110dce034821b07320d3c1568af90bba14744fb8b4d0a76318c1b9824106da0a6c68789bf04c61e3c4a24373869e22dc2788f050fe2101a156c69f1a6a01a41cc8d3b238a18cc16682cb055a1abc45b83730f3a44ec20084710bba0a4414a86670892131428d857ba0ca15ea3cec0690d3e47143198d3b05960ab4357879d06e622dc09b8399183a0d3c69a89251e0a250c14e82910bba100c0748d4f09b61ea463849438cce136c8e98c711bae10240d68c7d0a111e76034869f238a18cc69d82cb055a1abc45b834f073247c44e885370802177414a84488d5f0d3c69a8297051a199c2ee84db23a610046388dd717b62baa1b9c69f0c660ab434380691a760b3469a88b706e644ec20085dd052a47cc22443738d0e01a41cc8942855b2c1c03483990d3e18cc8e28cb7052234ec166828d06e614ec5a68667095e22dc51f93db098a0a54429834f13ee0ab446b89d11cbe190c83291391fde1aba156c53b169a086c5aa8b57055a1e744d3c78f134d2d5e8fd896096ab26643ce8a96960f01a41cc869f0c66471465b8d3b059a0a341b98a71969a47fa1b9cd3506e61d2a516c2c326cd28162c6860693f3310432d8c3e93a30d3c69a89d11c01276e45b826104a234d45a449d9869e479a4e8c2cd074d151e2a386a2937b0d3c69a815302b63ecc1d382cd105d26d61dc8bb6905f3fa4417498b80fa0a8a4c3d1f519f125d6058805a8ecb2d943b291fe929f166c30b90830bb519160898644928b140c4ec47658eca2d922a3d13f25d6151a469c50d0811224e5c683b918252026620880187722eea3f8c0e718011e7667a904705c2344a3c7c9d907ca26fa289c5130cf2313234fc06907321ada199c5a306651916906833c8baf29ac01c433b86760aa22d9c5b307820ee45e045b396ae0ed45b4452397ee0ac456344c3a362123a202c2290a2d0ffe5f5849486df1e0424b433b8efe0cf4089849686673ecc2d980911f6d08864ed89b113b23b044df40dda34e42bc51540d9a5823bd42a8406980d20b4c69a834f219642c442c9233000227dc2d080d90c86037430a846d14d6088435a869884430f3c9d488930bba14dc492836f22720a3c14589310fa632b44c340dd80d20b4c69a8859069e48cc00080d92162098c86490cb01ba0cec69e836b0ace190c2d089f7075208840e687d30666240c03f8bff0c290dae0d484f908e2155219dc0dd21461ada06ec2d321620d3c0348d3510b248cc00085a101b2432c29b80dd1a7a14d486489f704c6235c1d481cd04420cec21f8f39234d0cee46b8567069e432c29a9233000234d442c8643067601fc2208a0708da130a19dd2330bad08862b38adf1f2a25da06ec69f2751036619d86b501ba0cec03482d31a6a21641a792330002168486489f7029e04dc85882630482432c1b58d3d0bee235c1d483a7140e074446c83ff096a4b5c20280d90a3613b42b382211f2a14245c74221970e20cc9b4822086d7037419d861f00d20b4c69a8859069e48cc00085a1219227dc09b90b104c20944865863d0d2610048518e550d0629ac2ef851b09da0a3c22384c50a4612540e9836a8a471314273811106d714242b3836b1d521ef21b5c9bd12b628644c5433b85a60d3c9198069000234d435b80dd06d618dc19d8635140d102661083b9172d0cee03f833b0459037603482d3069e48cc86580dd0d6a19142fb8d73081103761698069069e48cc00086b70c6a0dac16990b1069e34f403490cb169a14ec86489f704c634d41d480dd140e073419d8cad24aa2dac5bb852316e11e2e1f385028e434dc44a7469f88021a7a2ebc447198a0d4411643d78d023c8a1b7c0cf07ae177478885d906de14dc147828b0bad1c2608684e68d3f033c322c535214506de20081b68c3b024c1e788588a0f197c24745038a1a140c28343d990b216845aa8fa0863b0c742ef86411a32039c6c1431da1060c74147861b02b2111a06cc36f04c209441ec868310b242bc34980d9258619122fbc0d301aa19222d9c6411f66183c06c8fa28b5f16cc3f0459d8b42396a2b8c59d140914ce18b833c880b110c25a84048813351432492b904591016273807f08910dd66eb856e86e3003c1d343538d6615743bc4197832e28b41a99035083640ba0cbc1971ead0dae319863b0dd5065e0cb9031083a40b21a9c427082a41221a8c11306790c5623883d8836f0f3c1ff8d1880d701ac0db8cb284d30ed41dc8b588403)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94428185370436249461682c9195914362a881ff103d142e08a80690a1a1a5445d8229069a173428584d904ee174e13089808b9b0454034850d045215c42d7857b80d213cc94a90530bd5143609a857b169a423c0358571026e1434653457b9dca08a608a8069045215c42bd88bb0d2a17344c0801f0fe51736114811500d215ec35a86950ae20d340a9815b071209ec13b828f278a14c406e84e307420ebc6368bb90d6515ee09a8229022a01a44ee857127ba04dc13b8263130a41942b3821b0af50c5662083b517f901ae0358fc284530454034834d04520c542e5c6950b4b38141c543158b4a04d408a806913ba214c1148571026e09dc120850304a20d3470283150a0f0a3c1c345038fc2140c3db93690a0d1696114811500d216942d7c535278916962b88277048208a408a8853026a169403489dd04a20d347828e05070e420c9728e131cb516962f785af0f6e48d43f04229826a045403489dd069a15c40ad8153051a3ecc114869527ba04dc8328567043610242bdc2670426373455e8a49076a02645e94571822a142a114c3890d0609ec114452384f609fc6c1450ba19e01a2283ccbf1935140e2d8866f0b0e142c65c44f18a4633ca187c30f007113664ff8a6b244910264cc8961136227944a943d9942e4bba133ca97144e304c13392ee86f742ec43f43719626015447280b5091e0354525436da3d214721b5c69705061e921afc4c30a9d0d4e87c83a8865f184433342c9853214dc22482c922c102460488fc108e2275431a856e862b14dc8b084490b3a1874782430f9dea0c52164caa30b39096e01c847106bd02467db80911f6638d401c41358056145408a8135011e024469a89ef10ed04d613b826104a204d412d8fe914a10ab628a86a0851b035ca0b817325c909de9cb802a84db34d41b5885884b7250409a423d869a42c412883731fa21baa09ac02b0a2a1a92099cb8907b104561c9802a821734d40ad90f7227500ae03483990eca00ac470802b0d3e096c19b82fb116e0d3c565802b0d3e04cc4f1802b145a096c45b8d35021644ec099834f0d3e01a41cc8115061e453208ac02b0d3e04cc931410b8056096c45b869f066e0bec02a8a2d13b204cc03483991e0a057c2d284d880570d3c69a810b04da042c000810b029601a41cc89250216045409a8023006e01a41cc88d702660d3c8ff802b149a102413b8137116e0a6c11e4277a50214341f38c92826b042c4e889da805747fc0348399021604542048a4d0056143409b88b70482140a08ac135022908f601a86990a6e03742244135869e1a7c1d386110a0d04561a78d350c86274445b8a3d0751042e099810b026a214c08a4135869e2fc407380e50fe212ec26085f90066261c278411582160d3c1d3860f022a0d3c1d382cd026634d4034839904ee22dc130882e822b04cc0348399022a22dc1208135047a0a34343832e847b045445b813500d20e6412091ff0812224c3c58a4c826b045445b826102160d3c1d3861111d904560348f05026a0e641a7869f021618dc1d382cd0c6a187c0998d35043608f415693dd19ae1a341a987a9159e28ec8e98b0300fa0452156c06906da1a7c09a810b069e0e9c308813320e6136c33082ac847b04cc11e42ad85461b1c2494135869e01a44fb839904362d3429d8135116e0a6c6878a7112fe0ee44cc413580d20e645a6810b069e0e9c308813320e604dc1b6813514e21024526802b11a504d609a82a310a21dfc24841358d8e1e04248410ba11e04cc1a780690732042c28e89f9136a196c400410b826a04cc0348d350d3e0e64085824106da094413082970cce136c60b823d051b1024526889307ce463c66b423d8d0e0cbc351410b826a0d3c45b8277047a01f40854277826601a41cc89bc847b22dc09b80690d3e04d41cc8133069e34f4151877f047a146c4f991ff0812293444983e711a508f609a8133116e3c148b0413582660d3c69a869f00d209dc09a826323d2094c146413580d20e6409a851d0d3e09dc1a789f71a6a08f4120836d04a2098460b821b169a14ec2048d0f134e251211ec069073204d434f827702660d3c69a828d09e234f41d3823d006e00cc01082ad0d32482a156c51d05590a3669e87f106e6497209ac0690d3e04d413bc29b26be1e0445b41358d3e04cc034834f13ee34d41cc82c906da09441308297051a199c4728135182e086c4fb8b4d0a76343c13b413584c234d409a8aeb1f6638d213bc53b169a199c10d8c8506e220dc67c803520aa09da1b8c643282209de49885e304ed0b26034839902660d3c69a88b705924b540ad8fb71f660b3430a913b061f1a6453542c9916e01a41cc81331e0a2d3429d840b126247fc63142ad99f2039423d830e84fb0ea41b98bc484ef34bc7878f411e023cb47928cfd083209da133c9990412289a099c34f0d3e04cc133825b066e22dc56582fa84cf04cc156800082671a7c156851d00d20e641a78d3504ce04cc12d8337145a22dc17d805504fa187c085837b25aa44ec43d85cb14b20a8c2b8868323821a14233835284fb307433384db16bd04ce133869f26a20ab41a7806907322be4099863b0c720e9c8f182ab05a222dc2e6803704fa11d428e8a4d0ba647d44ef8ecb06e109f68bf8dcb233904ce9a882670d3e0d3c1568af90bba100428e806913ee) (ReplayFast.packedGroup 6 0x137486945c98b3a02022d9c1571811080610086168b5f16bc8938e648b5f07a40f68ea08b5303fc07b8d608b4b4be424a459d821a434a09acb090269161e2358c7e826b185c30a845d026915c623591cd26ae277c4434565824626ea281c57116910f0601583c10772161a1e0c2390aca17c41e080050a3a140c56b859d0af629fa2cec5f10a17091c2854587847215941e085f1000a14742818aff16ea29942bd8a948acb0f0428e85030b0e18cc51f8d3b0556167426d8667063e15941dc8ad7099629e22b2c51d0b0e0f0451f87370aca2994546459d8a3a140c2cd91cd047217d42ce83b90a0611f453989fb15a22dec426884f048e0b8c343820f0aba1acc2bf83bd102516765778b6714ca2a1a2c3c3c10472169c2c383b90d0e421c4bc45878bce001428e850316e62bec5328a910af70b1c2bd91e706e6161a1e0c3c10b4a08e42f883b917950f062ce85a5047217d41d8851d0a06136c2d486330cce0ee453283c1066e2a0a2d4ca390471169611c8ad70be21f1c2d28b6326a625f22d2c5030bea169c1d887c70a3a136c5b685a50c664bb433345a58d36036a2cecad707722b922c3c35d1c2115ee1638b2706e602c453b428d858e0dcc9bb91e7075619841464571859a29da2a3c46b116514ae23584f323ea2a640fe8c888a07140c295832d04824b842f8850b048214748e290770a36452c1b4813720e21eb490e92f71d6d14ae1968241262e452c5ce450ba2962e82196c3d906590db63658076865b0db4196850b07722e6a285c36d065a30921ccc35b073114262769148865b00ac284832d0a561454285452b865a145444645298b3633a2284c5090659142e9c08a8b0d49142628a8be289b314f4849432d8056136419685090be22e2c58d8a3306824aa44d74509865a4acc5c1432d89b200ac11c85090a161b041b685090d160cb2285c5f1105114262f88b3489b313645c183b9005614745788a651542490c2d944d98472140c28491ff07721a2c26c8c868a1308e4281851d0e6e142469d82ab0f8e0ed45ad924326b629e2284c5e71739140e01585018aca2b5a196c5f123fe140460f83b9065914061f38a5318ea140450492fb0b52452a26cc3410ce9132e12382e288cb1a1c2a344098b0e189c2e443d98a2a08e21ccc5a31a2d0e560178c3884eb0de413a4393897618321b9c5a11f410d7e27a8510850f0d64143435382a229a211bc02b046d033601191b8814b0334052434f805645920b2c05502c90c7602a8fac862b4b047e042c98ab2398213ac30d04e90a3604785d0808310c4020427d83c22ca213bc627099509b6265913304cf187c9c64263a4e60ea2130c01f02ae3ec212cc319253e16da128c1ff2669056e8f4806682ab034412c4153a6963eca0a7c95d1579052e0728474826b1194074413380ae23ba08accc10d22335a085c11309c901a62218449095e1c22015c069022a00ac1a68697139901a6085839900d234d41a790b1178e00ac34a81352196053c42c406982160e6445d8069026a00ac4ee8bf50d6a1a543d78395026e05541208251171204cc42c86ad0c82146c11e814b0e4214242778a5515124da4661414b8ace40a48e89026826b00ac09a814b02160e6413185ae8297042c34a834d13ba0e64034815302b60e2413d814a844314c49e2413582162ae4015410b844200ac1c990cf13ba0d3c69a80690d6e042c42c80010c8611a432f8acb0925042e015839304422774034939704c20944867834f1a6a042c13e83a906e63bd4092852908ce0d7a085c02b072601a411089dd272e0944867810b124a04d4130815f0a6e43ec0948a991de508f677a84670aaa153c65581d12362124a110c13517ce0ed4616414b91da4d2c2eb40dd8a563692048c021016901a608a809101ba34d41a790b121962164919814b00d21a540a7d1a714d61a5435a838900020a3c2d086ad0a6a34644d686148297045406e834f24660244000811501220374865813504da417a06ec091022a01a44ee834d0f5e41e49cb8155029e09440a5869507120a3c356853501ba111c911838b25fe42dc0ec414b8122045403490790f86052c09a93970482088412887af02aa04dc49b8b89047a3bd466b8cdb24de2d1211ecd911fe908a606680808297024408a8135029601a44ee834d0f861ebc9cb813702aa053c128828d1f66216411486b50b3a24942388d91194d08a612081370452140c34a8a6b01ba0c7430a422989c6240c29a8e17032e4f14624414b8296024608a822904ee0d3c9198091075206bc11e80688123045411490b101220d3c8804091822a08a485882611a6a094413b8ef52192054c72e809104ee045411490b104c234d412890c902a63f04896834f1bae04d491982c900d204dc9b38353051e0a2c10d84091d9646c41338315042636bc0078de6862b297464d83d9159909de08a8229216209dc864825104c20d3c919827d0592172c03442c99a6a054c7f48fb31ca200aa13bc135022a08a41a79233219204dc10d84090ace419413382131e3508a608a850b0452098e034834d0d2a4f1429885a4845315c4114811500d20d34164831509b209dc13185d2862b19dc2b882290cf24ccc1648e1f089e04d408a806913ba04dc13387e1062a0ed45fd90e48593045403489dd10a608a42b8857b026a04dc28582770482)) (q (ReplayFast.packedGroup 6 0x26cc14f82a51c2243041c6429f8d2a080435a85f5053e362c31f409b813614e212ec40d01ca18fa082c5390006026e34f81048007000c03ac69b0a722e4c40f40038006026c19b82db0d6a14e471583371fb60b64779864d0506358c07b87eb06060cac39886cd1ffa376c02180748137000c35a8e2b0a720a0c04d8293051e4be4810916f0cb62b1a04dc0030d6a38ac29c8ef3050609ec04d423da43a392c9f58ca6813738ac29c87eb00b619bc65393eb1c9617d47ae8ddb1cf231aa02dce2b0a72086c72c8f188007000c299828306764f1429a8695047a138c16c827f04f6016c0dd825d0a1e055c0a88db9013609443f5830f1226190416b8c6d1ad23ef48078ea5203a400c02180f901120c2424e81ef2269026e2718567106e1fc41d78fbb1aca3ffc80c8383008603e403a87bd0d962d8436b809b1bf10976141833b278a14d484592190bdd016e19d93c50a6a1a54271805b136636e44cf852304a21ea412e8e108f53086c6d782a9066a2d7c3d4894b1be206043d6cd390b56356a291c21b0ace148c1d7894b204a3ffc3de85ab024638447af405b8436138c02d82510fd634346e3899e80b7138c6dc805a8e13371c3f845ef89c6159c41b8933261642ac1d7425d8f5e325a11ec283067609fc13d93c5047a0974299c29305b70a3ca05423d8a6a0cec34a82b902ae054401c90e31cea444411e425d85060cec9e285350d2a097428782db1cea442429990c1071514ce73a828304fe0aa4055885120c20ffc02a82ed02ba186441442db86761a5424b805502ba048c9728c9684bb0a0c19d93c50a6a09ec16d825d182d0b6e141827b06764f1429a810512ea3fa2082c5170a69016e10d85670a460ebc6b28e4d030e267a001c283067609ec02d84e3278a14d40018293051e4be4082807b221e055c0a8850f03b2020406880d51d9617dc20688090f5214cc1878fe505b617bc6b742db904637746e882db1fb917be2f485f319a914ce34a892722364352082c53506761a5408289b3273e01441b7cceb0715041610d92f9051e0cec34a84e32432145c2b385230d02252c4658105075e40947af8df91ffe25a480c410594de1fcc2f485f324ea265a001c28306764f1429a84ff0d2a138c13f827b06de17bc2fa815702a2143c15480391b72362c84b8533067a0f1c38480d5020a3b2c20681d900061eb4636830f124e3eea3d6cd691ec634dc02090028bdf09ec2f7908b123a1eb21b7c28309c609fc13d821b06de17d44d993dd0552102c6c5833d22123b2c00189490f533bdc6e28f1312d23c5a1b7c28306764f1429a869509c609ec90c8db90a2e1fc433e8c770f8d01ee0ee81db03ea2a9a02dc05b25f20dbc02d92f905060cec9e2853504f6305c24b807b07fd148e78e91d11e35016e141833b278a14d413f827b00b6148c2fa82a9067a044c86945238d2a17bc63b87a8867714e4637405b84fe09ec02d85f50675016e34a82830d4a09ec02d8517222e4d8c33e8b1318ee148a02dc27f04f60aa419e810500b520de2b384e306f62b7c80c482f896a1922414c359218d208e4af8a8e8627435c189405b80b6305a40fc515204120267ef8f611bf60b8469348019ef612a47c147f39c9239142098e468fe3159c3208c6d075e409a11ec0b326e608f40ec892714d50bd670882f48dd74ac4341425584aa1baa3f5d1791546102c1e8854e84ef17b413b47c79b06148c90682a68f8713bc01447b793a626823d7c25125c91eb6304826e8f531a5488b820104de4d8c130479da41a43f23c7d20d1fd91e2e34b83888eff091c59e47719292160a1ffc3ff09c51cde0a881dc8e4326cc4564709a212422a375c69505060e1c603929f0bb64d340b946c18b4206947d98e11015a2c9a357c283005617e492d922105491a964d992408d4314e471590668c730d5c31c463f980e2c32286c2830c7e4bfc286869f8d2a3332348c63f25fe00ac84585f9216e26ea128d2ff04a2183a31fc283070d0c3e90c815702a23ecc18742558d2a1ad414190a30b364a946ce825515b610fc01282a51c22362c34842558506166c2ed863f07120d5434092a5097e4bc485680231afe461484c93ad24ca034412a46918b360a0c34b82548ceb47e45a4466f86be33940ab85188bf30d6409185f88cb72a7c2f48ac88c970d548f34643a15a125231dc2f1054914ce2fb8532872b0e5401c4639849e388230ece111449183e279881e8c1b0d547a245f98506208a28fc51f18f117d602c826e8bdf0a94154827f067a425c9f445eb8cca124a2ebd3f71d3d137e16188e68673090409b833888cb038c072864a84030d5c13d8388826b144470e851881b70f0406d80b305b21194326851d03761a6c015833713fa3ae409a84db09be0ec42fa839b0102359c7ef8dfb060600f4397413581b611941e0851d066e4b441978cce81b7119406d84df09b60f0428e869b005608e400285f50bce0ec4100859b1a7618cc8e28135059a190c246839b0342076c3c08b49189e2692100ca9d16f9036e01584650a3a0f0434d85a7251a493c2f182390bea4c0c2eb83b10736036c2cd8d3b0c6608044a79267210619e4152843f0a21178e234848e8baf2ecc28145d3a2ba123a2e8d06b091d1736137822f22cd172e1a9858788d200e2232c5a708c915c62c3867d0ae10c56648831489bb) (q (ReplayFast.packedGroup 6 0x484043849d03c6018400c86c3053f063c740817b1c7a036469f87cf03063e047bc8da11efe23747bd83c91f0a0a647a4932b0e72092e3a1886080333e143e7847d01720b6414f829924e200647a48f6b07ce0fa4113824a853f3e147b882a10caa0a7c17782fe80330a649388f491ed601342d5822700311b0e0438f851ee21954181829e8cff04940ae81630376074427f8dd5069b1214683418fa5fe036469f87cf1d92063c71e81bd023606247c08f79069a007c0408411088210fc7bf8f851ef603f41e4867f0ac73dec032849d0f9e07fc70785150ac6003c8798f6a8ac73dec7c390852492193c2b1467f8f9e0d3400f80810882176e4268f7e869b44b47c1834d0882214a1a6d12d1f0638f43e78f7900963b240de820324ca4be40408dd503aa008c07786591efa3e147a4912d1ef216ac0b98175215a03948218f7b1102105c8f48a28831f048c06c8d3f0056488409b816902ea410c288851b031d0366101806f030e063468a8e3d1f02048c3e38f8301b20d340ba81730f160394206843b10a50d3603782030f8e0d321abc02b02c10d360378f79259a20047bd804301ea472c8c042b58cb23df206cc06f04061f1c7c181871c7a345407a86810cf619fc06c8dd5007a20dc1aa8357069a3de442c82b51ef6200436142b5824605cc97f80d71d9206fc32c8f7d079e2a8c6cb85db1e92222c15a8f6a90b33de401e806f08224b3421590ad1efe45b497f8f7d13663b240dd8658906f01bc10181871c7a455c68a47998056058a361cf7907921e641fc42cf8da636aa06cc06f04061f1c0c38e3d1a2a03d402f883722ae07ec764808701c601540468f8303ce0d541ab8ceb078e03641678f6b1bca0e7c5ef853f1efa0f3c7bd8801259a1b0a167cb47059d214e2bb8f7e909f04b49b5484d8aee3e0a41bcd15025a05ca414c53d2659208e6778ec8903f15e477f47c79dfe1f1c69f45f7894217da3e7cecb0f9e3dfc7c185771dfe042408782a690131b346d547f38dc61fc60f081e30fd73b2497f8e808fbf10c47c247cf821a044c15347c79a2a061c8988e3c8f5f06a47d2450d872e14323d4c5710001093e12783148f4b166c58b43838706377a3d1c38913251e76358857e839726540e54731857e0bda38fcb0b21c51c265858cce84b706bc12d42678aba4ecc13386b28d472d9406d87de8d3f460c5844691941605145cb468592e613344be465b8a964e6a32cc3cb090631a4619809c87030e04515463f80424f5a319c089231917e61fb85f905260a648428f611f0a3af481445f99ad217046b345f78c9e134a2fac03919d6303a2f7c1571fd117661cb869518ed0ec62c9869313e1000e00185d884d704f410490d08007300c0018c5d076218b462f826b2326316a1d8c26b18b6464c1d8914b16f20ed45e785ef18c217d4631869504d6316c0018641072e303412f8f628beb000c9dc8c5c8bdf0ec48a58b790d6a0f6463143b1876209041358c5b23d2317c0018a0518b90ec61da8bcf05560ee491d8b7884d709ac5e783b5180509ae60183b118be09ac001929118b90ec60018bb918ba0ec48908c6287631ad4601800318ba31842f286270cb22a6c96793250482452c3258b788007300c1d8869b25b222fc1dc8b7900560e5c00145d980562c1202ec39700b90ec696c85f9076218cc35a85f487634b642fb859b00562c1462d85d916f20ec48f58e848bb31764630836b0bed17662f78c6300562c1431f8a9b0bb2200c62d415b868208e4719815a8c7f4d9432685ef0bf33be463145f78bde17d628e8c628bdf00ac45f8c030bb209ac1cb805a8bb3300c549826b87722de2114c01d0451095e13582570071165608c8d428a6719dc33f92e725c9148e29185b50b2e16545a184468a47464c48b44ab80ca022c251910c881717941f8438d83ba07640929220871308245104383841226420a7c383000a019c28a859b1a764714319814f0f4a176411a83cf0712036c531438989e647e445e8038829f1a141c1814f0d450e0e28e92dd0a36166ca0b8633070634ea0a7c51b0d36019c28a8d3b238a18cc06d838920963afc117823511921e9433c852d029e025c4b2438982ae144490e867914c50e0e3378021006608d453a92c48677357c6b2853f1a450cd6015839a8657034c071821f03b90c3e0c181851a650bc621a91a3126108961128417086234b216dc22f005609ba16bc4131a110a7e07f90dd226e0b6423e810084bb1bdc3a184a90f46352212ac6db0bee46ac324423d9aa23f1420c8fbe844b3c842128d2a827f1f3c3eb41058db631ca04dc40d081603544324075a28e2472035c4ad0956402a02dc0750007000c1bb809b00b616fc8518e2b1f023bcc82181050bf236540dd874b02c6496c4908ffd00763d746fb806b08fa04fc9108d62827f089407693f30e3d04168518e2b1de648747258691027d016e04d8003020a04dc11e8e2b00b63bcc82187eb122614447fe806b161e376c02885c8847b026c9e24105a78a38ac11e8ef2813714e435a8255000614e4082809b04ba014404080d10c7d097697c807a8137041429c86950006026c9cf805113662f42082c0030a72097434a82010d6a14d408282d7053e055c0a883890cfe0d5416d8251070d0b6e15382a5066a0bc43ce83ff0e110b5e34f8516820b000c29c8695020a) (ReplayFast.packedGroup 6 0x3dfc3e785790ae63bfc6dd8f8284330b7410c42ff87921d1488587190eba4cac7a482991ee203fc32a82d684330bfc23e821885ff014c7bf8f7905fe13fc00387cf26c234fc02191c30d961c6474f83ef1ef60f2c8568f7c85ff1f3c209842b1ef6237469f42dd8a36001c29891ff139508660298f7f000e14e435a837a80a7014c91782fe80a7014c28782ff043247d2029cf7900a613fc00387cf012612bc27284e705ba3e046d0843b0a6234fc2918f851ef60f240208f49063631c45a18d8f00b2143c00387cf04a20e1c34c8d97069e06ac3cd431b85ba3e0400380530f9e12bc2728f850a620c6c03389ca863711c417fc0070ace2b7c7c142dd80a612bc28d922f20de1442115c5751dfd08668d991b081bf364c764405388fa014c77f80df000e3de49a585110cf219f43408129208605d47408219045634fc028843d20a23e1435685df056b27144ab89ca845710447c0847d09fe010c43486c90d961bdc38c83ef002a1daa10cc0070f0245dc211899e81bf13fc6d08d3f1ef21f7c07a80df0086001c03986cb0e323a7c1f78f7b078e45b206fc043000e104421d80731ef6036636587191d3d014e23e84ff000e014c2088f79269642dc74080d9088210ec69f8f851ef6010c74f87390e821d0c12e86d30f763e0c6e18f87209a3dc206cd0b71d0204dc0038511245e410c5bf8ec91b2625dc01586f90436259438281bb250e491a029c78100a638546394053895e3e3c85c400781b23bfc1158d3f00a6036477f821b0376036477f80071efe037c6ea822b1a7e00f40768219039a3b247bc8e15056a104421d8dab1f0a0a9c7bd86c90d960f243a186d7249202747c3847d1af50ad606f8dd5045634fc01e80ed000e3dfc3e7909b09d23e0c25782b48433036477f80071efe08ac69f82191c7908ae0038f7f01b23bfc11584411b420b3e16790eb0a750b3e35a8104853f4694040422b800e3dfc06c8eff045638f43c08051087a00ac7c28f7b000a1b7414f9221059e2e1464842cf800e3dfc06c8eff214e3e147c080d91dfe3e0c49b86b5214620cc12a9084853f036477f81cd1d923de41e480651f02037c6ea8049010a001c7bf904f245e088c85390b71f063a049898121272508ae09b80d91dfe3e040bf8e81213e037c97f81da842f04cc15240df800e3dfc06c8eff01be074c71e82171a7e08660be8db51d01085e06c8eff01be073c0e98e3d000e3dfc97c84411f0205fc9d28e8081bf036477f87cf0432037c69f80d91dfe07dc740817d22a638f206fc0071efe036477f92f9009e11040158f81026a058484f8e3d02fe3a02003c00701b2086c77f4007800e036477f87cf03a638f406f8d3f02fa283474040df81be3dec032800701b23bfc0e98e3d042e3a047bc83c9009e073c76481e9010e4be4208849d023600640258f85037621843a287050e321af4923918926560fc42c5834b0455085e06c93a71dfd037e00380d91dfe037c97c843f00563e0418e8e3d02fe4e9c74040df800e036477f80df1c7a38c400380d91dfe037c71e90d905b2074c69f8f79008603e402f87cf1d0215ac7c18f85093e07c410b81f51d92021c14f8f710606312a14fc2ed050f379442240df9a7e3de421580f901b23bfc0be8e8126d64bfc01a8ec91f0a0a1c8bd8aa310723e0c7be8f870a7e11fc99680df0bed0a1e06c8eff1a7e05f474081f702ee3de49b5829f0f9e100c143429f8856000a003c0071ef106fe18b84bb228d062e07987b10139014e7c0909d031642dc71e4007800e009e2148f84800f37542428049098a014c00381bf004e024c7be849107960fbc01584ff005a00744108163028238f2013c31f1a7e017c24280f301b23bfc13e87fd0d961b3436b91450ed206ec3a381df100e009c17141bf80a634fc6ea809f8e820b3a003c0531a7e3dc46ea8809090a1b643a9875d0ed24c6400382d905ba3d247c38f6b045e35dc18d82d11efa180441840539baa027c02980511e9238f47c285ab090a012414f871b0e7a4cac0df83f4853f036477f86d9228a06ec0e0892d1d91063e9b58e80813f1f3c0408dd5090a01240798f85013e0a647a485ab031e3e1c32785f70eba442c39e87630f760fd42ff8f7b0a4e10fc7c0418f81b23bfc7c280050f9e020404f8dd505323d240c78ec90b5600ac0378485009213148268f83053e1c6c39e932b07ea005c1e484ff049a3dec0a0843f1c7a46bc90a429f8db245140e08573032509f6250849f1f0e41347c1418f81b23bfc0fa8f850b561214024818f228a1b643a3871b0e7a073499583f51c7a06fe00b81410499063e06c8eff03ea1f3c89e409f9f0a00ac6ea848501e6036477f87cf1ee20a8432a809f1d9207d40c784d30eb61b5c89e9144831f131424e849b093e3dec7be8f83079e125c32d409f8caa121407980d91dfe1f3c04f8825000e134c7be8f87093e3e0c4a689b9063606ec0cd8f6a813f121402480f30eba1d6c39e86d7228a027c0dd81c105b20b7471e8f6b02c20b6c27f85a707e903663e780d91a7e063c740818302f63e0471e88dd00a236847bd8f791efe0f24209802b01fa3e1433f8ec902420bfc6ea81bf090a45141a6827d053e15dc36f91a11ee21d7c41242ff831e3a040bd8e3d01b234fc02887cf03063e047bc8da11efe23747bd83c9082600ac07e867f1d92)))) (q (q (ReplayFast.packedGroup 6 0xbf41ce82cb05763daa1a6c29f1f0607f40958b0d23290a7e10c8422845734fc07c871a8433037c6ea844f0f9e123410c8f83045606ec8e08d3f0e3603d47c48efe84570a7c029921d0f9e037c6ea82191f0612342578f81089e38f411591c10fa234fc38d8f79065a03dc2828a411ee21ad493b422b8f9e037c6ea82191f0608ac7c0429f8f9e037c6ea82191f063e04439822b839e08aa10cc48d0a9607f432d896f006a008c2d090d5017244748f540df84323bfc3b18f8301be086477f87631f06014c71e81c303163e0429b81ff04f21bc433f42798e26175a10ccf8100a638f410c8d3f01da09e476481c10a7509e622782190ea622447c1421984320f3c84682191ef212dc0298e3d1efe062c24281bb03823b2484f8e81053e09e47c1429f81e6127c34c42199ef23dec7c0834d053e3a040298e3d0a0a105410c8768853f1f3c0fb829e869b3dec7c080531c7a001c208834d098a3de47c285050ed23a045c28f8326261d143a490e90e761e242978ec90a2a49123b4cf7b00a638f4101857f1b4e42cc989434d9f02014c71e8f7f03160704764889106991d8e2ba8f808ea734fc076871a842f1234856843d1a7e03dc10b8f708e373e047be871b08151d1e0298e3d03ee07ec4118efe8e373e040298e3d1a7e00fc00387cf095e1c6c272841100e61b243a186f71b4e3a0425787cf09ce3e047bc93131ef6245c11580930f9e451c31b86b11f0d1c6e0298e3d007e001c3e7847d091a37547bc842f089606ec0e181c11dfe3e2476446bb85c20c14328872e869b15cc7c1418b9efe3de40138f7f1ef2451436c86f1000e466c69f80531c7a011435d8f81069a13fc36f814703163dec21f85348317451436c873d22161b54242808500ca062c1e488a707e21ae4122c24526d11b7e0298e3d0232046c3f5434da28a1b6437880f3008a0d3400a81488d77451436c86f101e614148b580150699062e24e84850826062a34cc08500a638f400387cf023207c43728e6f05fa1be450a86d70f563bfa2ffc0531c7a3b240e08d3f01da001c3e78f7923361bbc7bf8f81095e20fc2738f7b259a0f246d88f850d921d0c451865f1f0d15a624685ff1baa1b6436b808501de1bc437d86991d9220142b4469980a638f42208007114a1e222b4c56903fa152c44145699ef601940298e3d000e1f3c7c1880103ce1b8c73782fd1d0207ec8304475895e1f3c23a86991a7d11d635d8f7b095e014c71e80070f9e01bc36e86c90d9e1d0c38a85690376070c6ea80b710e63e6c011854b259a11d47c1825d1d0246fc32592448ad312bc00387cf1ef2139c7c287bb1f0e198c0f285688dbb014c0388e3c8d77014c71e80070d7634fc01f80f50dba1c4c36692cd00e51b767bd86bb1a7e03d40298e3d007e3b240de84af000e1f3c272841100e63de436486cd0e861bdc2eb8d9323023a040ff88008d7712bc3e786998882139233fc0531c7a06f408d80071f0245ac7bc45ff80a638f423e848d0f5637522ebc7cf095e014c71e870722b6175c7b890451a21175e0f080070a45162e00383170ad3148c7b8453b8dde3de229bc0531d0238f408d80071ef245ac37685278dee4c1a291c0fb2281100e989883b22d50fa65c882a6869710fc8be431b897a4c9a0afcf81024f10b47c240c5808621a2029c00700a60c6c20881271ef2057c1f481bb080611f42468dd50092112c69f843d06963dec74080c5013a1b6436a86fb04ba364c7c180dfa6523b22062c31b024e001c20883e90376100c23e815f091a37547bc8049089634fc21e8f7b1b423e04029834b1d02031407792fd1dfe1d240e686fd01bd112e6d880ed232d100e093815f095e1f3c27380530896100c7c0444b9b4238520afcf79063610440298f7d0896048c1a58d3f1f0a148c0af805500b2149c6ea45239ef2014c225834b1a7e010c7be831b0822001c0dd85231baa36c40768483232d148e225812300a600ac490444b9efa3de418d84111f0a148c7c0844b00aa014402c8dd51a7e149e7a485ab2081148e7bc81270636001c6d0843b1a7e3dec2518e36842b12cc021800500c2001c3e780f503c6085487786c90e061cb417e80e9076607f49238ec888973a047be8f79024e0c6c2088007089610f47bd91690e8a1d2436b86fd1b263b2429181bb039a074477f8dd5009203bc35d4523800e0c6c2088127087a3dec8b487490dfa364c764805321f5112e7408f7d1ef20c6c2088053000e34fc021844b09421b2437b8d9321f63b22250cd3f000e01da225cf7900860c6c208800703762c7c6ea81d303a23bfc764844b10d1100e35a8924824f049c7c08f7f0af23bfc2018f8303f210ae3e7821e82db1d0c37b83f9002a05b2211cf81081715cc7bf44039efe049c2b98f808697048c0288798825312f499481fd1efa20a42b441279efe014c003834b1dfe100c69f802b02c2488409381290aee3e0c29b8567121e301c3cd440387d2001c7bc91c30d921bdc77f81bb233637540e88ec90aee3e0c8988d931d010fa6029835686973dfc7bc831b0822014c3e7834b1a7e23747bd8f8500560f2424e81610376074c6ea8049090a45140c582ff0db2229c39e840a8697086c00381bb03a6466c6ea431d8d9a43bc7c2431b8636014c4818f808637014c29a421990c2012424285d680a708647c0805305bb) (ReplayFast.packedGroup 6 0x3060058f7d1efe11fc07e80531c7a012c1e684a300ca022c08d81bd0316375409488250bee03047b88f871e920c5c40c85ab0e72416c87986b90c023dac11182ed05a104a63ae80f7a21645a2060c00b1efa209414c8f708033002c7be808b00a638f400387cf1ef2012c1e580191efe03f424d847f0182104421f8d3f1f0a470c98486c90da616ac381874f0ebe3d2422d8129104a18047648f7105d6046c0f0915b220a2c941598f6a818312f420383d1001602468da8566803312f421d801789d2101c456931c8017014c71e800b002e3bfc00c8dd50386062c41f80191baa005c77f80531c7a070c0c58f790096002c003847508fa15a469f92cd0895006600c848d1efe005c77f884d01223dec00b8eff0016014c71e90ad0182104421f8ec91a7e40fc67740c183fa0c6a05dc0070ef9024600b8eff003212347bf847d00a638f47bc800701763b24043811b03c206f406080f70f9e0bf41888de506063e1c7b8861105da024416840f780a6005c05d81d68183104c24e83c900ca03f4025872d221a44dc87886ed0e72442c0a383f1048a229a05dd329003212347bf8017109a3bfa00cc0c100323dfc00b8eff0016014c71e80bb01ee3dec84990ad220e14f421f8ec919de34fa07bc0f71a7e4704060801700a64ca40eb40f780323dfc7bc80072386092c36440c1802e3bfc00c85da81773de42088413215a3dea00cc0171dfe002c41f8474802f014c71e8f790096002c3e780bb1baa005c257848d1b3244e42738f7b082211047c2865f1f0e1eec69f800727f1005e7bc8093000e1f3c7bf80191a7e017c07c91c30d921c0c06080171ef612dc1e78aa31f0a03dc740812b01d2253450a81df1f063b2493d849f1cee0c446f283bf1f0e18440cf853d08f504ae3e7800701263dfc00c80171ef612dc55180f71d023de469f91c30d9a038c7bf8d3f01f2017c3e781ef054e09f482288071ed503de0fb817707d2451a00bc0071ef2006469f91c30da61d7c36487430d9a03e402f80bb1baa229c07b8e8126d6005c0fb801f1d92021c09581ed1f0612e48a8412b893a3de404987cf221a0bf407484bb1f0e18cc31483051ed60b5c7b8847d24e103de24e80c1000e3de400c8d3f23861b2437b86cd01f2017c3e78d491f064ca44a68ec905fa021c0f4910c8183014c71e81170232063a00cc0bb1baa3de400587cf009e0204208843f1ef63e1403283c9093a006417f86df07f6421406086f701ee3dc432a83030e6a0b649798ec903d61b0a07bc093000e1f3c0df904d1d0235247c140c18792014c71e804b0e721d6499583f11e92179414c82d701fe3dc200cc00b0f9e02ec6ea804f010210fc7bd849d1ef20f240328f850822014c71e847d016e040c0dd8ec9010e046c00c80c103da07a47c185631d0102ee00580531c7a02ec76481c10316037c07b8411215a4b3207bc053001638f405d8ec90382062c06f8d3f1ef2012c003844b08fa17fa06fc441059d02ee7bc80531c7a001c00b8e81023222447c180bb01be3dec4008d490e021d348c080f3882e3e1206fc83f001502ee00580171d0222447c181f100a638f408c8061010a3de402580070f9e3dfc07980bb093e3dec25b90ad142a104421f82fd21b6128205dc413093a02e66a487010e9a460200bc12b26d5002e7bc8017037602e41e784b7036a3b240058f8303da014c71e811b01be37547c0800722d61bb4381819d0a7a02ec239401781be375400b804f00163e0c7c087cf016e02ee246840a8173037c6ea8017009e3e040298e3d0f9e3dec05c80b708fa12347bf8f7910c24fdc47b40b980163e0c7c08f7b00a638f40da8ec90236001c0dd84031ef1005e0058f8301be375422787cf1a7e1c6c11580f71efe3dc4257848d0cca139a008c7cf0439002e05c80df1baa002c05980531c7a06d476487cf002206f42b58efe8023037c6ea80b9001602cc7bc87cf04f23bfc4dc894c8017014c71e8f8101be375405c8f790a0a012c2468f7f084e146423e81b51d92046c00387cf002202d40dd916b0dda1bd439287030e820fd41f785a7002e02ec16d800b1ed502ee02980df1baa02e428c8f790f9e38f40da8ec9023611f42468f7f002202d40dd80071f0245ac02584270a0a1bd43a083f51e9216ac7c2401180a638f47c085050096109c003804f00ae34fc7a491c30d961c6487483f50022091c4ad40b98972014c71e81b51d92046c06f8dd51f02001c3e78f79042e02ec05c81010376008c69f916b0dde11cc37680c10a7a45c210bc0531c7a3de402584b9036a3b2408d808701be37547c080070f9e0b6410c8023009e015c2398e391a7e3d2429e860100be10bc6778eff129a0bf41608f6b044e0adc39486cd0d7e470c03983c91efe085c7bd42199ef212e40298e3d036a3b2408d80df1baa3e0400387cf016e06ec8b586ed0e06086423b853d03d6067213cc0531c7a3e040da8ec90236001c8b586f10af23dfc13c81ff0a6d086630081bb1d92014c3e781d7129a0b048c58f6a836b037c6ea87cf053e3e0c2a581fd043206ec6c681b5003e00d409880b523ce360210cc2191efe3e0406f8dd5053e3e0c25c854b1ef2109c0298e3d0a0a012c0fe87cf012603a4003834d1d0204648b586ed0dea1c943a1874123323dec84987f708fa0fbc00b82bb0f2a073c40f42bb8c02)) (q (ReplayFast.packedGroup 6 0x1d3437e86d30f4239ba00cc0531c7a04640058f7d0946002477f8007009e470408190a903763b247c081e9082a45ac0b686ec802f002c7be847f1ef1002600488530012079c0058f7d00a638f40038f790096005c04680190822110421d8d3f1ef603d403986cd0955006604680171ef200240058f7d00a638f405d80191baa03bc24187ab0db21b5436b86fb113a0314983805f1ef63a0469f84b103f60d2a00cc08d00323dec061933b2599006600c84ff01920232061c0170012079c0058f7d018603dc25540c98f9e12c498f40c5802e002c7be8009094a079c045806501861b8a05dc01900163df47bc83cb0012014c71e8ec90a7e368c386875718d2120c1f08dd519de4be469f401980a638f47bc804b0012002c7be800701763b2408d81bd0a7e00640a440bb811a005c0058f7d1ef20f2c0298e3d0096002425281e701161f3c05d84e309d211f42588f7b00ca030c88686e30e7a1b5c1f787ab259a4cec6ea40c3811a03bc07a8dd5267634fa05dc0bb03f63a0406180fb0cca3dc2061c0531c7a046400b800b1efa002425281e70116001c37240bb802e3de40058f7d001212940f3808b000e030c062820d017634fc02f831d221902ee05d8dd526760232062c0c3000e03144a340bb802e3de40058f7d001212940f3808b00a638f407781c3090602ec09540c580a63e6428b40c3811a080c02980c326760772061c01700a638f47bc804b00163df400484a503ce022c0038d3f01ea4412046cf810aea002200cc77b1b45005e00b808d1a7d005e06182fd00a638f47bc804b00163df400484a5000e006400b841100e61b240628f7b237a0974740830301923e147b8800510da4212062c41100a638f43e7843b09623e047c28da7000a3a0406480e8802f01bc06280531ef200243e781011ef612c400b4101800e030c17e800b1efa12941fb91bd0b7e0c0c7b880f30cc620ba079d0851f0903260058f7d03f61d543a340c59a7e3de40298e3d000e3e04282842f0a322672046c009011a11043b1408d86063dc442883111f0d006637e86cf0db900267bc8f830032002c7be800909363dfc2538f87018a3e040298e3d01e634fc01f88690d9e1c5436587190d921c9406484990f9e14141e583ef08fa120c22984511baa33bc0468ec903fa003c074886d1ed6162c7b881bb24961f447a440f39f0600640058f7d0012128c7bd849b1efe03147c080531c7a10f47bc850501e607fc8bc916d214600d497b8f8518ae14540bc40f380a638f47c0850500163df40038e8102324be40998dd4818b3e040938f7880133de400c8f81024e03147c381e500323e047c1800b1efa022c0298e3d0f9e002469f803f01ea03cc6f2800f03fa3b240de853a801303147c380191f023e0c0058f7d00a638f43e78129001204041818de51ee2003c14c81fd1e923b2408d81bd1f0a3de42d583cb19e23c343a086f4801300647c0800b1efa014c71e806100123a040af8f7f1ef2141423f818a82bf01947bd8f8100a638f421e916d1ef24bdc28288b8825300647c080531c7a001c07d8f711f0a0a647a485bd1ef216ac28c8505136d04067c180c51f0e13040f280191f02002c7be808b00a638f43e786e30dd21cb436b87330e1e04a46ea808d009e04040dd81bd016a3b2416c81fd01d20c5c1948f70820307940058f7d01161b8c36b872d0e1e04a46ea910d0e7a001c2918f711f0a04047bc412983ca014c71e8007038604a48e4852305b2233c7b840c5818a3de2079c05f21b621a2062c31103ca00647c0800b1efa022c0298e3d0a0a031469f80f300c200240328e811ef6057c0c5847f1efe146421e88b88317002c7be83cb00a638f4025800707de1ce439f874f0de611640a4853d037606f49398ec882bf00640af413389061602079c0191f02049c079412ba7f61b8a079c00b1efa022c00c8f8103ca0c440628d3f00a638f428280f301fa03bc07d8f7f1baa3dc47c281010e721d0c3dd8f7b087a0a647a485bd0a32180a080c00b1efa0f2c0298e3d0a0a012c78683ef0b5611f40998f4881e7002c7be808b03ca0c440628d3f0796014c71e85050096001c88686e323aa1bc439e87270e1e0fbc23e84831baa013c8e0810103760b64291916b1ee2004c938830b1ed5031602f842f01ea436c06240c182363b2200cc0c11f0600647bd80f31ef103060608f828253014c71e81c303150306060800b1efa00647bd83cd09463de409583fb031e04a407a80fb1ee221442fc4129831e12cc0058f7d00323dec25183cd01823de409487110df2014c71e80650116001c3e787f10dc60bf40da8e81023205ac0df808d01d207f476483b7222906fe3e7818f0966002c060849509c906d60ff897a831f002c7be80191ef6128c1e680c11ef204a43ad812b07f601940458f7f01fa1ecc3f9864d0b7e0bf4314922d1f0d04ae060800b1efa00647bd83cd09461d14094c75100163df43e781291efe12cc272847d207e1162094c751207e4cb2060c41100163df400c8f7b0946019404580531c7a001c3e78f79018212cc2208d3f1f0a03d487780050d92079439682fd01d207f40ff8ec91d0206f410a40c180323de40058f7d1efe11fc07e84111ef63e1422380c11d9207f409482d70eba1d6c8858751114e4cb4842853d223904a600287cf0caa193c7b8915f1f0d) (q (ReplayFast.packedGroup 6 0x8f2122c0a70166091475f81a308de1a7c84a4131839e02b416282ed0c2600e483f81310d061a5434986a9228509e635a81d10166021c0458089055a09e48f08935110a47948eb883d112a24a213cc1a90b720a1c13c827d12090abe8f088af076a2212156c08b0112234414fd209119908f648192f90a6a08f41d78fce850f145c90c84f508f10a1647c88c3120e3e5c46d4281a69e099213ed1df122109e6043808b21ce236a134c08b01124822132c02b1085036e8f28888819f033c59c80da829f00ac57a40dba10e2632067c51d078208e434d80db04ca053c53c833512ee033c296821315ae0f147749076829f1a2c1e080db0b4e1a6c95d9297029e41ec29682b5256509961da8b5b2112260a06dc0db12aa099428f91fe84cb17c42f3826504f209a2132c26504f30f9c65a42658a3a08e46508ca5147e2aaa11cc68704720ab41e04239805608e428a85e70be209e4132827d029e142a13eca65173909e611c85f10bce099459a814f16610996015869b18f60f6453282648457123c24b80af045505f67218e8b02fa3552136cfe50625097605983ff21c5096e08983fe84b300bc0168224849700dc122c5a3058a089a118cf131e3a16ac77b422f8536141a115c0930b0d089e30b8e1b0c35089601c8b8902b9063679f830f0319088e7ea83c31e2908766218f3514b9086626f8000842f08c411783a6842b14640288134841b034c89741fba54207620c6cd1f031a39ca0f6c96503d7448c4c1406380c64f020f4c02b16610786390840683bb3aac6ba81811e55070642084db0ecd06fe0df893f041e25620dfc213041227820dbc14114a506d6015838c83670dcc53b40c38186073c85c41ad872e00ac0ccc22100b5030611280c0818707d4061408d811a49b2070c17d01c1063e01e844a8317079429141798b3e0a1208ac687022905b631e88c082bf131c1ee41338b4206da095c59b066504a669a8a06824f0b8479a411b827a1f8a081cfbd25b21902080d037074503de71783e30b0a09b2079c2f319160962078c6b30ab2340430240df86621cc2064c247103903164b08a6d02822aca061c1cf1229019e0338cd681833cc479484191a6502ee3c883628173483c29889ca811b009c5df4073872e31da032d2db09e648640088a98809f1c5c8ec40418d222b8a013c02b009e01041aa83a9004e152c3ba4027809e01cc01380410f52123c24a86650d8e015c5a8923a809f11ac03289df0985010604686b50056009c3d481990a3a01cc027848f13be125426d866524be1b1c02b82a31fca0a0402083a6809f066403980270d3a023401587a914ae1dd40118d810d6a0ea419f844f07560aac28e8a4d23ae013a039c02b00e5023601580b906aa066427984eb243239b404680550752152c24a40b98056486435a808d00aa01444f6849707362692046c19909e613ac039c0270f52023447640418d0201042ac8072814b4214395408d8eea066423584671b022cec1d44065833211ac0328faf13be0b3432f80a5147501ce90393ee80cb11ac4b588f516a6186412d81ad0c6e28ec92f8fc68083335c5a28040809f296c59983491979010652d8cbd1882227c9d74027809e0664020802700e602cc05880650a920242039c337004e130426b866680cb155434093df1de9013e19b804f08ce024c708805385f60bcc05882c30071013e2338033003e2b3a013c02717b64b042a784f9008202c41ca404193be124c2f5873124bd009e2a3802b0ee9006e8ab83850a2d0066584801a802f00ac56b401180aa04940e8815c801700dc011826e80130b247b68c18800f3de400c841100a638f400b8d3f007e001c1b680531c7a00447c08505000e005c69f800b1efa0f2c00c803f08223e140208f4900123bfc3e7871921d20fbc23e84831baa1f440dd81cf018245aa008c0190822014c71e80171a7e00fc00880091dfe002c7be808b000e10ec7bf8f851ef203e48e1847f07964c2436486d30b561d3c3af8f491b6e4cb441286010a7a3dc417590c31f06157c143401980063de400b87df1a7d005e00c8f81002e0b7200cc0171efe00440058007087e4be47bc84810922009c4cd401780123bfc02980df002e014c71e8f811ef21414008843d09621f3c7c288fd085a00ac28c8c5700ce14548c983c12629005e02985191c7a3e047bc8505002210f40058f7d000e1f3c040822925f249944ce80231baa216c21691a30906258c8518eaf135226fc4db937327c21492008c0091dfe00440fb842a8023006400b80531c7a3a0408c800b1efa3dec1e684a300ca002477f808b009e45a403986f90ea21b5c68e845b0a7a18040088f830a7e3b2404681bb039e3754022809d01e2028435e8f7105b2088c1578ae91ed502360048eff03ea10440d9801f21690046740801700e61be436b8705011a00440dd80bb01723b2205dc1bb00123bfc0298e3d011e073c8268dd51ee20114078809c8173002477f81f90f9e003c7b580531c7a04648c4408d9ef6002c7be83cd09463a0402780f307f900460048eff03f20042039ce8100a638f400393f0809f014c71e80070e921bf49f840199d023dec0058f7d00a638f40038d3f007e4b340279168802f014c71e8e810232002c7be8f7b0946002477f800708fa005c7bf8f790906375400c92cd01722e147c1404f8e92) (ReplayFast.packedGroup 6 0x4bfc67f40c7897e08d484192590baa0e941c040bf9ee63a3c76a80ad86fe4912053c1e7095a0c44692408b8112079c0e19129008a44ac045831105b215d419080a701de01140568fe1061a0c240038fa91fca18444248fd717e63f52056c2fd05b2044c332833c814f3f6c46783112045022e006808903ce070c07780710d961b5c3d5847d0aea1b2437b8045225644a416c805f012a441444e84ad0952156c9838ed3011640248099023079e233c7588f54811702b405390051432022c24340ad9d36029e21d800281170b6404a80030876403c76e900d119e491428a84fd125e35dc7ac4089801a079c0e180ef00e21b2c36b87ab0da21d8436487030dee44a4022912b00be025404580a70112441444e853d095a12a48088ed31432401c9838edf1d3a41f49228515154616fc2fe40a7876e0ecc070915b1d3a4bfc76f408b80e21b2c36b87ab038644a416c80950822022c00680710d92017c077804503ce441444e84a9202242b4803408b861a0c2418880071f6a40747f286110901022600681e700be063c6d8847d0d92227439690110952424c80340878a3214e403e8c16810b40942e2900a81071a5c141911e8033068410f400d801a0f6442a83b9112d003600c87930056205c042800d027a22c200cd1db001b00343e480830f72006435a92170fd1020e041800d010e022c04492010fb102268ed8083010e022c900889a8107225c8ed8083001a022c04280890a8e1f3405391dd0fd1029e35a8018811300343e283b50f91020e00c808b01121ad404188ab241222ba041c019001a1ad4041826923b61f92041c00d17c1006645a800d0fde021c04281c7040e1ed2006c00d0106003400c8863014e45d444440a7801a0a0200cc00d04ca003400c880f001a022c04480a71276475c470892a814f00349a788890f5e020e11e892280330034043808901b60b64000800d2296299412091e912550036041800d003208f41dc88568033176400c400d803245d400c800d000215c404186b5014e1ffc8f0880a814f1ad4042808905ca06e2041c00d0032000411e889b0ae2223c35a91e1115d0066006802b014e020c00c40a790ce4d3c40b40838d6a0ed444283251b821e3200cc7f9076a1fd2007c48d2445003600680190489003600c800f001a1ad405380ad1622020a056c6b5014e021c042808901a203940d08db303b60b1c23d933d16962e5412e4083801e006400686b5014e021c0428089010636cc6de88d90d6236fa041c4df001e006400686b5014e238404180d301ce11740948fc925a249fc18b93770199020e0078019001a438c041871f0d6a029c25790610b3a0ae412d922725a23ae402c83a51c46292c3bb8a6b1ca21a4c354822c814f020c04580850112124c6f08b4f11660afc0d081590e12383484880ac801b029c007800d257a003c042808b169e02246f081a1058e006435a80be801b0064007808b010a02240538de1169e0b1c0d086b5001a02fe042808b01123784753856d1c1a02b63588e08801b003c5a786b50116021400c8b7f1b9202246f081a503420b0c16380bf001a031c04180d5015a38045a4815700a234146ff8d471be60e5c35592450522381c7058dad1bb2060c1bc927a815b021404580891bc2020c01180ad14b20f4c47f86411c06376483983971be502b60458085169e2dfc6e4808302e6159c6d68e0915be15d40c08e071a0a23741a981b4814f006400780a7015a2c6423c83d51ca21ad411382ac815b020c1638eed0d82367a053c08308ee3ae41638d9f0342399a00cc00f014e06a43d7801903522d3c056802b242606a45a78b4b1c72395a056c1a903b2118c8a88e56814f225c1da88748033076499a81f90c1d003e35a8019048a003c00c80a701663e9404591e1118a4b7c46640a7810e022c900891a8033003c05980ad003222bc1dc83b510be4c0444240198166006405380b3025613340e7412b810e022c0448eeb1da20bb446c8ed71de2194477740ad9b52055491f40a7810e022443391e50056205a00cc7af011602248f0829e801f1ad400c81310346069c00781a901660abc156400f814e02b409586150c360b140078314826304c4122c23d11360ed443c423d810e022c900413180321ad405681a5026204ac48441318d6a02cc1568087011602248f0893526b2246a00cc6b5016600641568131163211dc23c80e5006a0f5486a8e51044f478445781b98772217a098c2ad03520aba00cc131265202b412781311916090435a81d1015a02cc00c81b911420ed443e41b9849610140dc888f039f0ed443540198166092c0e880a7015a020c0d0801911fe305c0e781b926d223420e7c08711c64a2448841b98116021424583e711b504c635a808304f204c405380ad01661ebc0d081a5058e4c9400c824b02561e3a098c08304f2322c99486b51b52073c0e880ad0166022411e827d02620bcc1228315212606e4239822701ce12ec2cd853311fe0a247c891d10b8e15dc7e5427d8d6a020c01b80350b4204cc238846d07aa305c86a827d0d6a236409985a127520a1447f423d84f2322c35a80ad016608f401a85a108e211b41ea83cf21aa09f446c93a911fe020c0e88037182e0a1213ec0e30d6a3edc7f88693046e45ca11ec08304f24ca435a81d1015a02cc09882f3048a0c5484984050112))))) (q (q (q (ReplayFast.packedGroup 6 0x3de1da80e10d2a0e5c63b8bde81c33324070851d232603dc61783b9174903de66480e1019d03ce05989f30a7200ac18386390cdd03861ec8cc88193091c591408b86aa0e9c1d482cb034203a2044c4d527fd01c62f980f680bb0f94001404f8d6a2eaa006c00d0d6a0172006c00d011230da006c00d0112293c0158b4111c22b140458070801b00ac0448a4f001a338c676807106060c7c1da8bef1682013c562808b8116049a027c02b149e2d042c4820f123e0b6402782ab0c0e475c3bc83bd0d624c042bf8195115247640a18dfc801b022467183b517de0034562864b07722eb2006c05d0112247c0158b41149e091c08f836b19ae4194533800c8113022405dd1930a3902261ec814d07822e9202ec05d01122fb41da8c348113308c0158b2d00ba02241da8a10811302ec04489c7041e0ee41da8b5d150a2fa41e2831f04be0e5c07940bb841e02241dc83b516ba02ec001822117ae2e7c4c140bb89a217cc09d408987720ed45ae83d917dd0176044805d017600ac1dc8af681770ee4956813d131d0176044805d00562b645b78bab041e02ec5d489c7078a29ec18f804f0556288c5d3936510de2e92027c3a707560cfc0ca804f06c502ee0158ad916de2eac10789c714f6479c1e2833f063e02ea044c05d14060ee450e405d86aa0f6402e8a4f0d2a057c08d405d87b201740648c3680bb056c1ec8cc701120d54107805d0332322c1de83bb07520e9c0ca82ab0192247c67686230c0e071403886690b1e16440a18139064e18ac070419981922b1208dc2630715017608d8ac5157e1a541cb805d0dc22b04138868d0bca102208dc3550c9606641d483a7032a0aac08d886f139d06666718cdf2522017466e415b80560f645a080c98d2a0d541d49273072e0e2a044c02b0112271c57b408982b60324044415b938e30da044c15b033202246a04199985e040460a415b81123504617898f0912056a064cfcd183603242f98c15186e0884001418f841e4ebc219857e82bf0e5c527415b81ba000a0a6c3770782290c01584e1165d03be213800280cf1714033402989de1574014400d841e091c2bf836906c60ef41dd8143027219c43368345078a16c4359800d01dd02b60f880ac82930d6c7d540639bba018c7b28de8824f049c1b441478db6451a098cd7d1d5a06047974085810a001a094cb01076a2bb2054c129199616f40948ccb04be02a2094c12902620f6466b4131938a04c4650802b173e2cc209dc79d0cad04c6094802b0b4e24041cb81988253309c1dc8b9c815307a40948cd5156e02a4665880319ae04c45ce8fcd0be6000c11089c50efe3282098c0a91996299455b41298d6a02a46658ab70472335a054c129138a2adc35a8cd50152309a094ccd7005604a4598412b87b2033a094c3d902b62e72066c1e50606062c38a80cc823f2eb48a58b40823b065456a400d801a057a085c00d10e103be00688128197003406540e7801a1c8a070c00d21e1036e0068c3081a7003435e40cd801a1b9a063c00d0e5902fe006910c815b003488940a7a4624b644708a7d108214e2045c13d13950226104820f131d01c69088c3680c7377457082df1ea5003e02b800e8027061c2b0800d0026104405f80a703ce070c07780710aee1b2c36b87ab08fa44a4022912b0d92349419080c701b6018c04580891fc2042c2589029084a403a045c0e11d0e022c77880ad1f39022e208810b09620a447c984251f4d004e0e180ef00e21b2c36b87ab0aea1b148749129008a1b340458147029a004c08f89eb049a079c02f91b7023a0b8a045c1e7038603bc0388577011602fc05386cb0dae1eac87487190d9244a4022912b0d9a017c06680c701b6039c069811d8ac2201a069c4cb05c6090c06940e78aee121c44e830d01c23a1c07382911d99039e0568f8a81c33b6474b80ad1eed034e069801502760fca069c00d01a60522066c00d01de070c02282e1064203341b1889d02760d1424380d387b61ae205fc00d03ce070c0779129008a44ac05f83210ac24412066c149029a04741b140bf838615dc89482d9017e022404588cf1fbe10c47e940bf817e070c89482d903ce011489588cf01b6031c05380710aee1b2c36b87ab0aea1b241018137019a0a4450c829701a5036e03885270d91034e87a805f01de3acc7418e7b061a4ce444e907b09fa121a066c2d9119e11f414b8a19012a4bfc0ea8ec51dde3b9c19684fc817f031c0f381c301de01c42bb86cb0dae1eac23e85750d921bdc022912b0d9a02541018137017e034c25484a5260e033406d8fe71d2a3fac849854d248a0df455140dba5fe3a4c7488e8f087635b427140d3801a1bdc02f8d2500c6201c1db8f691d9e16540568e88818f00340f381c301de01c43648703008a44ac8ad8da30766156c88240bf801a01c436586d70f5611f40f380ef0d92017c04a8203026e02fc18680630dfe227425480c725fe03360ea8948818f3a4474783cf1d6102fe0f381c300e215dc2ba86c90dee44a416c8045225603342549307017e031c1bb90811d8e491473f40cd83ce070c03886cb0dae1eac23e86c90dee44a416c80452256080c09b8d25076e165406980cd05b23f9430880ad1d22120c74640d3812a07547318ec706fe2052063c0d3018e3b1c4248ed681a73dd474a823506fe4962063c0c7019b) (ReplayFast.packedGroup 6 0x30540158af5173e263200cc14f00ca309400c8c2900e2000c00d8c1507ce06dc4c6401b899a012c298822100362db49568137243a00344c6818921410066266804b0b12188c5188cd3280200342f28003015200645b6898d0d1e2984043406580ca302c0158af52326019c50d92d900961ad46158c290c460214054408781e23052042ca81001a16343468a050d660aac2ac824926aa113c5e185090a9d019e96c80a900ce2384546406780ca302c04c91931852012c35a8c2b00562bd43118277140a188400182ab1786122460a8349023a47ba032c02b15ea012c35a8c2b2326226452b8aad00ca286c0808c15091248c42da82110006238428d837127b21564474406580961ad46158c290c46094c4708001151a2f0c16a82b105a60e5c081404ba32230b200dc531257e08845b692ad23fa297a00cc02b15ea08849e28c150a362634286814125020032005c02b0036006400582d280330064a09815725d213d46a6808517662d2200dc01928264ba433c867d27a6016427b85310c7e059410a800b00361ad427a84ed026e35340068489172a125c24a844f22c2428c025829105f6019456f854080cb086c006882700ca20ac2a04065a55a1a245cd404b90960a8c17c86448033002c00c802b010e4b6494e804b022a02f200cc02b0031012e03385110a3204d433e896680330194006801900ce012c4e540878016006435140678032002c53e86a28033019403380872696490400c80890166140c0004089a696140c589401989ba02bc604801903b5021e033934b00ca05440ab80850cde17bc01c813b0166000423485e31f6625c2042c157006e021458982cd0365021605981d102920002033c0650ace002c0339065066a396410d8f1a80cf1a1c1d6800b019e464c17340658a56002c35b802708c1012e59b8a4904d62f9a007c4bd0121002e1ec802b00164d2c025806501120884007848f249e178c8ac806719ae103c223856720ca021433e88bd02a50216043851702a208ac13d8f910c2208fc14d8084810f19e47f4827b04023e4414d8611047d019e227800d044214a483284ed0a81003e033800b08761e94033843b0882136c015800b2696012c110808909ba022c8c980870a2e19f40468c1704f618e432282a30b9a0b6c007832b1fe102360158065015e0982043c13702a2055c7d985cb005609ec31c8645010d019e015800b00960194110934b0112144428c866f09da19f409b863900ce136c322808d001a41944798d18811b09ec0158179087a021e09c82a280cf002c044822100ce0dac35b406786be2172025c00b005601942b3822106ee272c0258067010e335c72c821b20ca00ac0468215087e0a547978f430b8a3c0a046cf2709fe11f42088d310086023400880551d8604d485e8129026239c474f87390dee4bd2046cf27008611f424a8dcd154636ac06c8f2e810f00ac00580670c7e1a949a5822106ee10442df859b0d2e0a0c8fb8e6b0ace419402c80551cb2086c6988f031df63734076880c80cf088428c851b1cb20232025c00d269608844e584ff08fa104403385190a2e396410d867909ee410c7898e2d04020a0c02580870252343478a817303fe3a7c78d87390ab61d0c8c04067844200ac005934b0d4a272c27f847d082204dc04f851b0a1e396410d8f1300ce01540ae8529022e048c0948f15023e01bc0c9412988764fd208fcd29008639a41bb8e9f0e721bdc0b785670f79019e78984ff08fa104424b8dc5088210ec0248d2900ce3c5204fc02b0d4a144410a904305064582033c09f1d3d002e005822100ce419472c811f024f1e5c28c411f8056002c11080671cb21a945898055026a146c046d0650af9019e015800b0d4a08844e5808d04a2396410d80670cee1a5c2da8129024e210408f4127a43213cc09381250c1e11940e086b6824f4d2c015881b1c2201f402a89f30c8233dc77e8f4703ba16ac3f040678056002c9a5821b044239642799219011a4ccc2318251245e1a9409388e1029a056c24b843b00ce0a0c18c8d4b19ee431417a82911e3d019e9bd8cd70c8233dc2e38f3300ce3c1a0adc02b04a2015465481f319610536470802b26960944279921909b627cc19b80550cce32a4658887b0721049e015800b0442396490c812713e61fb40088ecb2669049e110802b024d002e9a5814d09b6493c4f9800b243213cc128905902a207448ac80390c1e133c13d84650ba64d7c1c3400b84424d2c0a684db21c6355c015914d011a159c83290bf088e056c1368fb9204a3ffc27885ab1ebe0a640058dea82b7419426d829d26be378c30f847b15b62bcc66b414d84421ada09cc24106d22cda046c22102720234059813b93e61ada046c02b04421a9404686b68273088409c802b00021a94589809502760236046914c827739644e58c2d157a350449e821c82730884015802700023964093c11f14da2cd458089c713e9047e110922f243204dc28d84f3024e047c62189950439049e54b8c8f13cd047e11080971a8230f450985bc81ef12c40f040e18c8612c457e404f9b8e000a006cc2300562cb41dc89c101ee084c00680e11a82013a08dc5ed000500364e0811f01c200340018531173e3272006c127023e00345c4811b01c210440d68534823f047c093c3b91731047e9e280e0823703dc47083b914f5)) (q (ReplayFast.packedGroup 6 0x4440a8906d038a07241b4804d040a082c38e404180560102092ca3711523052020c027032a037c0ad8125008215743ee412581161adc051c04b0031009e04581150d6e238404f933d07560aac05180270395028e06f933d2602056c1d4833f06ca010602083b90331022e35b8bb301be0b1c9bb91e706ba049405180d101160cdc6bc40a3a6ee18d45d98a3b1fe6028c75c4125858e198417940a3858e0e9c1ae83ab1166034405193c303e62cea088c151028a04aa062c1250362052c0b340bd9d3a405c0c281831ac2443c78b409d836e06d2041c0df254600a604181110052055ca07855d02ae150c0ca8c670406049a014c0df0222000404e809f031e00a40d085b1048e04f2014c18f005602f404f81ad07ce00a409c4083810609940b24083810606cc05e80df0002027c0158bb3022203140a4818f09de1a3491b93b72511031601980370b4603120a4c09f013a2ecc0ad8fe9012d02f60a481110aba40fc05e800b0d4102f600586b701be2ecc00080bd02da34ec8e282cd08d219d433c8681188e1dca0a6c093043d031601c82cd1f6e186c25d87d4813b1adc32680df034500a606f836109fe04442778029029a03146024029813a053c123811116460da42828028834316143348266829f091c8a5814f07ce2c8a04ec3550222037c0dd83a9074e065415581a1013e091c59184cb24c20f9c1f683df0646439c9a28001094a02743008c448343037c951418f81be04040158117022200048c9809f0aba06846328ac28293037c0009193013e052409e8111034207a42ae818e83d3037c0009193013e1dfc0da41a181be0404561833f0751052609e80df000204440ca9193013e05240808ac30aba31520a4d289022306a4088413d8056045c09e8195251206a209ec0df0002464c04f802b022e04442778149027a00ac08b8ab113d50526015855d022e2ac43e141119766037c0008149022208440d0821f098238fa0a4c45d0755044606f800103d205240888c671691044635b811122a20682088c257021e044406f8001065e0eaa12bc94d26f200320f4c1e903e6087a0e5d1d708ae04ea06fc8e1013e072c08a858901be06a41d48681043e113c15e41cb81be06a47d240df81be3e9412b80df11c2027c08a930104ee115c0e5813884ef162415e40df8d6e065406f82770aba09e413d926102a109ee015808c84ef09dc08a8279a6ee187c335427788ae480212bc0df0d6d07b60f6901083ab06a40d080bb001a024c33e83d504ae16ea0d0c1a9044d037e05980df1766075499e90e30342497a0eac28d03a909c602e809e84db393c72282450486392475d8e4684d737d47ec82e11eb507b680c853f1dbd04fe09f81ec84d3252c11a838284cb0ee400c40bd836602f404f426384a2406a130c1f921c1097e20884d280ef104403b4079882201e20c4c4110311097620883f88007104c001425b883a000a129c41b0005094620f8002849f10dc001424d884a000a125c433000509262108002848b10a40014243882e000a11fc431000508f62688002847310e400142358be6000a115c53d08ed00362a8800c844f154c006421f8aaa003210ec5570019085e235800c842311bc00642098a9a00320f9c471001906be0d7800c835306a400641e989f200320f3c4fb0019051e9458146815b12a405640a78d6a029a023c0470d7507862e8800283bb012432c41d986b21baa08ec11d076a047a0e8d2d90365069630688a8832f02140da40c18182000a0c7c10115ba1f0a05cc443032e000a058c435000501b6015802680a71324001404b91c2045404f808d004e01b42c480530096000a036c5591cda0692029c11511c2027c013813b0b12014c917800d00da159c94c84570556405491d833480a7146c4d180b8809704ec02580cf031e38ba013c8e1004e0c1c2b38775092a02c4247866503a200cc01b821700a507460058fe90e95023604681d103ab009c2b3877526e5074604681cf03a1069e0d3800c83a3047c0a991190672448a0e7c3b502bd072e1dc814e811b006404683b902c9064e1da811c811b0454470809f0b12045409d804b076a057c1aa808d001a06940c99299193215120e1d343001907062de809e8373083c0e5409f813e3342020c09f008106d604f89ca818b027c06241b3813e335a0d6c09f2149069604f90648347027c55d4199813e1f2a0c9c09f1569062604f85fa82f3027c485416f813e329a0b2c09f1745057e04f8be682b7027c59b4153813e2f320a8c09f1905053e04f8b8c829b027c554413d813e2c7209dc09f191904e604f8c128263027c46a412b813e28d2094c09f14b9047e04f8b00823b027c5764117813e2caa08ac09f19b5040e04f8b968203027c55940fb813e2a5a078c09f17a5037604f8bdc81b3027c55e40cf813e2922066c09f11e102f62f480028177324400640ab8166489c87180ab066e0ffa057c4f30019027e05d812b2205026607d80cc81230bc4001408d89e6243a045c3731c2102262a7800c810f4cd40064085840e04f40e54071a5123052033cfff1ff214fc76d40658bc21114001401b8742000a00cc01918561ad4025401980562bd40328c250036000c2f980191f9a2a3200cc01b000613440328c250be600ac57a801918161974681831f0482489c50d80dd1319006e00c8c0b0016) (q (ReplayFast.packedGroup 6 0xd9201cc015008a011c2269019002602ec00883771ac200f436d936b1d3a00e4724803f0b2a43b403b4039804e14c401586af169646a200ac015229e3c5a00ac0270026011406f80110d6a0ddc22685311ac2406c01e802b01ea01e436487430dee00e43578b4b226248b48bd8e9d203a401c0f1816b002a228a01cc3771c92422c3b78e9c8023011400884468027086c4a48f168023011401e8d61008e3fec02180770d921c0c0088e0f1d9612f406f8e9d03de1e0c3cd81fd073a3b7c090819e8023009c0228047089a1a9c01e8d611ff6010c03b86d10ec21b2438185310056259480d80052032004455183cf0b7e06242d58f5b2232260c046800d046606bc0d4803924b6086c02b8e491e2e004c6fa408d804e011429880470056079c1c2820924b63b7c2d792571c91004601390190d6a011401e8d61008e11347fd804300ee1b243a786f70d9614c402f802b2022123c11380890796129497f867d08b2117c74e85b5090218044eb80110186392478b81190b2a03d444e80d30c4a09cc80e882d000d011e2ae80f0808b00f4022901b215a3fec11f8d6125f2123c24089aa808b401c80d82431ff500f60238d61007a02348568044811b023478b803d014e011c49980bd0a6a086c36d850f01460734130821e814f023478b81f7008e358401e8173006a1b6c2038044811b00f401580471ac2061c8cf8e490246013c89690ad25fe44240f680e5010e2d2c203403d808e358480d8005018a029c10d86db22a206ec056901901923a7449981f1039a074c76f8df5024200f47fd808d03ba1b248088703033a125c26c40c9804e4a2c36d9155106a1a54012884f1455029e013802b008e358478b8187233e029c72492ff0442048c4dd8160818b011c22340ad808e358407580ed01ea37d478b814703a624ca023c0471e2e084c00c4049804e048c9108531221203449b04047804e011c35a8aa7274e07e480c838705060312023c10904361b6c9458aa7274e06ec50a81f91d3a3b7c80c804703a64be4724817f202e10fc7fd9007079212a412e82d30e8a0e749ae40479bea011c0248ffa808f37d49d38e9d00c22a9c0fc90190db604249458a151dbe077c10d81bb015a001c147829320363d6c7ec8f6f04d64494023830303361cbc36a901d1f6a193406382550baa236481e40ad804e2a9c0fc9019015a1ad485180c584aa339a056d3a71d3a2a9c1bc830d0db604249458a151dbe04840fc90191ff603147ad829924ca3dbc21f80ad200d03161bc80e7078e0f249f29006814f01bc0c3919f22ae392204fc397004d01ce0138c15013a1a541da807317a9020e4a88082813b1efc60a40978d6a009a04ac10d07fd0236076896c810b08d43db404d809a093c1228d70809b361411f9032808b0134022900c810700ac10d838302c238b2022c24f200d0106121823f1ab900a632081331071009e013802b0032020c020808d013a02bc04280290b6a464c2de85990b2e0c0430480450189023604e8029010602bc6ab8085811e0532041c1cf01b202742ae808302b6033c0dc8a8b275d0106042804101b1021601480a7013901060e780410106021409440418052023402082411d5e47a40d98bb50229023604e800b0052046c0e84041864a0ba483a8095098a125a014c04100520402020c01907760ef4013809f008202340bc813b01b2033c015815b048e0d1c0648d2106c60fac1918673068a157422a8540811b006404680cf004e00ac0ad809d00821574005809f01b23f3410793af049615fa020c02b013a0404020815b015e027c04b80d8811b00a4046802b023902360468029039d02360148153013e023495380fa811b00a43b2809d06c21adc079808c810b06d41038d41010a2cd2013c0270203057c1da801881e340fc80c40e1815e0222022c039035e0112062c0af0189037e07190cc81bb046c6a940cd80ba033204ec6b70056056c04e83b501ba020c0af40dd81ba05bc63a80ce813b00ac08f8c15013a037600c80df0106037406f80e10056020c0c940e181be020c070810101e20f9c470809e82032384475827081e30ed407840e181be036404180e10482091c0e040e1a232057a06fc0e102020364015815b01be033a080c0e10056040451b8197022d03761da80dc81c3009c0e740df828a06e2062c0c50089033611a85ac8147143c0e681ed0111022e856806d091d01c619d825120163b7429f900480db0384271404d809a093412d8d60809b098c6b3404b9e3a3c7c3288f0a808b087c71c800c804f00ac02080df02b6009c34083a9032a033c0b793850031009e470808b0d6e009c02080df019e037c04f811502b61624025806d07724ebc10790df0ab20134022406d982a06647f1404b80960062026c77519f6065410e404b822a056c2c483b9041e012c2ac8775043a065467d816e8097083c0ad857f008a05140d28e52808b083c0ad82d9019a040c1aa9301034a0f141d3819502860c0c1de82ab038e37f430540418d6e022c01580a2804f009c35b804b011601b2013c04b00820d541d382ab01be238404f808b022a009c0ca8b150c6211f416c8071009a28dc066812523b2083c1de804526624282026cca3004d012e35b804106aa0e9c1558027032a238404f808b022a037c16c8cbb02722c5431786310056056c02581310256) (ReplayFast.packedGroup 6 0xe1402b8683007a346c50f85930b36191c020802b14020bdc14585dd080e00fc9be849700420012020c035003e000c01980e3155e03441c28d8b016a4f446cd80c8807b000c0ba8035003e00cc0bb80e3000e2abc02b80e5025a0a243248a2b014a1f6a008c00302ea00d40198aa500fa004450f8aaf0d8e00f2008c003000e49140158049274a000c0038aa500fe05d40bb80e5035600d40968441248a383c1c280570d0600f48e0848f11020e4c2cd80d90006001c0ba812d154a10fc03781690a3600440528389032100f60038003070a383c922800d154a110401f8175025a00d40bb80e522aa00ac02484970faa120400887e713d2283c6f68a2e805f252c3c240158aba2c82001c01900064b64054809701de005400bc23d01b90056003803f0f7e00541dc8b9f12ed00561dc8016801f1e8c7164003805e00641dc8003007a0272001c02f002a000c0208005000e00fc36d840d229e025c12a800f1e9d0106003803f012e0412001c007007e0054020809b00063684022804b1e26090c78e404b802a001c01f80410136000c6d0804500963a641218ea28097001c02080031b42005401f817b04d9011674d80451e29000e00a8007007e010404d8005000640341228ff68007001c01f825b00064002022c17b1c8d0106003803f0f82010400282451b5d0106003803f0f82005442380411b5d00560178007002a00fc00c809d077200f65cf8016805f0064014c3b912ed008607884cd004226241dc8684804313340108265173e2e02010cad307722bc200ac097002a138c0028053047a30441dc8b8a802b0054017802921c601140178015005202cc3218007012e31441068105004248e439b8159096a45cc287857b046d00a604b802b00520834036810506a202f42d9826f0b920aa2014d24f21a602040f04015812e001c28d802b007a012c00a802900e6017459a936d148d005604b804b000e146c00a80190b06083c9d0404b800a374c01580f700c602244a5804a811308d4042c9491e39018e6e9838300973c7478a82431e2500f611e821b07063c7412d824f1e2a34a497c8642805300a461d40379c7635ac274402f8a6a001a00ac0070a36033400a402987722ec2010c09718a200ac0829239004235640458098804302cc92980aa801f000c122900c80131b3405f4007811a0024002800f2042001c25a84b1204600848044007801e408401e867b014e023404b82d3074e41cc6578007005e408a007c037007a19ec0538009000a148400784b306ea1e6a007c02b011a00dc27f803d0cf20024002800f09622a8c2078089169615747ff85051c99003e01480a7007a19e404b808d006e148427f8009019e112403f800e802327dc3cd400f800a00ac00880a90aba022406a8da9001e085c1c6864101060294147829301b2018c0df804a806f00f433c80a70a220272014c0a700320024002808d1d76033c0148223195a092464040298012001404b84e3001200140898029014612bc2d24029801200140898029019e00dc0468097007a19e473a891901a605dc3e980850aba4092014c09701e1003e83988d90149002601e8679098a023405c8aa30012003c0444009812e039c05384c5011a02e401480cf207e40ac07880eb001103c600c80ef87722e82075c64f0af23c7a073c0cf011a039c7fe8f19000640248bc8577203d039e04680ef04a63fdc20682531fee12f42b98ffe81bf13dc27a861d0001033e05380cf05a5036614782930f4d0356662815524f2418404440d39cea46c427484af0111033e053803d0cf6033c04683a9074e07d48398aa72759033e36d808d2516029c04b9097007a19ec1168109142a0ea416940c980c61f5a01bc03d0cee16d2017c5c3015100862e080a8802700dc01780210025031606a80c5021a00dc20380b8818b031401b8090818b035401b8407017b011452240bb80ca144425e8681188d009e1d88026815b122401340a7a78a009a051c8fd004d02669d48026811b428c01340778d52009a02bc6a7004d011e34a8026808b1a4c013403f8a62009a01ec6ad004d00e63558026802b30542c183b90f0d004e28182188023272470c80a8800b0114023801100fe001436d928b274e28548a8800d0d0224741d4803e800b011c015803d12ca406c00280150072260c0098ffb0176295c4e185ab223100e601c80470352004a01fc03d0f3500e600a80470056021c00980bb1375005678b80150022011c015803d12ca15bc0ef81fd03fe3b7c74e812100721e6c1ce819f0e0e1c0c37d82750e1e05ac003834105263f640c581bd06c900e601380451e2e00542b781ff03fa004480d802b0d2a088411792e51eb616dc0ec8ffb137608ea00ac04701ca00e474e8173025e4bfc00a800c8073009c0088045007e4f1421f90071ff60f241bb80391c9212643b787010e9a097201fc047007a1e6c01f8edf0352252201fc03d0f360e7401c8e4901ca05dc74e811900c2079424c8011008e067c0de8707013209d47ec8293000d00e6022801100fa011c01e802b00721e6c01f815d02c606a40578015038500fe01a81af17b100e6013822124420d5c0d381e70176005625c821e8023009c0228047005600f44b28d61089a14c40088377002a406400980bb00723c5c4dd80f525fe06a403c8e9d13061b241a186f70b2a)))) (q (q (ReplayFast.packedGroup 5 0x5840419369001d007e00880030012001c01f80010b4e0a2c14c9043003e000c023802b2556494c019834e8047001c11880fd01ea0014220800d8f5a359a004c0210006011c0088097000e00fc00083770056086c8a7928b04aa0e1c0dd8009052646b4087833d0a660a2c0ef81f505b207646f8803500c2003421d836700d611f415c80b302c600ec01180a1005a1b6407686fb25ea348a011c0231bdd00b6188871c804737ec2d58dce801b000c000802100224a2c1c38009051637c403091ad03ea453c36d821b1712043c03a800d012e095401a81df052600142238aa30676019c02180f912da1b340854009843600440018b890db600840238009005a0d641c540098022000c0108387012e0954003914f043600fc00085a70056008c5a580310b5e0024220843f045e00146f88061002e03fc01a806b0ca60c1406d80c705b21d64670847d04bd00d681490030b563d8a00bcfdf1fa616ac7a940098006453c36d928b04362e241c780d100ea00340238c7725ca076c2d7809705520d3c17782b90c2e005c720822b02fa4c2c002833b00ce16a4181849f00be010c004896c8063008c00186db008e07d40619111154e111c1548aa314560f4c1e8834f06aa3c22016c003008e17d4207807d088e0aa488881f5189d0086008802125fe007c0088007007e00ac2b281d680431b6c6da93a726d600d48d4401f800e004401f80970056020c0008161001e179410d8084801f086c015879f001d005e2ae89831dc60e7c7dc4011812e005c00280010b4e000c023802b0402004402d801f011e00740168031012608a43858070802f00042d380030056138c628805a800300840548019012e001c28d8001007e005c10980372326190466c862d243e0ed478f8be50436453c0e14037847a189c0028105041a20bc78f4017800e000401f80a9012e005c4e440018032000c0238001076a31dc4c1400180060064023821300022e7c1da8c7717a900060548019012e001c28d802b166a189c90f83b523262b9c3208f1f0436453c0ea80008043001c28d802b004200fc4e18c9f167e2cba010c003005623ec02d401f800e14d4001802b010e023c02d4011800600ac965805a8007025c0018175006a05dc072812d003e034407180071c1e0e149228057143e1a0c01e859b0c8e220401080b700221774203937d091d00ce31d82a68023000c0ba8035003e00cc0bb80e3000e2abc09680e5070a015c341803d1a36287c2c980410022173c0228037009d011601e800302ea04b4003838500ae1a0c2e78a1f0022146c3b884c5088d00860018175006a007c019817701c6001c557812d01ca) (ReplayFast.packedGroup 4 0x144405d80af0aba0132008c001012e001c04580648003000c0088001000e237c002800d012e39d4271806d18a22914337851101821a047cc8269075206343cd4011800e0d7c0484005812e001c0828005016100060568eaf155a009c000400f852a0002006c0770001002614d8000800f00e4000400584364be4887807a8007027c000c00100060a0c1c3800300020a0c00282a5004a001c04b80030056035c0b88d8b25b2486c708840100b5001e0018047070e4a7c4084005800200140048003000e00fc21f86af05062c5c8459382800b000404b80070056003496c803f0882086c0418005001e25247a882990461003e0158161043600ba006c0010013000c015822925b2016a000c009004200040078df10462078c0308001001200440078231000600846f88015008e0ddc0158017001a06044b280790d921bdc3b78c7703d5005e0018021002e0a4c1c340178006003c00882a104fe000400b80070882001403e843f001208c402382010042025c1c592e506b2007c01a88c70c9242bc3fd83d6803f0f0c065400f8042000c117800e802b00440048001000e008c00f800f08823cec002400f8482004400180470012008404b8007007e0004015800f17124aac00a8b4b06dd005601581d71a1a06544b29119130600540d4400f8056)) (q (ReplayFast.packedGroup 3 0x47b402a805902ae0554662876d1f320bec15183a9210604fa004c0070a2213d427b85190056000409a8259044a00342268009001e00441cc80de8023000c169400d800e146428884f5005613dc1128259026a0014000800b012e05546628367096203a4083801303f50016003851109ea13dc33e8519000600ac000800b001a025c22480b900d2003c03e8215198a177c112882f05a6185410c4001812e000497c8011012a0012008c0010452003c0038baf0a2601449b080c5209d001600380b880030004008801b0006001c46f800d012e42b4002837b0176001c070855d20c6417411c8d84800b00140068007031a) (q (ReplayFast.packedGroup 1 0x1e0018500800b00ac00c800500060ee456b4005a55a2e7c0008003171d0006001800711be00ac000800b012e144428c8681026e0014004801d00fa) (ReplayFast.packedGroup 0 0x400c80030051000601580030002001c0028141182a0ee40008141171d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32695 : (runProg 6 (evenMask 217) (s32695,get4 s32695 0) p32695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h43 h46 h48 h54 h58 h61 h63 h64 h76 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32695 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4212,(R (R (R Z7746 u28 28) u98 98) u116 116),(R u1 Z4 1)⟩,⟨(R Z754 u95 95),(R (R Z4957 u43 43) u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1794,(R Z5588 u96 96),Z1794,Z1794⟩,⟨Z2719,(R Z7012 u98 98),Z2719,Z2719⟩⟩,⟨⟨(R Z189 u76 76),Z4404,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z950 84),Z5220,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,Z5713,Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4604 u43 43) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5350 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,Z6719,Z2140,Z2140⟩,⟨Z3430,Z7419,Z3430,Z3430⟩⟩,⟨⟨Z551,(R (R Z4813 u76 76) u96 96),Z551,Z551⟩,⟨Z1376,Z5454,Z1376,Z1376⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),Z6868,(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,⟨(R Z3976 u76 76),(R Z7593 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4272,(R (R Z7764 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4986 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1826,(R Z5615 u96 96),Z1826,Z1826⟩,⟨Z2826,Z7061,Z2826,Z2826⟩⟩,⟨⟨Z272,(R Z4447 u96 96),Z272,Z272⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5259 u43 43) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1987 7),(R (R Z5756 u43 43) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7254 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z398 1),Z4642,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,Z5374,Z1184,Z1184⟩,⟨(R u48 Z2255 48),Z6766,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3501,(R Z7461 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z628,(R Z4843 u76 76),Z628,Z628⟩,⟨Z1464,(R (R Z5478 u43 43) u107 107),Z1464,Z1464⟩,⟨(R u121 Z2550 121),Z6896,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z7628 u116 116),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4306,(R Z7821 u116 116),(R u1 Z38 1)⟩,⟨Z864,Z5019,Z864,Z864⟩,⟨Z1862,(R Z5648 u96 96),Z1862,Z1862⟩,⟨(R Z2872 u127 127),Z7113,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4484,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1053,Z5287,Z1053,Z1053⟩,⟨(R u71 Z2023 71),(R (R Z5790 u43 43) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,Z7303,Z3325,Z3325⟩⟩,⟨⟨Z456,(R Z4736 u76 76),Z456,Z456⟩,⟨(R u57 Z1239 57),Z5395,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6810 u98 98),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3641,Z7485,Z3641,Z3641⟩⟩,⟨⟨Z657,(R (R (R Z4868 u43 43) u76 76) u107 107),Z657,Z657⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5510 u96 96),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2619,Z6932,Z2619,Z2619⟩,⟨Z4060,Z7667,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4360,Z7845,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),Z5197,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1898,(R (R Z5677 u43 43) u107 107),Z1898,Z1898⟩,⟨(R u128 Z2913 128),Z7173,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4566,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5324,Z1088,Z1088⟩,⟨Z2075,Z5825,Z2075,Z2075⟩,⟨Z3382,(R Z7358 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z489 u76 76),(R Z4782 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1288,Z5426,Z1288,Z1288⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6843 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3729,(R (R Z7529 u28 28) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z707 7),(R Z4924 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R (R Z5553 u43 43) u107 107),Z1723,Z1723⟩,⟨(R Z2664 u116 116),Z6976,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4104,(R Z7696 u28 28),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4240,(R Z7750 u28 28),(R u1 Z9 1)⟩,⟨(R u48 Z771 48),Z4963,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1814,(R Z5598 u96 96),Z1814,Z1814⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7024,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4415,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,(R Z5236 u96 96),Z969,Z969⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z5721 u43 43) u107 107),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),Z7227,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4612 u43 43) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5358,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6732,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3446,Z7428,Z3446,Z3446⟩⟩,⟨⟨Z559,(R (R Z4827 u76 76) u96 96),Z559,Z559⟩,⟨(R Z1389 u95 95),Z5460,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2512 57),Z6878,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z3990 u76 76),(R Z7607 u98 98),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4280 u43 43) u107 107),(R (R Z7768 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4996,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R (R (R Z5621 u43 43) u96 96) u107 107),Z1830,Z1830⟩,⟨Z2832,Z7069,Z2832,Z2832⟩⟩,⟨⟨Z288,(R Z4454 u96 96),Z288,Z288⟩,⟨(R (R u84 Z1022 84) u116 116),Z5266,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),Z5762,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z3104 128),(R (R Z7270 u98 98) u116 116),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z5379,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u48 Z2259 48),(R Z6783 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3521,(R (R Z7466 u98 98) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z635,(R Z4849 u76 76),Z635,Z635⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5484,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2564,Z6905,Z2564,Z2564⟩,⟨(R Z4028 u76 76),(R Z7633 u28 28),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4318 u96 96),(R Z7825 u116 116),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),(R (R Z5027 u43 43) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5661,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2876 u127 127),(R Z7132 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4532,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1060,Z5305,Z1060,Z1060⟩,⟨(R u48 Z2041 48),(R (R Z5794 u43 43) u107 107),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z462,(R (R (R Z4742 u43 43) u76 76) u107 107),Z462,Z462⟩,⟨(R u57 Z1248 57),Z5406,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z6816 u116 116),Z2334,Z2334⟩,⟨Z3647,(R Z7491 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z4873 u43 43) u76 76) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),(R Z5517 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u179 179),Z6940,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨(R Z4071 u96 96),Z7677,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4372 u96 96),Z7850,(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,Z5202,Z908,Z908⟩,⟨Z1903,Z5695,Z1903,Z1903⟩,⟨(R u57 Z2939 57),(R Z7192 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4574,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5334,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z2081 u112 112),Z5830,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3388,Z7382,Z3388,Z3388⟩⟩,⟨⟨Z493,(R Z4794 u76 76),Z493,Z493⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5432 u96 96),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6847 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3799,Z7567,Z3799,Z3799⟩⟩,⟨⟨(R u7 Z716 7),Z4941,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1730,Z5560,Z1730,Z1730⟩,⟨Z2669,(R Z6982 u28 28),Z2669,Z2669⟩,⟨Z4111,Z7717,Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4248,(R Z7754 u28 28),(R u1 Z14 1)⟩,⟨(R u48 Z776 48),Z4971,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1818,(R Z5605 u96 96),Z1818,Z1818⟩,⟨Z2761,Z7038,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4428 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5242 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5728,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u57 Z3033 57),Z7242,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4627,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5363,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z6745,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3470,Z7443,Z3470,Z3470⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R (R Z4832 u76 76) u96 96),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨(R Z1393 u95 95),Z5467,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u57 Z2525 57),(R Z6883 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R (R Z3998 u76 76) u96 96),Z7615,(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4292,(R Z7808 u98 98),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z5008,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R Z5627 u96 96),Z1834,Z1834⟩,⟨(R u63 Z2840 63),Z7076,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z292,(R Z4460 u96 96),Z292,Z292⟩,⟨Z1032,Z5273,Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z5776,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7283,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4702,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R (R Z5385 u43 43) u107 107),Z1212,Z1212⟩,⟨Z2282,Z6790,Z2282,Z2282⟩,⟨Z3547,(R Z7472 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z646,(R Z4857 u76 76),Z646,Z646⟩,⟨(R u31 Z1554 31),Z5496,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6917,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4040 u76 76),Z7642,(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R Z7830 u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),Z5043,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1873,Z5667,Z1873,Z1873⟩,⟨Z2885,(R Z7136 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z320 71),Z4543,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,Z5315,Z1072,Z1072⟩,⟨(R u48 Z2047 48),(R (R Z5805 u43 43) u107 107),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3357,Z7338,Z3357,Z3357⟩⟩,⟨⟨Z473,(R Z4748 u76 76),Z473,Z473⟩,⟨(R u121 Z1270 121),Z5413,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6825,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3663,(R Z7510 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z683,(R Z4881 u76 76),Z683,Z683⟩,⟨(R u65 Z1700 65),Z5530,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6955,Z2656,Z2656⟩,⟨Z4082,(R Z7683 u116 116),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4384,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R Z5209 u96 96),Z917,Z917⟩,⟨Z1914,Z5700,Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z7199,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4581,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z5341 u96 96),Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z5855,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3415,Z7391,Z3415,Z3415⟩⟩,⟨⟨Z531,(R (R Z4800 u76 76) u96 96),Z531,Z531⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5437 u96 96),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6860 u98 98),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3866,(R Z7578 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z723 7),Z4948,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5572,Z1735,Z1735⟩,⟨Z2677,(R Z6994 u28 28),Z2677,Z2677⟩,⟨Z4116,(R Z7728 u116 116),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4264 u96 96),(R Z7760 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z4981 u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1822,(R Z5611 u96 96),Z1822,Z1822⟩,⟨(R (R Z2769 u118 118) u125 125),Z7050,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z267,(R (R (R Z4436 u43 43) u96 96) u107 107),Z267,Z267⟩,⟨(R u84 Z1008 84),Z5247,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z5748,Z1977,Z1977⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7249 u28 28) u98 98),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4636,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5369,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z6756 u98 98),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3489,(R Z7449 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z615,(R (R Z4836 u76 76) u96 96),Z615,Z615⟩,⟨(R u84 Z1435 84),(R (R Z5473 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2542 121),(R Z6891 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4004 u76 76),Z7623,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4300,(R Z7812 u98 98),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R Z5639 u96 96),Z1838,Z1838⟩,⟨Z2857,Z7081,Z2857,Z2857⟩⟩,⟨⟨Z296,Z4473,Z296,Z296⟩,⟨Z1047,(R (R Z5281 u43 43) u107 107),Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z5781,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z7295,Z3317,Z3317⟩⟩,⟨⟨Z446,Z4714,Z446,Z446⟩,⟨Z1224,Z5391,Z1224,Z1224⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6796 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3632,(R Z7481 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z651,(R Z4863 u76 76),Z651,Z651⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5503,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z6926,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨Z4055,(R Z7649 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4345,Z7841,(R u65 Z69 65)⟩,⟨Z899,Z5049,Z899,Z899⟩,⟨Z1893,(R (R Z5672 u43 43) u107 107),Z1893,Z1893⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7163,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4554 u43 43) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,Z5319,Z1076,Z1076⟩,⟨Z2062,(R (R Z5811 u43 43) u107 107),Z2062,Z2062⟩,⟨Z3375,Z7352,Z3375,Z3375⟩⟩,⟨⟨Z485,(R (R Z4771 u76 76) u96 96),Z485,Z485⟩,⟨(R u121 Z1277 121),Z5421,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6835,Z2401,Z2401⟩,⟨Z3689,(R Z7524 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4892 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1706 u98 98),Z5545,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2660 u116 116),Z6965,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4091,(R Z7692 u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4391,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z941 u20 20),(R (R Z5213 u43 43) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1922,(R (R Z5708 u43 43) u107 107),Z1922,Z1922⟩,⟨(R u121 Z2956 121),(R Z7205 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4599 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5346 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z5866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,Z7407,Z3424,Z3424⟩⟩,⟨⟨(R Z545 u107 107),(R Z4807 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u31 Z1358 31),(R (R Z5445 u43 43) u107 107),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u48 Z2472 48),Z6864,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3935,(R (R Z7589 u28 28) u98 98),Z3935,Z3935⟩⟩,⟨⟨(R u71 Z740 71),(R Z4953 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1787 u43 43),Z5577,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2689 u20 20),(R Z6998 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4203 u96 96),(R (R Z7742 u28 28) u98 98),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4215,(R (R Z7747 u28 28) u98 98),(R u1 Z5 1)⟩,⟨Z758,Z4958,Z758,Z758⟩,⟨Z1797,(R (R (R Z5589 u43 43) u96 96) u107 107),Z1797,Z1797⟩,⟨Z2735,Z7016,Z2735,Z2735⟩⟩,⟨⟨Z194,Z4408,Z194,Z194⟩,⟨(R u84 Z952 84),(R Z5222 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7222,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4606 u43 43) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5353,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2145,Z6720,Z2145,Z2145⟩,⟨Z3441,Z7420,Z3441,Z3441⟩⟩,⟨⟨Z553,(R (R (R Z4817 u43 43) u76 76) u107 107),Z553,Z553⟩,⟨Z1381,(R (R Z5455 u43 43) u107 107),Z1381,Z1381⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z6874,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z3984 u76 76),(R Z7594 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4274,(R Z7765 u28 28),(R u65 Z23 65)⟩,⟨Z811,(R Z4987 u96 96),Z811,Z811⟩,⟨Z1827,(R (R (R Z5617 u43 43) u96 96) u107 107),Z1827,Z1827⟩,⟨(R u63 Z2827 63),Z7062,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z285,(R Z4448 u96 96),Z285,Z285⟩,⟨(R (R u84 Z1019 84) u116 116),Z5262,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R (R Z5757 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7255 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z415 65),Z4643,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,Z5376,Z1196,Z1196⟩,⟨Z2256,(R Z6769 u28 28),Z2256,Z2256⟩,⟨Z3505,(R Z7463 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z629,(R Z4845 u76 76),Z629,Z629⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5479 u43 43) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2551 121),Z6897,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R (R (R Z4016 u43 43) u76 76) u107 107),(R Z7630 u116 116),(R (R (R Z4016 u43 43) u76 76) u107 107),(R (R (R Z4016 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4307,Z7822,(R u1 Z39 1)⟩,⟨Z869,(R (R Z5023 u43 43) u107 107),Z869,Z869⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5650 u96 96),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R Z2873 u127 127),(R Z7118 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4519 u43 43) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,Z5288,Z1054,Z1054⟩,⟨Z2024,(R (R Z5791 u43 43) u107 107),Z2024,Z2024⟩,⟨Z3326,Z7304,Z3326,Z3326⟩⟩,⟨⟨Z457,(R (R Z4738 u76 76) u96 96),Z457,Z457⟩,⟨(R u57 Z1242 57),Z5403,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6811,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3642,(R Z7486 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z663,(R (R (R Z4870 u43 43) u76 76) u107 107),Z663,Z663⟩,⟨(R u31 Z1614 31),(R (R (R Z5512 u43 43) u96 96) u107 107),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2620,Z6934,Z2620,Z2620⟩,⟨Z4064,Z7668,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4363,(R Z7846 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),Z5198,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1899,(R (R Z5678 u43 43) u107 107),Z1899,Z1899⟩,⟨Z2914,Z7177,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z330 71),Z4567,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5325,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2077 u112 112),Z5826,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3384,(R Z7359 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z490 u76 76),(R Z4789 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5428,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6844 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3756,(R Z7530 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z710 7),Z4927,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R (R Z5555 u43 43) u107 107),Z1724,Z1724⟩,⟨Z2665,Z6978,Z2665,Z2665⟩,⟨Z4106,(R Z7707 u98 98),Z4106,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4243,(R Z7751 u28 28),(R u1 Z11 1)⟩,⟨Z772,Z4964,Z772,Z772⟩,⟨(R Z1815 u107 107),(R (R (R Z5599 u43 43) u96 96) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7025 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4416,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),(R Z5237 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5722 u43 43) u107 107),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3022 57),(R Z7238 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4613 u43 43) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5359,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6733,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3447,(R Z7434 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z561,(R (R Z4828 u76 76) u96 96),Z561,Z561⟩,⟨(R Z1390 u95 95),Z5461,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u57 Z2516 57),(R Z6879 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R Z3992 u76 76),(R Z7611 u98 98),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4282,(R Z7798 u98 98),(R u65 Z27 65)⟩,⟨(R Z833 u145 145),Z4998,(R Z833 u145 145),(R Z833 u145 145)⟩,⟨Z1831,(R (R (R Z5622 u43 43) u96 96) u107 107),Z1831,Z1831⟩,⟨(R u63 Z2833 63),Z7070,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z289,(R Z4455 u96 96),Z289,Z289⟩,⟨Z1023,(R (R Z5268 u43 43) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 Z3116 128),(R Z7271 u98 98),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4687,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5380,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u48 Z2260 48),(R Z6785 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3524,(R Z7467 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z637,(R (R (R Z4850 u43 43) u76 76) u107 107),Z637,Z637⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5485,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2576,Z6906,Z2576,Z2576⟩,⟨(R Z4030 u76 76),Z7636,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4320 u96 96),Z7826,(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z5030,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1869 u116 116),(R (R Z5663 u43 43) u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2877 u127 127),(R Z7133 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4536,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,Z5308,Z1064,Z1064⟩,⟨Z2042,(R (R Z5802 u43 43) u107 107),Z2042,Z2042⟩,⟨Z3352,Z7325,Z3352,Z3352⟩⟩,⟨⟨Z464,(R Z4745 u76 76),Z464,Z464⟩,⟨(R u57 Z1253 57),Z5408,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2336,Z6817,Z2336,Z2336⟩,⟨Z3649,(R Z7502 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z4874 u43 43) u76 76) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),(R Z5518 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z6942,Z2651,Z2651⟩,⟨(R Z4072 u96 96),(R Z7680 u116 116),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4379,(R Z7851 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z5204,Z909,Z909⟩,⟨Z1905,Z5696,Z1905,Z1905⟩,⟨(R u57 Z2940 57),Z7195,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4575,Z334,Z334⟩,⟨Z1103,Z5336,Z1103,Z1103⟩,⟨(R Z2082 u112 112),Z5832,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3390,Z7383,Z3390,Z3390⟩⟩,⟨⟨Z514,(R Z4796 u76 76),Z514,Z514⟩,⟨Z1322,(R Z5433 u96 96),Z1322,Z1322⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6856 u98 98),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3800,(R Z7568 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4944,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1731,Z5562,Z1731,Z1731⟩,⟨Z2671,Z6988,Z2671,Z2671⟩,⟨Z4112,Z7719,Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4260,(R Z7755 u28 28),(R u1 Z15 1)⟩,⟨(R u48 Z777 48),Z4973,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1819,(R Z5606 u96 96),Z1819,Z1819⟩,⟨Z2764,Z7041,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4430 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5243 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5730,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3046 121),Z7243,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4628,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R (R Z5364 u43 43) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6750,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3471,(R (R Z7445 u28 28) u98 98),Z3471,Z3471⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z4833 u76 76) u96 96),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u84 Z1422 84),Z5469,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2535 121),Z6885,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z3999 u76 76) u96 96),Z7617,(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4294,(R Z7809 u98 98),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z5009,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R Z5628 u96 96),Z1835,Z1835⟩,⟨Z2852,Z7077,Z2852,Z2852⟩⟩,⟨⟨Z293,(R Z4462 u96 96),Z293,Z293⟩,⟨Z1034,Z5275,Z1034,Z1034⟩,⟨(R u71 Z2012 71),Z5777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7285 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z431 65),Z4704,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),(R (R Z5386 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6791 u116 116),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3550,Z7473,Z3550,Z3550⟩⟩,⟨⟨Z647,(R (R (R Z4859 u43 43) u76 76) u107 107),Z647,Z647⟩,⟨(R u31 Z1555 31),Z5497,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6920,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4042 u76 76),(R Z7645 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4334 u43 43) u107 107),Z7831,(R u65 Z64 65)⟩,⟨(R u84 Z894 84),Z5044,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1874,Z5668,Z1874,Z1874⟩,⟨Z2888,(R Z7147 u98 98),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),Z4544,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,Z5316,Z1073,Z1073⟩,⟨Z2053,(R (R Z5807 u43 43) u107 107),Z2053,Z2053⟩,⟨Z3359,Z7342,Z3359,Z3359⟩⟩,⟨⟨Z476,(R Z4749 u76 76),Z476,Z476⟩,⟨(R u121 Z1271 121),Z5415,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6828,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3665,(R Z7512 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z689,(R Z4889 u76 76),Z689,Z689⟩,⟨(R u65 Z1701 65),Z5540,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,(R Z6957 u116 116),Z2657,Z2657⟩,⟨Z4084,(R (R Z7689 u28 28) u98 98),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4386 u43 43) u107 107),Z163,Z163⟩,⟨Z928,Z5210,Z928,Z928⟩,⟨Z1919,Z5702,Z1919,Z1919⟩,⟨(R u57 Z2947 57),(R Z7200 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5342 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z5858,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3417,(R Z7393 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4802 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5438 u96 96),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u48 Z2459 48),(R (R Z6861 u98 98) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3868,Z7581,Z3868,Z3868⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4949,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1736,Z5573,Z1736,Z1736⟩,⟨Z2678,(R Z6995 u28 28),Z2678,Z2678⟩,⟨Z4192,Z7729,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4266,(R (R Z7761 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z4982 u43 43) u96 96) u107 107),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1823,(R Z5612 u96 96),Z1823,Z1823⟩,⟨(R (R Z2770 u118 118) u125 125),Z7053,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z268,(R Z4439 u96 96),Z268,Z268⟩,⟨(R u84 Z1010 84),(R (R Z5249 u43 43) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),Z5750,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R Z7250 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4639,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5370,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z6760,Z2242,Z2242⟩,⟨Z3491,(R Z7450 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z620,(R Z4838 u76 76),Z620,Z620⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5475 u43 43) u107 107),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2544 121),(R Z6893 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z4008 u76 76),Z7624,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4302,(R (R Z7813 u98 98) u116 116),Z35⟩,⟨(R u65 Z854 65),Z5016,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1849,(R Z5640 u96 96),Z1849,Z1849⟩,⟨Z2858,Z7090,Z2858,Z2858⟩⟩,⟨⟨Z297,Z4474,Z297,Z297⟩,⟨Z1049,(R (R Z5282 u43 43) u107 107),Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z5783,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z7297 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z450,Z4715,Z450,Z450⟩,⟨(R u84 Z1227 84),Z5392,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6802,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3633,Z7482,Z3633,Z3633⟩⟩,⟨⟨Z652,(R Z4864 u76 76),Z652,Z652⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5504,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6928,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z4056,(R (R Z7650 u28 28) u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4347,(R Z7842 u116 116),(R Z87 u98 98)⟩,⟨(R u84 Z901 84),Z5052,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1894,(R (R Z5674 u43 43) u107 107),Z1894,Z1894⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7164,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4555 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z5321,Z1077,Z1077⟩,⟨Z2068,(R (R Z5812 u43 43) u107 107),Z2068,Z2068⟩,⟨Z3376,(R (R Z7354 u28 28) u98 98),Z3376,Z3376⟩⟩,⟨⟨Z486,(R Z4774 u76 76),Z486,Z486⟩,⟨(R u121 Z1279 121),(R (R Z5422 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2403 48),(R (R Z6840 u28 28) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3690,(R Z7526 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4899 u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1717,Z5547,Z1717,Z1717⟩,⟨(R Z2661 u116 116),Z6970,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4092,(R Z7693 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4392,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z945 84),Z5214,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1923,Z5709,Z1923,Z1923⟩,⟨(R u121 Z2957 121),Z7210,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4600 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5347 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z5869,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,Z7408,Z3425,Z3425⟩⟩,⟨⟨Z547,(R Z4808 u76 76),Z547,Z547⟩,⟨(R (R Z1365 u28 28) u155 155),Z5446,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6865,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨Z3955,(R Z7590 u28 28),Z3955,Z3955⟩⟩,⟨⟨(R u71 Z742 71),Z4954,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨(R Z2690 u20 20),(R (R Z6999 u28 28) u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R Z4204 u96 96),(R (R Z7743 u28 28) u98 98),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4224,(R Z7748 u28 28),(R u1 Z6 1)⟩,⟨Z761,Z4960,Z761,Z761⟩,⟨Z1803,(R Z5594 u96 96),Z1803,Z1803⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7021,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4411,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,Z5227,Z958,Z958⟩,⟨Z1937,(R (R Z5717 u43 43) u107 107),Z1937,Z1937⟩,⟨Z3018,Z7224,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4607 u43 43) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R (R Z5354 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6725,Z2151,Z2151⟩,⟨Z3443,(R Z7421 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z555,(R Z4824 u76 76),Z555,Z555⟩,⟨Z1387,Z5458,Z1387,Z1387⟩,⟨Z2507,Z6875,Z2507,Z2507⟩,⟨(R Z3986 u76 76),(R (R Z7595 u28 28) u116 116),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4276,(R (R Z7766 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z4988 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R (R (R Z5619 u43 43) u96 96) u107 107),Z1828,Z1828⟩,⟨Z2829,Z7064,Z2829,Z2829⟩⟩,⟨⟨Z286,(R Z4450 u96 96),Z286,Z286⟩,⟨(R (R u84 Z1020 84) u116 116),Z5263,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),(R (R Z5758 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7256 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z418 65),Z4644,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,Z5377,Z1197,Z1197⟩,⟨Z2257,Z6772,Z2257,Z2257⟩,⟨Z3517,(R Z7464 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z631,(R Z4846 u76 76),Z631,Z631⟩,⟨Z1490,Z5482,Z1490,Z1490⟩,⟨Z2556,Z6900,Z2556,Z2556⟩,⟨(R Z4020 u76 76),Z7631,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4308,Z7823,(R u1 Z40 1)⟩,⟨Z873,(R (R Z5025 u43 43) u107 107),Z873,Z873⟩,⟨(R Z1866 u98 98),Z5653,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2874,(R (R Z7129 u28 28) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z306 7),Z4523,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1056,Z5290,Z1056,Z1056⟩,⟨Z2030,(R (R Z5792 u43 43) u107 107),Z2030,Z2030⟩,⟨Z3327,Z7315,Z3327,Z3327⟩⟩,⟨⟨Z459,(R Z4739 u76 76),Z459,Z459⟩,⟨(R u57 Z1244 57),Z5404,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6812,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3644,Z7487,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z4871 u43 43) u76 76) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5515 u96 96),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2623,(R Z6936 u28 28),Z2623,Z2623⟩,⟨Z4067,Z7669,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4364,Z7847,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5199 u43 43) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1900,Z5685,Z1900,Z1900⟩,⟨(R u128 Z2924 128),(R Z7178 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4568,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5327 u96 96),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2078 u112 112),Z5828,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3385,(R (R Z7360 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z491,(R (R (R Z4790 u43 43) u76 76) u107 107),Z491,Z491⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5429,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2415 63),(R Z6845 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3794,(R Z7542 u98 98),Z3794,Z3794⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4933,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1726,(R (R Z5556 u43 43) u107 107),Z1726,Z1726⟩,⟨Z2667,(R Z6980 u116 116),Z2667,Z2667⟩,⟨Z4107,(R Z7708 u98 98),Z4107,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4244,(R (R Z7752 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R u48 Z773 48),(R Z4966 u96 96),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1816 u107 107),(R Z5603 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2757,Z7026,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4422 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),(R (R (R Z5238 u43 43) u96 96) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1954,(R (R Z5723 u43 43) u107 107),Z1954,Z1954⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7240 u98 98),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4614 u43 43) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5360,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6738 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3449,Z7439,Z3449,Z3449⟩⟩,⟨⟨Z564,(R (R (R (R Z4829 u43 43) u76 76) u96 96) u107 107),Z564,Z564⟩,⟨Z1391,Z5462,Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z6880,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z3995 u76 76),Z7612,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4284,(R Z7799 u98 98),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z5000,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R (R (R Z5623 u43 43) u96 96) u107 107),Z1832,Z1832⟩,⟨(R u63 Z2836 63),(R Z7072 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z290,(R Z4456 u96 96),Z290,Z290⟩,⟨Z1027,Z5271,Z1027,Z1027⟩,⟨(R u7 Z1997 7),Z5774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7275,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4696,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R (R Z5382 u43 43) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u48 Z2261 48),Z6786,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3545,Z7470,Z3545,Z3545⟩⟩,⟨⟨Z641,(R Z4853 u76 76),Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),Z5486,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6911,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4032 u76 76),Z7639,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4321,Z7827,(R u1 Z45 1)⟩,⟨(R Z888 u20 20),Z5032,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5664,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2878,(R Z7134 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z4539,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,Z5310,Z1067,Z1067⟩,⟨(R u48 Z2044 48),(R (R Z5803 u43 43) u107 107),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3353,Z7331,Z3353,Z3353⟩⟩,⟨⟨Z466,(R Z4746 u76 76),Z466,Z466⟩,⟨(R u121 Z1265 121),Z5409,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,⟨Z3651,Z7505,Z3651,Z3651⟩⟩,⟨⟨Z679,(R Z4877 u76 76),Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5519 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z6943,Z2652,Z2652⟩,⟨Z4079,Z7681,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4380,(R Z7852 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,Z5206,Z910,Z910⟩,⟨Z1909,Z5698,Z1909,Z1909⟩,⟨(R u57 Z2941 57),Z7196,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4576,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z5338,Z1105,Z1105⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨Z3412,Z7387,Z3412,Z3412⟩⟩,⟨⟨(R Z515 u43 43),(R Z4797 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1328,(R (R (R Z5434 u43 43) u96 96) u107 107),Z1328,Z1328⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6858 u98 98),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3823,Z7571,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z720 7),Z4946,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,Z5563,Z1732,Z1732⟩,⟨Z2672,(R Z6990 u116 116),Z2672,Z2672⟩,⟨Z4114,Z7723,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4262 u96 96),(R Z7756 u28 28),(R u1 Z16 1)⟩,⟨Z779,Z4975,Z779,Z779⟩,⟨Z1820,(R (R (R Z5608 u43 43) u96 96) u107 107),Z1820,Z1820⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7043 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R (R (R Z4434 u43 43) u96 96) u107 107),Z247,Z247⟩,⟨(R u84 Z1004 84),(R Z5244 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5741,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z3048 121),Z7244,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z386,Z4632,Z386,Z386⟩,⟨(R u71 Z1161 71),Z5365,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2186 u98 98) u122 122),Z6753,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3472,(R Z7446 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z599,(R (R Z4834 u76 76) u96 96),Z599,Z599⟩,⟨Z1424,Z5470,Z1424,Z1424⟩,⟨(R u121 Z2538 121),Z6886,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R (R Z4000 u76 76) u96 96),(R Z7621 u116 116),(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4296,(R (R Z7810 u98 98) u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R Z5629 u96 96),Z1836,Z1836⟩,⟨Z2854,Z7078,Z2854,Z2854⟩⟩,⟨⟨Z294,(R Z4463 u96 96),Z294,Z294⟩,⟨Z1044,(R (R Z5277 u43 43) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z5779,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7287,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z436,Z4711,Z436,Z436⟩,⟨(R u84 Z1220 84),(R (R Z5387 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6794,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3551,Z7479,Z3551,Z3551⟩⟩,⟨⟨Z649,(R Z4860 u76 76),Z649,Z649⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5499,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z6922 u28 28),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨(R Z4043 u76 76),(R Z7647 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4335 u43 43) u107 107),Z7834,(R u65 Z66 65)⟩,⟨Z895,Z5045,Z895,Z895⟩,⟨Z1876,Z5669,Z1876,Z1876⟩,⟨Z2897,(R Z7149 u98 98),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z322 71),Z4545,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,Z5317,Z1074,Z1074⟩,⟨Z2057,(R (R Z5808 u43 43) u107 107),Z2057,Z2057⟩,⟨Z3372,Z7346,Z3372,Z3372⟩⟩,⟨⟨Z483,(R Z4768 u76 76),Z483,Z483⟩,⟨(R u121 Z1274 121),Z5419,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6829 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3668,Z7518,Z3668,Z3668⟩⟩,⟨⟨(R Z700 u110 110),(R Z4890 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5542 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6961 u28 28),Z2658,Z2658⟩,⟨(R (R Z4086 u43 43) u107 107),(R Z7690 u28 28),(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4387 u43 43) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),Z5211,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1920,Z5703,Z1920,Z1920⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7203,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z339 7),Z4584,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5343 u43 43) u96 96) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),Z5860,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3420,Z7396,Z3420,Z3420⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4803 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5440 u96 96),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u48 Z2461 48),(R Z6862 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3899,Z7584,Z3899,Z3899⟩⟩,⟨⟨(R u71 Z733 71),Z4950,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1738,Z5574,Z1738,Z1738⟩,⟨Z2680,(R Z6996 u28 28),Z2680,Z2680⟩,⟨Z4199,Z7731,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4269,(R Z7762 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4983 u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1824,(R Z5613 u96 96),Z1824,Z1824⟩,⟨(R Z2771 u125 125),Z7056,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z269,(R Z4440 u96 96),Z269,Z269⟩,⟨(R u84 Z1013 84),Z5253,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),(R (R Z5753 u43 43) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3079,(R Z7252 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z395 1),Z4640,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),Z5371,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2253 48),Z6761,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3498,(R (R Z7451 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z621,(R Z4839 u76 76),Z621,Z621⟩,⟨Z1447,(R (R Z5476 u43 43) u107 107),Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4010 u76 76),Z7626,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4303,Z7818,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5017,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R Z5641 u96 96),Z1851,Z1851⟩,⟨Z2863,(R Z7097 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z298,(R (R Z4478 u43 43) u107 107),Z298,Z298⟩,⟨Z1050,(R (R Z5283 u43 43) u107 107),Z1050,Z1050⟩,⟨(R u71 Z2021 71),Z5784,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z7300,Z3319,Z3319⟩⟩,⟨⟨Z452,Z4716,Z452,Z452⟩,⟨(R Z1232 u96 96),Z5393,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2295,Z6806,Z2295,Z2295⟩,⟨Z3635,Z7483,Z3635,Z3635⟩⟩,⟨⟨Z653,(R Z4865 u76 76),Z653,Z653⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5506,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z6929,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,⟨Z4058,(R Z7651 u28 28),Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z88,Z4352,Z7843,Z88⟩,⟨(R u84 Z902 84),Z5054,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1895,(R (R Z5675 u43 43) u107 107),Z1895,Z1895⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7167,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4556 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5322,Z1079,Z1079⟩,⟨Z2069,Z5823,Z2069,Z2069⟩,⟨Z3378,(R Z7355 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4775 u43 43) u76 76) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1280 121),Z5423,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6841 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3691,(R Z7527 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4921,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1718,Z5549,Z1718,Z1718⟩,⟨(R Z2662 u116 116),(R Z6972 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4098,(R Z7694 u28 28),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4399,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z947 84),Z5216,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z5711,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7211,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4602 u43 43) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,(R Z5348 u96 96),Z1129,Z1129⟩,⟨(R Z2131 u107 107),Z6716,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3427,Z7410,Z3427,Z3427⟩⟩,⟨⟨Z548,(R Z4810 u76 76),Z548,Z548⟩,⟨Z1370,Z5449,Z1370,Z1370⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z6866,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z3973 u76 76),(R Z7591 u28 28),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩,⟨⟨(R u71 Z746 71),Z4955,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),Z5582,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2691 u20 20),(R Z7000 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4210,(R (R Z7744 u28 28) u98 98),Z4210,Z4210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4236,(R Z7749 u28 28),(R u1 Z7 1)⟩,⟨Z770,Z4962,Z770,Z770⟩,⟨(R Z1813 u107 107),(R Z5596 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7023,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4412,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,(R Z5235 u96 96),Z961,Z961⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z5719 u43 43) u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7226,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4611 u43 43) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5357,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6727,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3445,Z7422,Z3445,Z3445⟩⟩,⟨⟨Z557,(R (R Z4826 u76 76) u96 96),Z557,Z557⟩,⟨(R Z1388 u95 95),Z5459,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u57 Z2509 57),(R Z6876 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z3988 u76 76),(R Z7596 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4278 u43 43) u107 107),(R Z7767 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4989 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R (R (R Z5620 u43 43) u96 96) u107 107),Z1829,Z1829⟩,⟨(R u63 Z2830 63),Z7067,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z287,(R Z4452 u96 96),Z287,Z287⟩,⟨(R (R u84 Z1021 84) u116 116),Z5265,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),(R (R Z5759 u43 43) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z3103 128),(R Z7267 u98 98),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4680,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,Z5378,Z1202,Z1202⟩,⟨Z2258,Z6779,Z2258,Z2258⟩,⟨Z3519,(R Z7465 u98 98),Z3519,Z3519⟩⟩,⟨⟨Z632,(R Z4847 u76 76),Z632,Z632⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5483,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2560,Z6903,Z2560,Z2560⟩,⟨(R Z4027 u76 76),(R Z7632 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,Z7824,(R u1 Z41 1)⟩,⟨Z882,(R (R Z5026 u43 43) u107 107),Z882,Z882⟩,⟨(R (R Z1867 u98 98) u116 116),Z5657,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R Z2875 u127 127),(R Z7130 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4524,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1058,Z5301,Z1058,Z1058⟩,⟨(R u48 Z2032 48),(R (R Z5793 u43 43) u107 107),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3328,Z7321,Z3328,Z3328⟩⟩,⟨⟨Z461,(R Z4741 u76 76),Z461,Z461⟩,⟨(R u57 Z1245 57),Z5405,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6815,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3645,(R Z7488 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z4872 u43 43) u76 76) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1659,(R Z5516 u96 96),Z1659,Z1659⟩,⟨Z2632,Z6939,Z2632,Z2632⟩,⟨Z4068,Z7672,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4371 u96 96),(R Z7849 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z5200,Z907,Z907⟩,⟨Z1902,Z5693,Z1902,Z1902⟩,⟨(R (R Z2927 u116 116) u118 118),Z7188,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),Z4570,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5331 u43 43) u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2080 u112 112),Z5829,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3386,(R Z7372 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R Z492 u76 76),(R Z4793 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5431 u96 96),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z6846 u28 28) u116 116),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3795,Z7561,Z3795,Z3795⟩⟩,⟨⟨(R u7 Z714 7),Z4935,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R (R Z5557 u43 43) u107 107),Z1729,Z1729⟩,⟨Z2668,Z6981,Z2668,Z2668⟩,⟨Z4108,Z7714,Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4247,(R Z7753 u28 28),(R u1 Z13 1)⟩,⟨(R u48 Z774 48),Z4968,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1817 u107 107),(R Z5604 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2758,Z7037,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4427 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z999 84),(R Z5241 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5727,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7241,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4616 u43 43) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5361,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z6744,Z2166,Z2166⟩,⟨Z3469,Z7440,Z3469,Z3469⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R (R Z4830 u76 76) u96 96),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R Z1392 u95 95),(R (R Z5464 u43 43) u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u57 Z2524 57),(R Z6881 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R Z3996 u76 76),Z7613,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4290,(R (R Z7801 u98 98) u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z5002,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5626 u96 96),Z1833,Z1833⟩,⟨(R u63 Z2839 63),Z7075,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z291,(R Z4459 u96 96),Z291,Z291⟩,⟨Z1030,Z5272,Z1030,Z1030⟩,⟨(R u71 Z2007 71),Z5775,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z3228 63),(R Z7276 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4700,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R (R Z5384 u43 43) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2266 u43 43),Z6789,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3546,Z7471,Z3546,Z3546⟩⟩,⟨⟨Z644,(R Z4856 u76 76),Z644,Z644⟩,⟨(R (R Z1499 u95 95) u125 125),Z5495,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6913,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4036 u76 76),(R Z7641 u116 116),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4323,(R Z7828 u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z5034,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,Z5666,Z1871,Z1871⟩,⟨Z2884,(R (R Z7135 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z319 71),Z4540,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,(R Z5314 u96 96),Z1070,Z1070⟩,⟨(R u48 Z2045 48),(R (R Z5804 u43 43) u107 107),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3355,Z7332,Z3355,Z3355⟩⟩,⟨⟨Z472,(R Z4747 u76 76),Z472,Z472⟩,⟨(R u121 Z1268 121),Z5412,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6822,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3661,Z7508,Z3661,Z3661⟩⟩,⟨⟨Z680,(R Z4879 u76 76),Z680,Z680⟩,⟨(R u65 Z1698 65),(R (R Z5523 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R Z6949 u28 28),Z2655,Z2655⟩,⟨Z4080,Z7682,Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z141,Z4383,Z141,Z141⟩,⟨Z915,Z5208,Z915,Z915⟩,⟨Z1911,Z5699,Z1911,Z1911⟩,⟨(R u57 Z2945 57),Z7198,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4580,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R Z5340 u96 96),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z5854,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3413,(R Z7390 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z519 u43 43),(R Z4799 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5435 u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6859 u98 98),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3854,Z7577,Z3854,Z3854⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4947,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1734,Z5564,Z1734,Z1734⟩,⟨Z2674,(R (R Z6993 u28 28) u98 98),Z2674,Z2674⟩,⟨Z4115,Z7727,Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4263 u96 96),(R Z7759 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4979 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1821,(R Z5609 u96 96),Z1821,Z1821⟩,⟨(R (R Z2767 u118 118) u125 125),Z7049,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z265,(R (R (R Z4435 u43 43) u96 96) u107 107),Z265,Z265⟩,⟨(R u84 Z1007 84),(R Z5245 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5745,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z3059 121),Z7247,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,Z4635,Z387,Z387⟩,⟨(R u71 Z1165 71),Z5367,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z6754 u28 28),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3488,(R Z7448 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z609,(R (R Z4835 u76 76) u96 96),Z609,Z609⟩,⟨(R u84 Z1429 84),Z5471,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),Z6889,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4002 u76 76),Z7622,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4298,(R Z7811 u98 98),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R Z5012 u43 43) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z5630 u96 96),Z1837,Z1837⟩,⟨Z2855,Z7079,Z2855,Z2855⟩⟩,⟨⟨Z295,(R Z4464 u96 96),Z295,Z295⟩,⟨Z1046,(R (R Z5280 u43 43) u107 107),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z5780,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z7288 u116 116),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨Z440,Z4712,Z440,Z440⟩,⟨(R u84 Z1221 84),(R (R Z5388 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6795,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3613,Z7480,Z3613,Z3613⟩⟩,⟨⟨Z650,(R Z4862 u76 76),Z650,Z650⟩,⟨(R u31 Z1558 31),Z5501,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6925,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R Z4044 u76 76),(R Z7648 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4339,Z7837,(R u65 Z67 65)⟩,⟨Z897,Z5047,Z897,Z897⟩,⟨Z1879,Z5670,Z1879,Z1879⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7151 u98 98),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z324 71),Z4546,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,(R (R Z5318 u43 43) u107 107),Z1075,Z1075⟩,⟨Z2059,(R (R Z5809 u43 43) u107 107),Z2059,Z2059⟩,⟨Z3373,Z7348,Z3373,Z3373⟩⟩,⟨⟨Z484,(R Z4769 u76 76),Z484,Z484⟩,⟨(R u121 Z1276 121),Z5420,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),(R Z6831 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3670,(R Z7520 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4891 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z5543,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z6964,Z2659,Z2659⟩,⟨(R (R Z4088 u43 43) u107 107),(R Z7691 u28 28),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4388 u43 43) u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),Z5212,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1921,Z5705,Z1921,Z1921⟩,⟨(R u121 Z2955 121),Z7204,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4590 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5344 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z5864,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,(R Z7401 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4804 u43 43) u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1341,(R Z5441 u96 96),Z1341,Z1341⟩,⟨(R u48 Z2463 48),Z6863,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3911,Z7587,Z3911,Z3911⟩⟩,⟨⟨(R u71 Z736 71),Z4952,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨Z2683,(R Z6997 u28 28),Z2683,Z2683⟩,⟨Z4200,(R (R Z7741 u28 28) u98 98),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4270,(R Z7763 u28 28),(R u65 Z21 65)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4985 u96 96),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1825,(R Z5614 u96 96),Z1825,Z1825⟩,⟨Z2825,(R Z7058 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4446 u96 96),Z270,Z270⟩,⟨(R u84 Z1017 84),Z5256,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),(R (R Z5755 u43 43) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7253 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z396 1),Z4641,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R (R Z5373 u43 43) u107 107),Z1182,Z1182⟩,⟨(R u48 Z2254 48),(R Z6762 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3500,(R Z7452 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z625,(R (R (R Z4840 u43 43) u76 76) u107 107),Z625,Z625⟩,⟨(R u31 Z1461 31),(R (R Z5477 u43 43) u107 107),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u121 Z2548 121),Z6895,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4012 u76 76),Z7627,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4304,Z7820,(R u1 Z37 1)⟩,⟨Z859,Z5018,Z859,Z859⟩,⟨Z1853,(R Z5645 u96 96),Z1853,Z1853⟩,⟨Z2864,(R Z7108 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4480 u43 43) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1051,Z5286,Z1051,Z1051⟩,⟨(R u71 Z2022 71),Z5786,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7301,Z3321,Z3321⟩⟩,⟨⟨Z453,(R Z4734 u76 76),Z453,Z453⟩,⟨Z1235,Z5394,Z1235,Z1235⟩,⟨Z2310,(R Z6808 u28 28),Z2310,Z2310⟩,⟨Z3637,(R Z7484 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z654,(R Z4866 u76 76),Z654,Z654⟩,⟨(R u31 Z1564 31),(R Z5509 u96 96),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2613,Z6931,Z2613,Z2613⟩,⟨Z4059,(R Z7663 u98 98),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4359,(R Z7844 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z5193,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,(R (R Z5676 u43 43) u107 107),Z1897,Z1897⟩,⟨(R u128 Z2912 128),Z7171,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4565,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,Z5323,Z1082,Z1082⟩,⟨Z2072,Z5824,Z2072,Z2072⟩,⟨Z3380,(R Z7357 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z488 u76 76),(R Z4778 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1282,Z5425,Z1282,Z1282⟩,⟨(R u48 Z2405 48),(R Z6842 u28 28),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3696,(R Z7528 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z705,Z4922,Z705,Z705⟩,⟨Z1720,(R (R Z5551 u43 43) u107 107),Z1720,Z1720⟩,⟨(R Z2663 u116 116),Z6975,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4100,(R (R Z7695 u28 28) u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4400,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),Z5219,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1925,Z5712,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z7216,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4603 u43 43) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R Z5349 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6717,Z2136,Z2136⟩,⟨Z3428,(R Z7413 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z550,(R Z4811 u76 76),Z550,Z550⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z6867 u116 116),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z3974 u76 76),(R Z7592 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u71 Z749 71),Z4956,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1792,Z5584,Z1792,Z1792⟩,⟨(R Z2692 u20 20),(R Z7010 u98 98),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4211,(R (R Z7745 u28 28) u98 98),Z4211,Z4211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32695 ok32695)
