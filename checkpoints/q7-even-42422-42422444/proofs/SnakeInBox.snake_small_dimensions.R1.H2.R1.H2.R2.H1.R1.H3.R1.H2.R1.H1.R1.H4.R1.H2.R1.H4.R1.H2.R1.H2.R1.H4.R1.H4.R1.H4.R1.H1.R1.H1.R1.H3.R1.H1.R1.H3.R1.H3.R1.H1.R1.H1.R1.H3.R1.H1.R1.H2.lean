import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s16252 : Store4 := (node (node (node (node (node (lf 155653) (lf 65424633159703) (lf 9445818464107209818288) (lf 126456051843126)) (node (lf 1187981) (lf 15369609411) (lf 3244303) (lf 136354743648356)) (node (lf 15101075609) (lf 53331750412361) (lf 3457393) (lf 1130494776941264932)) (node (lf 129754184654988) (lf 15504007331) (lf 9150638986443679940632) (lf 8191029983444245594120))) (node (node (lf 73735) (lf 12953526455) (lf 958517) (lf 9150666026733141884986)) (node (lf 1286291) (lf 1646729) (lf 3162411) (lf 1130493675550572552)) (node (lf 10773132750418740527108) (lf 123709085524113) (lf 3506557) (lf 1130517866820010022)) (node (lf 16040468655) (lf 1108016365720846502) (lf 9150422824656682041388) (lf 8781505937789120135176))) (node (node (lf 614411) (lf 137451504287898) (lf 2056411) (lf 9150611991234194735176)) (node (lf 1253513) (lf 1053962173263995074) (lf 3440961) (lf 1130500272888872972)) (node (lf 8486322024707295297670) (lf 52232909840411) (lf 1080989263955099748) (lf 1130514568956166192)) (node (lf 106114751783085) (lf 9224444023324234498250) (lf 8633895980591412068404) (lf 1071957876451164182))) (node (node (lf 81605370723245044590002182) (lf 106115691389105) (lf 3227907) (lf 126458467762266)) (node (lf 19059154970) (lf 6376005711) (lf 3359067) (lf 1130514567211335702)) (node (lf 1515697) (lf 193520556818520) (lf 8412526029114077249560) (lf 138002265882694)) (node (lf 12148170899) (lf 132507192090855) (lf 128654940913716) (lf 104465953243198)))) (node (node (node (lf 548883) (lf 105015642841255) (lf 811059) (lf 8633941019886220738618)) (node (lf 14026940553) (lf 1876173) (lf 3227927) (lf 131956831289446)) (node (lf 123158188490904) (lf 62128917192777) (lf 3252619) (lf 1130507971080994852)) (node (lf 3288719403) (lf 195720855199842) (lf 98966515908636) (lf 747672310840082440))) (node (node (lf 1122439) (lf 12953526453) (lf 2040055) (lf 119859653066816)) (node (lf 1482909) (lf 58829979607107) (lf 3211569) (lf 138001058430984)) (node (lf 15369347237) (lf 8855446076609906933904) (lf 1116976279532273688) (lf 138000520839210)) (node (lf 1071961176731410598) (lf 2040039) (lf 109962706092076) (lf 936823495189987336))) (node (node (lf 95118293082253) (lf 106115691405495) (lf 2056429) (lf 9150639012831959007304)) (node (lf 50031738740763) (lf 182524299550794) (lf 3162439) (lf 137998105100300)) (node (lf 12416589991) (lf 137453853434058) (lf 1117021359509012586) (lf 1130534360165761072)) (node (lf 16174686381) (lf 15906726117) (lf 105565196386356) (lf 101166210547750))) (node (node (lf 1433735) (lf 12953526449) (lf 3416479) (lf 136354072559706)) (node (lf 10537361549) (lf 7449731147) (lf 3408225) (lf 1130493676758532122)) (node (lf 58827831877675) (lf 17248821471) (lf 8633895965198249279512) (lf 138004682096710)) (node (lf 12550824099) (lf 1080995317645164718) (lf 8633913996089433210934) (lf 114361557975110)))) (node (node (node (lf 1597575) (lf 135802505322663) (lf 2023651) (lf 119859250413626)) (node (lf 1204243) (lf 12027736546106405347334) (lf 3293467) (lf 136355548954736)) (node (lf 2886000675) (lf 101553901350691461298487312) (lf 3539321) (lf 1130525563267301412)) (node (lf 3154468903) (lf 1876133) (lf 8486313016404165951532) (lf 792708307113869320))) (node (node (lf 40133852209157) (lf 16711688377) (lf 2023607) (lf 131954281152576)) (node (lf 12282159251) (lf 120410416455883) (lf 3424565) (lf 1130517864806744072)) (node (lf 10846928735012479320070) (lf 16510599318) (lf 1116991672695062580) (lf 138002265882666)) (node (lf 62126769446929) (lf 1876169) (lf 8634085127377715462188) (lf 828744804203675660))) (node (node (lf 112161729937549) (lf 105565935583406) (lf 17249018081) (lf 123158993305676)) (node (lf 85232590957989897410068490) (lf 114912724082829) (lf 3342663) (lf 1130525561656688652)) (node (lf 1515687) (lf 1576312102422429726) (lf 16644104312) (lf 138002669437008)) (node (lf 8855301943827497320592) (lf 16175177933) (lf 112162266251316) (lf 936839987864404006))) (node (node (lf 1187857) (lf 1597507) (lf 3227913) (lf 9150666047623862812768)) (node (lf 6375596059) (lf 14027448523) (lf 3424613) (lf 138001058578458)) (node (lf 90068884532267569981440010) (lf 6913040483) (lf 8633977029991542095896) (lf 1130534361910591562)) (node (lf 1387172460461703204) (lf 202317723713584) (lf 119858981978166) (lf 1071971072872398928)))) (node (node (node (lf 106663500726406) (lf 9076626847213796245654) (lf 1859763) (lf 8855473085556978401338)) (node (lf 1466515) (lf 44535120453641) (lf 3162407) (lf 138002266234954)) (node (lf 15235080355) (lf 123709085573321) (lf 3391869) (lf 138001058676774)) (node (lf 7449468967) (lf 65428391780423) (lf 100067101294636) (lf 101164197281800))) (node (node (lf 900803498022609030) (lf 34638576050203) (lf 1693419988264583256) (lf 119860189937736)) (node (lf 1253527) (lf 8634058124478226456770) (lf 3473723) (lf 1130488178260787212)) (node (lf 11745419427) (lf 53332287234073) (lf 1117002667811340360) (lf 138004682096682)) (node (lf 91882494649641645491191824) (lf 2040009) (lf 126455380754476) (lf 936825694213242892))) (node (node (lf 385041) (lf 175926223028272) (lf 17248821441) (lf 136353133035596)) (node (lf 119857237680274) (lf 1062963875027697804) (lf 3490125) (lf 137998775959574)) (node (lf 12416491657) (lf 123160269373646) (lf 94568200896536) (lf 1130514569895690302)) (node (lf 3959873587) (lf 15906480301) (lf 9150611980239078457396) (lf 855780690921766960))) (node (node (lf 3288473609) (lf 1859779) (lf 3260685) (lf 8855473108646722584676)) (node (lf 12953297049) (lf 16040714443) (lf 3457387) (lf 1130517866014703642)) (node (lf 24741897609229) (lf 15369789635) (lf 8486511163792654336024) (lf 138004682096728)) (node (lf 101167217918116) (lf 16175194289) (lf 8634103147273783115830) (lf 936853182003937342))))) (node (node (node (node (lf 286725) (lf 101717107957911) (lf 974947) (lf 128655075131446)) (node (lf 14026940557) (lf 1876163) (lf 3260687) (lf 8855491124144743727206)) (node (lf 15101075601) (lf 53331750395977) (lf 3482023) (lf 137999715483684)) (node (lf 129753983254668) (lf 15772442819) (lf 128653061865496) (lf 693629115311538184))) (node (node (lf 188423) (lf 136902151184567) (lf 2023543) (lf 131953878499386)) (node (lf 1482899) (lf 14027399305) (lf 3195179) (lf 1130494775062216712)) (node (lf 11611185315) (lf 8855446076609906966728) (lf 3539325) (lf 137999850078246)) (node (lf 12819226791) (lf 1892581) (lf 102266124582956) (lf 74772696842248))) (node (node (lf 42334217805837) (lf 1564735) (lf 2056379) (lf 125357748158536)) (node (lf 1515673) (lf 1053962173398212802) (lf 3473729) (lf 101164465954828)) (node (lf 12416508069) (lf 50033349713947) (lf 15436144742) (lf 1130517867491098672)) (node (lf 12953460911) (lf 1126030764565946594) (lf 9150404814656219037748) (lf 909828290133966874))) (node (node (lf 1187975) (lf 12953575609) (lf 3252619) (lf 8855491117547673960538)) (node (lf 19059154956) (lf 7449747535) (lf 3490139) (lf 1130517865746268182)) (node (lf 1450121) (lf 193520556818512) (lf 9150395792063801491480) (lf 138002668585030)) (node (lf 12550856883) (lf 1080995317913796814) (lf 131953475846196) (lf 909831590682116158)))) (node (node (node (lf 548899) (lf 105015642841239) (lf 679987) (lf 9150449853951027707962)) (node (lf 1450129) (lf 125358017413314) (lf 3293463) (lf 136354877866086)) (node (lf 123158188458128) (lf 53331750363153) (lf 3408249) (lf 137999715713060)) (node (lf 3288719399) (lf 1603345245797105700) (lf 9150422815860589019164) (lf 8191102041038283653128))) (node (node (lf 1237127) (lf 12416622745) (lf 16712130743) (lf 125357211287616)) (node (lf 98966516727954) (lf 99739700883462732043010058) (lf 3244337) (lf 1130507969201946632)) (node (lf 15369412773) (lf 8855446076609772716176) (lf 10201653272) (lf 16845832234)) (node (lf 1450033) (lf 1892553) (lf 112161729380396) (lf 8781587002582412951560))) (node (node (lf 112711552966797) (lf 106115691405487) (lf 2105581) (lf 9150666034429723279432)) (node (lf 85231410240267290920763402) (lf 182524098199564) (lf 3211591) (lf 1130514566540247052)) (node (lf 11879637129) (lf 137453853434010) (lf 15704342539) (lf 138001461477438)) (node (lf 106114751766673) (lf 15906726093) (lf 8265042163909842763828) (lf 8781505954281794551846))) (node (node (lf 1695879) (lf 17248559289) (lf 3482023) (lf 125359358771296)) (node (lf 1286285) (lf 6375989319) (lf 3440993) (lf 1130494776270176282)) (node (lf 90067113590792198824411146) (lf 17248821457) (lf 100065759117336) (lf 1130517869235929162)) (node (lf 12550824083) (lf 1076488969238724782) (lf 9150422830154240180278) (lf 12348751942)))) (node (node (node (lf 1335443) (lf 135802505322647) (lf 2023603) (lf 123157785346106)) (node (lf 1812127763) (lf 12027736546106338197510) (lf 3490077) (lf 137999850315814)) (node (lf 6644097059) (lf 101553901350691461298454544) (lf 3187075) (lf 1130534359360454692)) (node (lf 4228243499) (lf 1892455) (lf 9150395803058917769260) (lf 855785093397463048))) (node (node (lf 9739988966106397196292) (lf 9150449853405433594008) (lf 2039929) (lf 136352327729216)) (node (lf 819738705199775878) (lf 120410282221763) (lf 3473717) (lf 137997836812296)) (node (lf 10847144907794593103878) (lf 2015382) (lf 1035927978913873974) (lf 138002668585002)) (node (lf 11215908654132681342992) (lf 16712081609) (lf 123156845821996) (lf 909828289194442764))) (node (node (lf 918828892453732493) (lf 105565935550638) (lf 17249018049) (lf 125358016593996)) (node (lf 102814874558611) (lf 15906480331) (lf 3195211) (lf 1130488178931875862)) (node (lf 1368201) (lf 15101321435) (lf 7379400274593406222360) (lf 138003608961118)) (node (lf 1466419) (lf 16175177901) (lf 119858847760436) (lf 111063023042602))) (node (node (lf 1140957193) (lf 5033746499) (lf 3293449) (lf 131956428636256)) (node (lf 4228112407) (lf 14966989007) (lf 3457381) (lf 1130507970409906202)) (node (lf 1417261) (lf 7181475939) (lf 9150485864056349065240) (lf 138002668650576)) (node (lf 169332575739954) (lf 202317723467824) (lf 8634085132875273601078) (lf 130854232637528)))) (node (node (node (lf 872488965) (lf 9076653868811560468630) (lf 137455464104114) (lf 126456320278586)) (node (lf 10403111059) (lf 48933166964745) (lf 3211559) (lf 1130480481410842632)) (node (lf 1017911383462019235) (lf 123709085556937) (lf 3416479) (lf 1130507971215212582)) (node (lf 7449600047) (lf 65428391780391) (lf 7527109346167288709164) (lf 855758700689211400))) (node (node (lf 106507) (lf 32439015923739) (lf 206716307144792) (lf 8412724213885960978504)) (node (lf 12416393367) (lf 981897982156300482) (lf 3350935) (lf 1130493675819008012)) (node (lf 12282290339) (lf 66526963769369) (lf 13422878792) (lf 138001058758704)) (node (lf 11216124835161333678096) (lf 1117024664420122824) (lf 128654404042796) (lf 828753600967917590))) (node (node (lf 647185) (lf 21475369022) (lf 1157561459784024256) (lf 123159932829786)) (node (lf 119859250954395) (lf 1695823) (lf 3178833) (lf 1130500273559961622)) (node (lf 1515685) (lf 1843297) (lf 7379508360984463310872) (lf 1130517868430622782)) (node (lf 12282405043) (lf 62129856929895) (lf 125356405981236) (lf 8781505959779352690736))) (node (node (lf 5435957257) (lf 15235375299) (lf 3293453) (lf 126459138850916)) (node (lf 15100780697) (lf 16040845519) (lf 3285391) (lf 137999044771866)) (node (lf 26941055082509) (lf 15369789603) (lf 123155503644696) (lf 1130534363252768862)) (node (lf 1499191) (lf 132507191877809) (lf 9150611981338590085174) (lf 114355115524166))))) (node (node (node (node (lf 548869) (lf 105015777091751) (lf 974899) (lf 136351656640566)) (node (lf 1187977) (lf 1679561) (lf 3293455) (lf 128658296356966)) (node (lf 105563586494608) (lf 62127843418185) (lf 3539313) (lf 1130500274499485732)) (node (lf 1062946280693858444) (lf 15772442787) (lf 136349643374616) (lf 747672309632122888))) (node (node (lf 319495) (lf 12416639129) (lf 8121147495) (lf 136351925076026)) (node (lf 1286297) (lf 1663051) (lf 3309867) (lf 137997836435464)) (node (lf 12148056227) (lf 8265082710607389065360) (lf 3383707) (lf 1130525563401519142)) (node (lf 16040452263) (lf 16175128777) (lf 105564659515436) (lf 1071931485487415304))) (node (node (lf 80999653353768227677749252) (lf 35738356244535) (lf 3113076) (lf 8855473093253559795784)) (node (lf 12416393353) (lf 1679437) (lf 3522881) (lf 138001058463756)) (node (lf 11208532105) (lf 1558297154224275530) (lf 15435874315) (lf 138000521166896)) (node (lf 12953460909) (lf 1126029664987136202) (lf 100067638165556) (lf 8781505953182282924068))) (node (node (lf 1433745) (lf 12953575601) (lf 3318163) (lf 128657491050586)) (node (lf 1286299) (lf 5302214727) (lf 3277151) (lf 1130525562327777302)) (node (lf 1515657) (lf 193520556769360) (lf 98966247473176) (lf 16845045830)) (node (lf 12282388643) (lf 1080995317913796782) (lf 136351522422836) (lf 936853188446388286)))) (node (node (node (lf 77978150488493595035746308) (lf 100617327796375) (lf 13651122103079349665842) (lf 9150503897146556252218)) (node (lf 1712273) (lf 12027628456416746422278) (lf 3195163) (lf 131957099724906)) (node (lf 2617548835) (lf 101553310987325458780586000) (lf 3424633) (lf 1130514568150859812)) (node (lf 4228259887) (lf 195720855199780) (lf 8265042150715703230492) (lf 74772696612872))) (node (node (lf 1368199) (lf 16711622837) (lf 2023655) (lf 126456722931776)) (node (lf 10256632915856606773254) (lf 99740291233317385855918090) (lf 3309873) (lf 137997836664840)) (node (lf 1026919682631049378) (lf 2015454) (lf 1008900883591462956) (lf 138001460477994)) (node (lf 35737416605713) (lf 1974501) (lf 8634058105779951190060) (lf 1071931485487562760))) (node (node (lf 94568470151309) (lf 106115691372719) (lf 17181917420) (lf 136352864600136)) (node (lf 85232590831888008332066826) (lf 182524299550732) (lf 3227975) (lf 1130517865075179532)) (node (lf 1450151) (lf 137453651968154) (lf 1117024658043895920) (lf 16845832262)) (node (lf 12953460881) (lf 15906726061) (lf 109963242962996) (lf 936839987327451174))) (node (node (lf 1695919) (lf 17248559281) (lf 3383707) (lf 126458870415456)) (node (lf 2080595991) (lf 7449731143) (lf 3514795) (lf 137999044395034)) (node (lf 90068884478223274941366282) (lf 140752589668560) (lf 102264782405656) (lf 138002265997386)) (node (lf 6863008549520194945170) (lf 1974385) (lf 8633977046484216512566) (lf 130854232637510)))) (node (node (node (lf 1597587) (lf 9076653869361651925158) (lf 2056419) (lf 125356808634426)) (node (lf 1237139) (lf 1646665) (lf 3522845) (lf 16845832309)) (node (lf 12013838499) (lf 123709085573325) (lf 3219847) (lf 137999849701414)) (node (lf 7449468971) (lf 61029808365639) (lf 98967589650476) (lf 101164197134344))) (node (node (lf 79791760533807327459983364) (lf 1531963) (lf 1693419988264583256) (lf 9150503904843137646664)) (node (lf 1253401) (lf 129206375243971) (lf 3522869) (lf 1130525561388253192)) (node (lf 10847144912193109417990) (lf 16510599318) (lf 1116992772206690358) (lf 16845045802)) (node (lf 11216124835161333678124) (lf 2040049) (lf 125355869110316) (lf 101164465717260))) (node (node (lf 139271) (lf 105015844192430) (lf 17248952545) (lf 128656551526476)) (node (lf 120409073885339) (lf 13758980237) (lf 3293515) (lf 1130493676490096662)) (node (lf 12416589989) (lf 15101321423) (lf 6641602569237720039448) (lf 138004682702958)) (node (lf 3691421747) (lf 15906676941) (lf 8634085131775761973300) (lf 12348751914))) (node (node (lf 3288473613) (lf 5570617411) (lf 3178765) (lf 136354475212896)) (node (lf 6375596055) (lf 16040730831) (lf 3506533) (lf 137999044624410)) (node (lf 26941055131685) (lf 15504023779) (lf 109961363914776) (lf 1130525566220091472)) (node (lf 169332575739940) (lf 17248952559) (lf 123157516910646) (lf 936853181466984510)))) (node (node (node (lf 2483101701) (lf 106115288719541) (lf 991349) (lf 8855491099955487916090)) (node (lf 12147957907) (lf 48933703852041) (lf 3227943) (lf 1130485978969063432)) (node (lf 1351717) (lf 132506252353741) (lf 3441021) (lf 137999849930790)) (node (lf 11879702695) (lf 61029808136231) (lf 8043618180232095678508) (lf 855758701897170952))) (node (node (lf 221195) (lf 1414164371814629418) (lf 140754200477880) (lf 9150593976835685220424)) (node (lf 10268893321) (lf 1053955576194228418) (lf 3375425) (lf 1130494775330652172)) (node (lf 12282355879) (lf 66526426767385) (lf 1080976069815566412) (lf 1130507971886301232)) (node (lf 11216124835161333661712) (lf 61030076604459) (lf 131952938975276) (lf 855785094336987158))) (node (node (lf 253959) (lf 175926223028272) (lf 3187075) (lf 8634112174264247173210)) (node (lf 119859250946194) (lf 5436465227) (lf 3293521) (lf 138001058545686)) (node (lf 1351817) (lf 53332690018385) (lf 7527082313574408159256) (lf 1130525565012131902)) (node (lf 12550840499) (lf 61030076833871) (lf 8634112153373526245428) (lf 96762929397808))) (node (node (lf 5436219409) (lf 1646787) (lf 3162383) (lf 128658162139236)) (node (lf 12953297041) (lf 1071978771065200842) (lf 3309935) (lf 1130525562596212762)) (node (lf 96768634421388) (lf 15772475619) (lf 9150611964845915668504) (lf 630578720528236552)) (node (lf 30239992635415) (lf 16175177937) (lf 125356540198966) (lf 1071971067906097222))))) (node (node (node (node (lf 286739) (lf 105015777091735) (lf 811091) (lf 8043645209526441345082)) (node (lf 11879456905) (lf 1876169) (lf 3326223) (lf 9150666050922397696102)) (node (lf 123155772539024) (lf 62128917192781) (lf 3359091) (lf 138001058660388)) (node (lf 1433647) (lf 8634112179769926238370) (lf 9150395794262824747036) (lf 7674593206973476683784))) (node (node (lf 581639) (lf 16711622839) (lf 8121147447) (lf 112163071557696)) (node (lf 1482905) (lf 58829979623499) (lf 3178801) (lf 1130500272620437512)) (node (lf 12148121765) (lf 8855378520966094717072) (lf 1053925884748972056) (lf 1130534359494672422)) (node (lf 16040583343) (lf 1974503) (lf 8265042159511796252716) (lf 909801897425715208))) (node (node (lf 81000834017446539126980612) (lf 35738356244511) (lf 2105595) (lf 126457259802696)) (node (lf 1269787) (lf 44535388921869) (lf 3547567) (lf 1130507969470382092)) (node (lf 1368229) (lf 122610245001371) (lf 1080992562489983082) (lf 1130525564072607792)) (node (lf 11879686289) (lf 16175177963) (lf 8486340042399976734772) (lf 7010555472807673069606))) (node (node (lf 1695889) (lf 17248559295) (lf 3350935) (lf 131956025983066)) (node (lf 10537361549) (lf 6375989323) (lf 3318163) (lf 1130534358420930582)) (node (lf 828759099600830600) (lf 15101321425) (lf 8412535036313332006936) (lf 138003608223814)) (node (lf 12282388627) (lf 1080995317913600174) (lf 8043618185729653817398) (lf 104465953390654)))) (node (node (node (lf 1204359) (lf 105015642742935) (lf 2056439) (lf 112162668904506)) (node (lf 14027202705) (lf 98531217785703672605851654) (lf 3277083) (lf 136355146301546)) (node (lf 2885984291) (lf 101553901283135817486237712) (lf 3449251) (lf 1130517866685792292)) (node (lf 7449485359) (lf 1941733) (lf 9150485866255372320796) (lf 7010555456314998652936))) (node (node (lf 1122313) (lf 12953526425) (lf 16577781943) (lf 128655746220096)) (node (lf 12282175639) (lf 99740291233317385788735498) (lf 3391797) (lf 1130514566271811592)) (node (lf 1368103) (lf 1818774) (lf 1008905281637974068) (lf 16844898346)) (node (lf 62126769446957) (lf 2040037) (lf 119858310889516) (lf 8781650052977196253192))) (node (node (lf 112160656195725) (lf 105565935583414) (lf 17249018097) (lf 9150593979034708475980)) (node (lf 85232590957989897477251082) (lf 14027432139) (lf 3293511) (lf 137998105247756)) (node (lf 12416508041) (lf 1826911) (lf 16107044871) (lf 138002266783818)) (node (lf 16174817457) (lf 16175177957) (lf 9150503893848021368884) (lf 91265371258918))) (node (node (lf 113261375783046) (lf 1153027620231119024) (lf 3178761) (lf 128657893703776)) (node (lf 4228112411) (lf 7449862223) (lf 3391845) (lf 1130500273828397082)) (node (lf 90068884532267570048622602) (lf 1859683) (lf 8412616101106624823320) (lf 1130525565817438282)) (node (lf 1482805) (lf 62129856716849) (lf 109963377180726) (lf 114361558040656)))) (node (node (node (lf 1597603) (lf 9076653869361651925142) (lf 2056371) (lf 8634112156672061128762)) (node (lf 1269907) (lf 48933703852103) (lf 3309861) (lf 16845283398)) (node (lf 15235063971) (lf 132505178595533) (lf 3375485) (lf 1130500274633703462)) (node (lf 4228243495) (lf 61029808365607) (lf 9150404810258172526636) (lf 936849886690279432))) (node (node (lf 9740205138888510980100) (lf 34638576115755) (lf 206716307161204) (lf 9150566955237920948296)) (node (lf 48929945346057) (lf 129207314800843) (lf 3359035) (lf 1130534357481406472)) (node (lf 88859811120685952352403462) (lf 66526963769417) (lf 981886982408585274) (lf 138003608223786)) (node (lf 11216124826914795126800) (lf 1974473) (lf 8634112148975479734316) (lf 76971720097804))) (node (node (lf 253969) (lf 1581121) (lf 17248952513) (lf 9150666036628746534988)) (node (lf 102265051635858) (lf 14027432077) (lf 3457357) (lf 1130494776001740822)) (node (lf 1450149) (lf 14967070927) (lf 8264916047727113371672) (lf 138001460543550)) (node (lf 3959857203) (lf 15906676909) (lf 123157382692916) (lf 909828291610361904))) (node (node (lf 5435957261) (lf 1663171) (lf 3195149) (lf 8634112179761805312100)) (node (lf 6375858207) (lf 14966972619) (lf 3539301) (lf 1130514567479771162)) (node (lf 26941055131661) (lf 15772459235) (lf 8412724187497681911832) (lf 1130534362313244752)) (node (lf 12416622771) (lf 16175194321) (lf 8486529194683838267446) (lf 104459510792254)))) (node (node (node (lf 2483134469) (lf 12416639157) (lf 958565) (lf 128655343566906)) (node (lf 1253523) (lf 14027399305) (lf 3309863) (lf 1130488177992351752)) (node (lf 55528894341157) (lf 123709085556881) (lf 3473789) (lf 1130514568285077542)) (node (lf 12819243183) (lf 16040911015) (lf 8633913990591875072044) (lf 8191210127429340741640))) (node (node (lf 352267) (lf 137451705688242) (lf 2056427) (lf 123158724870216)) (node (lf 12416393367) (lf 1053962173398221003) (lf 3408193) (lf 137998104870924)) (node (lf 15503646887) (lf 1794139) (lf 15033491552) (lf 138000521019440)) (node (lf 11879702701) (lf 1630361895557480490) (lf 136350985551916) (lf 101165136658454))) (node (node (lf 385055) (lf 21475369008) (lf 3219847) (lf 8855473103149164445786)) (node (lf 1286173) (lf 5436465223) (lf 3342673) (lf 137998776188950)) (node (lf 12416589961) (lf 1585320401457315920) (lf 8264952076524132401176) (lf 1130534361105285182)) (node (lf 12148170915) (lf 13503521126143666798638) (lf 126455917625396) (lf 936845485422542896))) (node (node (lf 9731940489) (lf 1679555) (lf 3211535) (lf 131956697071716)) (node (lf 15101075613) (lf 1712209) (lf 3408241) (lf 1130534358689366042)) (node (lf 129754184655012) (lf 15504007363) (lf 125354526933016) (lf 675614716802023432)) (node (lf 34638307581975) (lf 17248952529) (lf 8634112154473037873206) (lf 34638307581975))))))
set_option maxRecDepth 524288 in
private def p16252 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ec0c782d109a20b5c38f81111112126c22f84a302d61104330815d01921abc03c886285af10fc1de881f0ced0a8e00f840f082a0e842dc405590f6122c22082a300aa0b8c17782ed0ec620243b342a38882103c03e807505ae1b3202ac85d0112007c447840f082a0e8404d848b10f6063c221844100aa019403382510b72040c0bb83590545015642e808900aa007c20784150742026c43d848b10fe22442dc81770d921b3414c88150d350b5e404832c854700fc35e86b90da2225c4444089803e223c245887b031e022438a872f0d4a0bb403c82d70d7e119415142d7910a0224352872f0cbe0a64399808305ae0142442c0890d4a1cbc42e865f08cb0a6c39a408980aa1194044881490a3110c30d4815805602f401c446589161cbc02a801f081e10541d0887b0892111c200873307de191414b873480ab0154428872a8547006c4398037026611bc005845d09920a3a02ac09b08ca217414a801f081e10541d0848b10f6063c02a82a3102a05dc2dc4815911e1af4364869b11120bb44394465852a007c20784150742026c43d848b054221bc32f846510da2242232c46505a30bc41684465831e110421f84d108ca01e434f86af102a0ef432e44d185d20bb43b04465911e110c220843f08ca1c7437a876111120ef424e86170cba118c064889488cb1344444849f10e6119435784cf110913462218441087e1bac38f83bd04e6185c32e828f0192119e268806108ce121a439c499093e1174232846f099e21ca32fc01f111e103c20a83a10136122c43d818f0e2a1cbc35282ed00f2197c041889900da0b443988273051e1324267845d08ca11bc24f8037000604ca44cc09b0dda21bc015844304aa01bc0fd82f3026a1cdc44bc49d01e2118c44ac48100c1197e224844708021866436818f0886110443786ed0e5e1ccc35282ed07de197c30c80c91127018423e848108ba118c23784cd10e721cc01b42a3852a0a8c448c88f081e10541d08449088e10044464683888610fc341861902d206da447c025004e1c72446c03f031e110c220843f111a0b8c1f786830cbe18640b481b7094e117423e849900c2222406486ea911b1c843b1888905da127c23284cf0521222e220888790121cca02ac055031e221c44488510e3122260888132910f016c02a849f08ca133c44388510e99221e14a8290910b09cc14742d1888210fc1684883804a212c394488181fe0d6243dc87b0886093c131873a90f7007c245887b0e8621fe220880910fb103c196487b8e2e1ca40888199004a07ec098849f08ca133c17180250e8a1cfc14b886b873a0a4200fc48b0886068c435885d10ce21ec12882550442083c39d8257032a00fc22086c502ee007c404884f10ed007e2248447080216f41f786e301da051c37c870f10a6037c00f487b8916219c43581a3005a110c420825104aa083c39d86c504ae110443882db05c60bbc037808d02060d643ba4871807e05dc03a887088ef0244049883f0dd906e60dc8060803f01d400f8045036611dc28a84a890f31424240486b828e21aa0dcc48503721194256487790ea1bf407a86d290eb03b407886e490e700141474871831e212401180270dbd21be01e803f0dd921b603e80790d6121ae224817f0dcf020437348698dda03b436c486782a21caa247c4fb091d21962218261040a093a431c18b004a110c03088490902095c231824f093a07ec09848619096095c0fd824e81cf039c429485f84ca2176224818090b702040c048598a26132242bc4cd05190996221819f04ca0942429c4430882036a280c417081e00ac01682190a012106221826304a120f604a80b28dcf03ac026448b88861b9c127883d0dce214c24587388dcf098c3aa448b89161b9a168c2d1057d122e245809101262102245c0230886093c12881fb030e068c0568727091604440988465093d215624f806108ca121204dc4430882026a429c84f0dfe03b4373875510a3110c1038263049d213e2218441109b039406d405d80be0174425c1110261026e04d80dc909306cc423c061108b129c289847c90870bac3b44501888601a412a446b88d61402420c83f0dfd20ae095882a907f110c22080dc907b081c3aa483b881e0cca41cc443034e0942402c50b08d311a428c8804906f142c257c51b095d088e2158453044610f241ac83109d112f640c801888db11b425e483388da12f412d451d8a3a111240dc1f30963111440d84b0897f12fc418c4690a321112417c41d086d20b628784b086bf004c00a838686570d7c286850f09d50c8e1918067065520ae11481f890531264413c513094d09062218240904b019c08340c1805202140608038904707740fc482180d6006240fc41f071a207622284f11037143c28e4819822a045c20d481785ee0b0a208c41106610c4616e8310902b0cfc404880c90270bcc1944811887e110c30f480f8992144c26d436b86d61132406c6af06821ad2405c45908990b3e13b82ce90130d9c1798358853f00a4044829f00710b3e16782f10575201e22282590a32146c25f4439884e0cec21c4805883a1112292c2a709c30d1422284e10a2f149428b4803883a10dc1c588018a1613be28d84ee86430f64226431986320c8403747ff883a109c21c423d835e0fca0ecc1d9048a08f221ac41d0869193e18283090c9d) (ReplayFast.packedGroup 6 0x6d621f8398815b02b4399410f8312062c38a4091911e026c0d984ab0a121274048810f10961c62087c88f0e2a04c4086815d0e0502460d984ab0a121274238888f10de10fc0488135109604c41c986a50e5e000c1f2803707ee0a643994091836612b427384dd111e10fc375871d0d4602441f683e705b60bec42480f10e4902460488721011a02b617a806e8123110416f82990a0e0c4c078835b0e4a008e17d8358801b06ac02a81a7087e110c41c825704aa07ec09f820f07ca0fac1f683f705f6051c0a9886d036a06f4255850908c2122401181890019008e011873708ee03d4056400d8046069c21f83eb05f60be401f81b910ee03d441f87670d6a1c443b78091021e0074139800c836b21b436c8189036a1b8c36f84ab0daa1a7414c80270a120074238803686630cc422ec1a710810e661f583a707cd0c6e015831a837310fc1f283eb07da0b6c0dc43318356015218dc207016505ee0bd86930d7d098e12b81ba81130224425417b82f605dc38141ad8a1211c2089c0230e01015600f848b0886110421f887b031e01540d681130e3e1b5c28b80230e3a0bb418d8715007e098c12781fb108201b41618015107e1bac07680930e01098e089801f035a1c7c245887b00aa098c18dc71d05da1b5c0118517031e110c20b840f0432093c11d825700da1a2438a8871007e1af403082d108fa1c8422e83ef094e06ea089c055003e110421f823b00da044c100c277058507f603e80608227044c0d6874e8227056c0b28025035a0154245887b031e007c2248447082a103c1d081fd06621c3438586a107320bb41ce831b08021c3c1f782990c8a21cc1d883b9026604d433c8687022608044014331891621ec0d68025031e007c08683310d5e05bc268876100f204cc439845f85361db21ccc07900ea21b4168869a8663110421f884104ee01b4161431b88820b3a0fec025031e110437086d50d3a1b7c086807905da0e74099887305320b3c37141ad8662098c0fe85ad0636044424583bd004a010443d818f088610fc12781fb1096126c22f84a302da06b431741fd89160c6c1de8399066216b4174804110f6063c0fe80ed073605d40bb815b0dd2039c35d439b82220094221816d0942128c22e845f094e126c43081b283fb0444012818f088610fc431806102ea1204231849d1112212c1cd81fb03fa093c11882290bc21a3c21081f1106e10da18dc48b10f6015402082e90b5a0cc41cc865f06361b7423b8025031e110c131824f03f6207407386bf02f61a5a40ec04110d21c06030848108c61224056431b80e201f403c80750e661a9435f82630052031401c80510636042a36ec6dd109e21a236ec863021a1a5e0ad87028cbf0cc422483dd82b605fa1ccc3310916015443d86d9089210fc1de815b0daa05fc1ee433180aa1b7400f8055047601b4221840f082e0864127833101da03d422086f10cbe1d4a198c01f00aa110c20784170432093c12b848b05d221ec220872b10e21b1407386f107322024198439989161cac1de85ad05d2010443d818f0892111c200875100fa0fbc1cc469382ea1aea2d6c01f0b5a1c62344c44101da03d437587250cbf220442945ad8916007c43d8715077a112421f815b02fe1c041eec1750b7508ee2218417081e210410c825482df1c7c1ce876080ab015404d848b10f6063c00f8449088e1104437865f04760e541ee871f111e1c74176851702de0f6c2d682cf080116b622184410cce188c0b480c90a0f211c0db416f803e21ec28b848b0a0e05ba28bc07d00ea1c8416886bc82df122c00f843f08821c74176888f10f6063c22484470a2e06dc253845d02de16b4331885d05a2100228bc1750e02056c38c4507887e0fbc39082d110ba1af40bb85ba87bb122c00f809b00aa08ec1ca865f10de0f72206c1750e1a056c3a743dd89160e74088802510f6063c2218761081a0f740b684a10946117422f84a70936212c0fd824f04ae06d40d983ef00ea1d8c16886c887bb122c1ce887b088611041ee83db0a2e0b4442e86c90b5e168c03a85068a2f21ec22484470886110420087630cce188c03e85078192218a206c48b073a21ec0c78449088e110c0ba81770e161b240ae82d108021d8c43682e307de0e640b48622873304440128443088210fc331861d103a032422e8061094e12040dd846304ae1274127839783f6212a11dc09b00aa007c245823b072b1bac1ce86f48477122c32f8055003e0e5c11d4343888201f4404872084771c741cc83950d260ef43448343047505be23e84a102da05bc08780c90e0201840ae80790d450e5e245865f077a01541cd8397073a1a241a186970477103411d8810881b103422285170a0d207623e84a100c203240b84689888210fc3324683903a0e2a32fc0550916007c38a839d0e5d020e041804c85af05b424d82a38a2a128a044c8790939015600f8415081e0e840448055087e21440b4868480ab0154044803f003e223c20784150742026c245887b031e112422382a30dd6044444484990936117422f84a7094605b41de86f705a2100437c807d07de1a0a151c44901120a8c0bf803f003e103c20a83a1091621ec223844105ae100434483ef10a21c843b1811105da057443688630192198216bc44901120a8c0bf811d0252015401f801f111e103c20a83a10916)) (q (ReplayFast.packedGroup 6 0x128c246887d055221ec3bc81a1112721ac1464779804210fc448828d05260a6c1c983eb0ef1224617982fb0eed21ee010887a90ab21f44478854910f110439782df110d223e220888585ee218621f820090ab21f4220885510c20b8c174888190121daa430c8550336218243dc299051921e6404876290e3022c037485590fa215439c486b85361de242ac43f05f62154434c1a5073d215642a886310c21cbc172873090c706340cb871690c303bc01e802100c2120428484cd0e5e1196010873104e61194146485585f6211e21f84888da7024c0ff81128d131dec344819505da00f40108111073a160a368c6d3007a03bc11c86d08da701cc03d86d28da31dec0ca843f08821d9c176802100c211f42898475108e1d1c311877505a20bc402386d08c47111c224844305fe0fbc2008622908f211c3bd876705da0654010806109021424266814d0ef61d9c176802110d61c92423c4410ece0a641678774908b0e84421c39d0c2d1a263928689003d011e0bb804687bf0fbc1ef88398042110421f82990e060f6c18782c5051a09c416040478d3a011a41bc75704a209843a648338886207e38d881f04a11b7e0fd8254811f110421f82f1011e1b7c161482982c21d52413c255041e0cd240fc2610e311d7e245875e808f006c0234687873a1a1a40ec021109520560dd882910951db616e802104e61db2406c0210edb0a6414747539096126443987118a260e4c25386e907c91c360b980508e170e4c384c3f707c51c1e03c80730d811c1626d830e8e07008414c82908e03002414646e987da06ea36fc01100dd06e617a843f03711b760ba805a8daf020403746d58726160a1fdc43f07ce1cfc1fd87628da71b4416887748d8b08e406846bb847210fc22183bd0c3d135626a872d032a1d7a34ec2c5057d1a5e00680ad0dfd0abe1de82ae89ab064c26a4693869e1432344c8650ea50aa60c982390012002c06882a902e11a1e01088928cbf119c14844d189a21da417287708c8b13740c6872c8c3b0184304c845037517c617587568bd317a40cc819b0e3517a639381970ebd16b61ce88888b072154099447b887e11ea09ac135105206ea2a5c111047205cc0b544c18882110c26082450c21145e22086288a1b103c19a44dd8326062439e44d583361ce21cfc39f07d50bbe1778842898311042f844b78e7a07fc36d44ad8886067c12a44a189ce129224dc6ff04721ce2244c1a108f70fe41f344778e5208e439e4471847205aa236c44308c3067c128445d807e05aa21cc4a509ce11ea21bc2650ddd0f760d984c085af10dc134c4450a16146c28c424787f60f9a112c833096d06ce287850c82db026c378415583ae07ca006c84f001904be17d833481b70594355400d801a1bcc09780db027b095c134881081b7036c00686f3025e11840aa86ef031a111c224813d04de1bb4437824702fe1bac0ac81110d3e05b403c84a1104e06ca09ec43f08860892097c12f02aa1bbc00686f3031a036c0fd813d05ae1baa1cdc3ef0c390b5e01286ed10de044416b884a825f055406d8247025e1baa123c44908c205fc0a186f0844b09a4304412f82aa0034223812f044a09bc0aa80db089210fc1ee85ba844b2044006839b00561bac0aa86ef0de6036c20b840f04d20854112824700e201e403e810b0d3e1be418c8814848f09a40fd8025031a10fc22e82470872127c24c84e70a26121425381b707da11b42a5806088db10fc16d806f07ce023437f82e30df110e6012843888bb00940d984ab0a12127421cc84b0dd90e6e37586f3082e103c21f84430da6086c0ff82690bd100360aa80db08721bbc00686eb0316016c42e805508c61174280808100de0be417a86f70df2010403e839b0dd910e62318417081e026c21c88410432003439d415581b605520bdc2610de105560aa8463087e110c2dd81c504a105564088417081e05543798461038a09a40b0817a88c310fc2dd4269887e09a4122862e84d310fc301415582c2055210bc25908da12da0aac09b087e05540e285ba82ab10fc3178417081e085c408843f0e96091430140db9022105c20780db02aa09a404d8439066208640a684610e5205e40a3870483e310840f842698de2055606d84631081036e0aa80db04d21bca0aac0db08e207ec21c872d02aa05e407386c682ab1d2c38481550e7a039c36381770e5910e6221843888e307ec06d84430de610e6231825481b7036c21c86ed01361b640ff88670e2910e606d82430dda09a604d8470846f0fbc346417b829a085206dc0db02f6056c378417b8dd205d437781610de1036e11b8243087e1224122862f01b610e413480e702f61b040bc87048873039c36281790e0d036e2238477023a110421f8443046208a4117868f0bc2160c20e80db03e203fc25a866f098e144421c44898136090c238447782ae09ba238c417081e10fc301821702a2086a231c1a7033e0152230c0e70d810cc604d8417081e110c0d58055034e210412a821901ce051c0bd41bd887e069c17a81b987ee0f9a056c6ed077a1bda048c80d0d3d016e0d5844300aa069c12a8331001a06ac02a81a70a02105c207844303f608641288257013621bc087888f012201c402d807500fa02b40da82f905ea0bec39086cd0df21dd43b58763109601441398341093e0b1427384d50555) (ReplayFast.packedGroup 6 0xbec17b80c90cbe1d8406684890555197e01e80ef004201842408509099a11fc28a848d0192197c11c86878e02034232fc03d01de1a1c39c4623847218421fcc02100c211f4289846f006e000c2c14005800a0fe43ab454b855e1cb21fcc00505fb0324148c441088605be30882390e5d03360cb8067007a0b1416386c90e5e152c0284005807a008416f8299000a211c2f4816f0eba03c4066416f800a211c2f4829905be00f401080ef019b01842408509099a00d6146829104e209cc391816f0ee1001614c82df007a0084002875d0e3603c401a875f0bd20e7432f403580da0b7c01e8021087e0be43ac80350eda0e4c1fc83e4806b1334284848100c20644396400585be0bfc01e802101de188c2f482fd00c2120428484cd08fe1454246847d0a26136c23780ef00ce0a6416f80c9007a0084220843f051a09c40028009058200d406682c5016a037c186835b020d188e17c80ef05320b7c01e8021036a01840c981970e2906d6010847f09021454284848d099a0a340b8c0ef019200f4004827301a208e439840c990fa05c4064807900f60ae413286d4826f110440440c9826e06d418e8623003e0322311c265019106d60da80c904ca0152064c0c902e21d5a0dac0c9026e211c0da873f046f062c38e41b582e204dc42380c90eae04d6010843f0886069c128825507ce0fac12b81fb07da0e4c39f81350e390326064823702e221f40da80550573110415c4619887e061c1f383f70e42062c3a141b5819204dc0da440d80c211f424085130a1211bc266840d051906d60b8887d088206d40d382b990121d6a064c237088221f409b835906b605c401e802105be0a6415c86190ebe007c396873d032a0fbc18984df0976121c03080c90c4518660d286ba85730a6416f8237088221f409b835906b605c401e802110661d7c0c78619019201843b982b88c33103c20a83a10c3120ce14c82df00421aec0c381a70e5a1c6c08884c9051a09c413987230eb1132621f84c9099e144c27384db093e0c4c09983ed07260f8a11bc14d046d207e10782549023103c221872d04aa083c19946bb85be10fc1f383eb07da0e4c35d423782e221f411b880f88822024132875a8c3f0bb4010861f04e209cc391816f08be0a42391c441087e0b0a280c50100dd187e1768021051a0a4c14d839d0e4508de0b88137108e1d7c11b839d04ca1c6a11bc021026e21f4220835906b605c4423875f0532187c15c82ed081e10541d0803d046e214235dc291101e0c4a15cc2ed088210fc23e84810a26142426d84cd061a0a3414882c504e20ae40b7461f853205c409b88470ebe0bb4220887d06b20d6c01e802104e60a3426484cd0a26142426d8481061a0a9c4088237819201840c38199106504de0b8887d05f604dc3ab805500da110c0b88837026f05c443e82fb05e604dc3ad805500da110c0b8887d05e604dc3ad825104c21d4209bc17110fa0bec3af82f705e6111c224843f0d7604dc200861f003e1d6439e83bd046d187e43e82fb05e6111c2248137080205c43af86bb032a0a6417b82db007a031c0108415081e10fc22183a1103e0ef43b980610192187a40fc0210e8205bc44647738902142426686178532008430b4137829a04da36fc0610902142426682990c2f09cc146413782e221f435d82f700da110c09b86170eb20944130874e8c2f21f417d840f082a0e840b8875f00da10fc22183bd0c2e0e7440f413782e221f417d875f0d76065417b82db00da00f40108443019201842408509099a12744198111073a1db409b86df0eb11aee43e82fb02e21aec3b9801f0e591dce43e82fb05e6111c22486bb08020a640b8875f018e105420783a1005d1866428839d0c461c5a0c7c18f03321c5a017c021005e1ca438a839d0c311aee0b882650e5905c643e844102e201ec35d88788da70bcc3b146bb90fa05c4039807b0ee601e436a888b047201c4220843f0da6211435d82d5057d2116016819d00dd1b4e43e82f70da51dce22088090d991aee220884710121dac3bb83bd0d751b5622088090e851b4e0b8807b00f221f417982fb11221dac3a1873304720ef40a686bb882a103c21f8443108a1c820b8c44110fa22140b84275888221820b8c87d02e209d43b0887d02e209d416e860f888221e213ac44105ca0b7c440417190aa09d40b886bb0ec105c613a887d05521da418e81710ec10c7621f886882e3110443e82a906b20d6c42a8193007a03bc010806108fe1454251847d0a26136c11c843f08861c740888171054e1da434c83e307da0c443b1831d0c1d1a6601086d489c303bc01e86d285530bec3b4427590aa064c01e80ef004201842408509099a21f41a782a90d761a6422f828d04ea1382244c021081b001401b42a990fa10fc20682a90ee20bec43442a990aa064c01e80ef004201842408509099a11fc28a84a3091a0aa444a81a5112510362448855032600f4077802100c211fc28a84a304721dcc38f8741022210340b5477390aa064c01e80ef004201842408509099a11fc28a84a3091a090c43e843f055221ec448877903520a34149829b07260f8c1fb8772912b21540c9803d01de008403084810a12133423f85150946123443e82a910f61de2244c87d087e22543b882fb0911225642a8193007a03bc010806109021424266847f0a2a))) (q (q (ReplayFast.packedGroup 6 0xe840da80cd0e2d002617f8005088e112401784010192090c00480ef036a1d7a004c02f09aa0324002824300120a6401e8021088210fc030847d08fe144c28a84db09a6063c3af872d07de0abc187869d0eb1063e01784d5007a0084030847f0a2a123423e851308de032400282ff088e112420082430532063c11c82a8831f11040c741b587de06d2017c00905320324220843f005e069c1f383eb074a18e2017c009063a110401780ef0c3e0d641ad8832805f0a64002803d004200bc26e840c835700f4010800509ba01842408509099a11fc28a848d019211dc343402f800a00bc0d5886303161c6a0d5c02f00120a64087c03d004201842408509093a11fc28a848d08fa144c253846f019210fc38a872d07f200dc1c9800100060f8c068813107da09140dd402f800a1ca2004c2ff000a03242208447089210fc0178009003e1004121810f01de187c3af872d05ee0fbc3ac83bd0cc5043e0648005005e002400f82ff088e1124200824309aa0a6401e80210882018423e847f0a261454237848d03560aa411c810f0ebd0aa6064803d00421aea121c441088611dc30841ab85fe111c224840108821ca40c7c739021f0fbc3334009805e01b422182fb0012187c40f887480130bec017806d081e110c4138008805f0a6417f80050192111c224810f0802063c01780ef0ebe06d41f781ab0e7906d622086668357008438b81b5073a21ca017c005021e0154087802f053200140c780c9035604bc38d41ab807a0084030847f0a2a123423e851308de032406383f9006e0e74000875f093603420c8c12f0e79063e2f4818f091500be00280c705fe0a64087840f082a0e842238449080200bc39c410f80da0a640028021087e110c17d810f00be03c430f87250e8e094412a825703f61d4c39b410f800a06ac121810f03221c5a121c1ab00da110c004825503f60be401e802100c21204284849d0486207438f4243807a008436f41ab888601b4004825104ae0a64002803d035506d6036844304aa07ec44187168357008421f87290e2a062c03083f90e2211f2004c29900120be4033806d0532001401e8021087e1374030847d0912144c1c984db07ca0fb418781b5058a1d6439e82c70a0e1c34363400985f2001401e80210e521cb40c681b500c100160d58005033a002416d816f04860fec177860f0ecd090e0b782db033a0b94121808f048e1342121c2750ed505be16d82df05ba09d43b0400982de00240778265101e187a004c2650012032439781958eae04be22084430c4500d617a8762801305bc002819d007a110c004824304aa21940fd812f006a122c156809310220654089412f801200140ce844304aa083c0b780c9007a0084097848b0d260bf417982f70e661dac0ca82a8855b0024002819d08860954107816f019200f401086e30db2023c0ca86e10553018415782ad08fd04be207812e801305bc002819d019200f401084cb08f61354030847f0902145428484d3099a1b1415480090a9609d4232845f04e60abc3bc42a9807a0084002819d099611ec26a82a8899705bc01e802109961a2426a80610cc21d6c179875c8cc311fc28a84d302de1a24064803d0cc2152c17982f711220abc3b5468985f60bd43ba44cb82de032434484d509951b16396875b0ebe023c15787588d13110422182f50cbf1d6c31187328013120428484cd08fe145424680c9007a008413a828d08ca0024362454b819200f43bd87370da20abc3b7416f82de00140ce802d10e105be132816e855f09cc15742fd8d121cda0b7c16f0eae0bf40b7c00502de03bc32f416f82de1354064803d00420184265847f0a2a134c369875d0ebe0bdc3ac82730a951b4e0b784d5007a0084030847f0a2a123423e851308de132c14c80c90cc208e435dc0d1000200da330c73705ee11962408509099a119232fc1490e95132e01e80210553018424184fb09ca0aa20b7c0c90882110c17d861f099605bc3ab461f81de03c43ae44cb807a008430f80610996197c0c9874a8cbf132c395461f89960be414c81b50e95132e0a480048913120428484cd08fe1454246876d101a05c43ac4035848e1d42002c265000a00d43ad80c90912091c3ab875f0c2e1c6a123c43f0342091a244c005006a1d6c38d80c90882105420782f50eae0e84066875e806b0014064803505b61224423860f08820bb426882cf0eed122624482ef0ef60bb4148448985b6211a01ac87d000a1224077803d0042211c2f480610902142426680350c3e183a01ac0210ed221ac01a44898192110420a840f05e60bec44886d309961c82154c0c906a103361ce8660800b0aa4066871b000a032424488470ebe1d5c30bc441082a103c265c39d07421982244c0c9007a0bec17b87570ebe1d641ce82730eda152c15fc4cb055b145426940cd819a0aa616d82df05c6211c3b440cd800a033442385e90882211c01e80ef004201842408509099a0aa423f851509a611f428984db08de0d641ad843f0ed21d9414e830d058a0ab415f8760855b032401e8489055e1cba154c021053200d2066c0ef000a00f401082fb05ee17a403084810a121334066871d0c2e1c7a066c03d01de0084030847f0a2a134c25182f70192197c14c82a90ec2033415683bd0e5d197e01e80ef0042018423f851509a6128c23e851308de) (ReplayFast.packedGroup 6 0x1401080cc81db0014010809b019b1bbc43786ff00f20bb4030847d09021214289850909ce136c26684fd04ea001437f82ed0dde01e417883df0df1032617c831c8107223c04140598882001422180c9001210fc220840f08860164056c09b011f037400a82c305ee0cd202cc08904ea001417882f700b21be2044c2f904e9002607680cd109e0022006c0e70e0d002600480050dee0c7413982e5001e0014377818d00f21bac3768111001a1bec220835906b60014010829b051a132440486f8801b001437586ed02220b94020818d00f200340108441087e110c04180610b0611f41c9851307c6129c26d83ed07ee06dc37c816905320c3c153861080a3137432287288013003c17d80ad000a0bec04182f500120b6c01086ef0dee1be437a818d00821b7a007c0050882110c007802f909a1bca007c02f088210fc0288089033a003c10080ce8113033401785e900a200140108441087e03c4161801504e220fc37f86eb072a0bb414984cf09ce127c002802111121bb2007c4410886003a028c08900a2001400682f311220bdc3b583bd0e650146207808900da0014078808f00a103c601780ed8882110c42680cf800a1a5a044c0cd005e213c04440ad81361432044c07b05b6001400680210dfe066c43780ad05ee020c030847d0902144c28484db099a20e202cc0050dfe1bac1ce840f082a0e840cd807b05b60084041854500c2120428484cd0e0500be0178005109e1bca017c8470112001420782fb019a00bc028c0510df100be00282fb05f2103c01786f700a3026c19a402f8882110c426800505f6020c16d8067011200240d0843f0dda064c02c802f058a0b1c1c986b907ca0724028400f81ba003c43840cd800a110422180c9909a1bd2049c85908dd022617a8246810703cc07b86e501361bf202cc0410532008421f802f00c20e4c23e83e50a260fb4382402f80420104233876c800b0014038807900f600bc02c874300aa069c17a88410a010166132802f800a01e406480830322053404180c9000a01cc03d802f00b20224363875f05a21d641de8092817f097426284c70a0a08f2049c71b0ebe110420a840f087e0e843ab839d0cb90226064812f0107001403c87290e5a053438a802f0e72032430b829080b31104221865e805f001403c8071019211042238443005e0bd412387290e7a08e429b806f034a1c5c02c80470bce09bc25b822f1079016601782f5048e001403c87290e7a08e422180c9088201c429b806f034a1c5c02b8059007a008420b840f03f6086c10a884b044202fc044849e805f0014004c07b00f21d0c0b08750800b0014004802f00a900d60108814805f00bc004843f05b6069c1cc4009805e002401a85f1010500d609a80348113139c082849101be033a041c2b90eb9011e2608516806b00bc39782eb110e1cda017c005006a015401a802f001210fc22181a704aa011c0c4808301120bd41f5813f087e00d40d380090886095401780470312020c04482f507ce0fb41288257007a008409b872501e21872044c1fb007a1c8410786e3012603b40894083805e011c0c480350886069c12a81fb04a2095c004803d004210fc425849f0932139c2898485094e01840dd80f107da1a241f34047806a00240de8732806b03240418195010600d40048089007a008401780050c8a018423f851509a611f428984750192110421f80cd0eb61d7c157875905a20bc402386c6819b04d4041c72f00121ccc3968035011200f4010802f000a1914030848309f6139423f851509a60324220880906a2152a01ac009011200f4010802f000a00d4322806108fe1454251848d087e0694066810f01061d6a087c1a50012032401e823901a2033c00380df02d605cc0bb81b90d9a0c74033804c819b069421f873301070bd41cf4035806a020c09a875681071cbc01ac009011200f401080350bd201842408509093a020c06682390e3616b43af40cd81921104221861081071c540648035081e10541d08441019a1ce201ac0090112001401e843f010600d408784dd026204d438d81110d321c2209ac0c9025d04c60048089007a0084002810f09ba01842408509093a11f428984a7010600d401780c9087e1c843ad811110961a640fd83e309821ba2087c0090112020c397408981de0ae430f40838112043c00284dd005e032401e802100c211fc28a848d094604c438d823901a2033c00380df02d605cc0bb80830d7904c62408509093a0bd4010843f0e162222087c00509ba00bc00480c90882105c207844708861c843ad811101de08e409881750e1e056c10a826f0982181a044c02f00120014064803d0042110421f808905ea186439680ef00c2043c23f82950a2a123426983f7059e05c41f3873100ca0aac162832681130024399402f800a00bc02a802f001200140de8742805f001439f80050e7a03bc39481ab05361d12004c16f01120bfc0028447089200bc2008009019204d2098c03d004201842408509093a0324424813103f6130209ac1b50ed1022600280090e7d00be0048443005e069c12a8089040a1d32044c0050e7e022411b81348113110c0d3825503f600f401082fb0e3a1d9c0c580f100c20224397402f80121d5c06484410886188c397800985fe00140648441082a103c2238449005e1004004801f0916)) (q (ReplayFast.packedGroup 6 0x9c439403f807e11c201bc19709c10086010803680670084019403d807a032a022c027051d00ee01d80448283009c146413d804e0a4a020c041055504de18382c8826b10840f94133884207d2098c41d087504be20f838c8227107c1c4410f883e0e2a07dc50f09e103de26384c481eb131c25a40f3898e1252078c4ed09c503b627684d881cf13b424940dd8a0613e206dc50309ad034628184f2819f139c24b40cd8a461112064c5210889031628f8444817b10840aa40b3885210f2056c43f0785026e0168140812311041a5408f887e0f12044c4410699020e220834880fb00ac0594039805200e203cc43f078101de221823e805f0a940174005800a1ad2030c0050d4d017e00286a480bb00143504059800a1a6a02bc02b017220f2028c383003101361ec817e808f1164190402f84ca00264278008804b00140bb86a4801f00143544009800a0024007869f029e1bc2007c009000a00940048153008e08e40178009000a0144007804d02861aa2026c0050d4e110422484430d4205fc026400f800a003c0484051800a1a9c3578441088e112435b805f1012100403b404790ce0022017c009029600140a486a8804b1aac0a7874a80130024378800502ca1a7a004c0090e96003600280da801300f40068005088203bc431800910fa202401786af0e3e1d043b8876b004a0b8c03e83ef00c211f428984a709b6011c02b80850052042c1ad8078808f098c3a0402f801200342238449088221f44048401069e218c077803d082e103c023805d05d201440418215005e022409e87190d2a1d44153802500fa0fbc02c844508fa1464289851b09b613a4188830f06c20a5c3a640898c620fbc3a84083801a002443e84411012011c02e805105d2111c224840110c603bc01e800501061a8c1a187210052021406283ef02160d6c01c82950626137c25d84870a9e0162041c03d01de0034431800910fa01740288165004a0ba4220880910da01842408509099a001422088090d62009417486ad04e60e7414782970d650146028873a80bb01743aa407980720a541894047888e1104404886301de00f412b826f008e0ba40288165000a1a8c43686b1004a01841f7860880ef001421f84430d4a1ac411c83bd0735011e12b84411012001435b87490eee056416e807d0e26011c0ba873880bf00143528091025d017600281650d6d014600281650d4d01360ba859c808f1c9c0128848803f00940994009801a00142208449003e1abc3988239008e002417d8359009a05fc0ac874e8013001435782390e3e00943a0886301de00f43b780090a2a11fc028876b053e015e062874e80a301f41708060801300f424684a3001205cc37340478e621d04224844303021b2c0bb85a2803f21fc00684410892007c0238715047221f417d835900a201340bf81590e31014638b87150e421124221818105b21af416381770b35011e006801f10c603bc01e84410892009443e82fb06b2011c0288239022201340b9817f00ae05ac0ac84a509ce12143a8805985ba07f2026c0850052013407d82a10071015e224817f02b21cea028c86301de00f439487330e6a01f4028404785f611041ac835b004a218c224843f0886060416c80570472011c3a186cd02ee167c2ce82a70b35011e01280ef007a0b7402c86c10d9e01f403084810a12011c364405985ba08e40428025005203bc01e844300ee0b1c03084e10b3611f40bb85130db6136c05e830d052a00e202bc86301de00f439486bf0e661cd403a805185ba0184240872f0a12011e139829710ad00be20b840f088e08541378046803f218c077803d000a1a8c35886a50d4e009403e82dd04720444030847f0a2a128c0b5817302ee1b9c34d400d801a007c0178696806b070c037402f82c6001420a840f087e110c35186ab0d5e1adc11c83bd0742210c356401f908e0bec43e400d800a1a940af872a801305ac003811101a21c7c1a08724800b00241328083001200bc02880e710ba01e4002800900a2007c01781a3005a214c221825104aa03f403782fb041e003436d80f50e8d00be00480050886068c12a820f001a21dc00780ce800b0024220843f08860164002809b01ba0054161806d0475001600286ed005e001437786eb00b2002402a800d00ae017c004843f0886069c17c825104aa0f9c12b81fb07da00d202cc05d005e002402c805480bb00bc00286eb0dde001437b800d00ae017c004843f0886033c37681a704a2095412b81fb006a01741f6849f07ce0f9427382f50726133c37c876d0de90036004800d01120144064801e8113003401780838012022402a40798662016a006c84f001901461328008801b002400684430346095410280050de100360048417081e014403c809b001a11b42568261043101e603c8009000a10da028c00900a2061c041809b0475020e2218009030e094400286eb031605ec37740598012026c0d3823a80a300240288463013608ec0044051800a1bdc375805105ce0b7437e81370df1014600286f700820024010844300c2120406786ed0a12069c24e839704a900be0048005082e103c221819f04a20954130816d04310026002844108860024017400f85f60c72004c00f000a002402c80510192020c21f8441000a103c221808f015a1bd2047c43f0882103c22180ed011e) (ReplayFast.packedGroup 6 0x35404481ab05ee0a240a1c2770579036e1218289064a108406d81b30cd21a3c143814305e1036e1218289069e108432885b30cb619bc1538525018a0334203840b01b603d40de82cb02f207c2192c28308520284135882106b109ae22181e906f6106a121c24303660c941358668864b10841438289018a036c192826b05e3196432682a705e106ce210851d03660a1c098833b066e02942ba407f867201fa198c33b066e02942b842438842110c337865b05120a1c328863f018a147415380db03660b241828673068219d4052857b067a090c3ff83310be90d061e7820086630dd418c432b884e04f20fec30703f90ca60d783f0864f108412fc4bf04bd0c96135868e833b10940ce41fb880a07ea185c11f061617ca079c42101e50c66221831882b3047c0ac431d8842206a17ac41f05e90b0613b82c08633078c1624313900210d2188c2770515090e09e84250cd904ce216841a81cf04cc12140e181ce0382187c44303c610ac20d407784a601da12dc25b05710c3607a830c803f04fc00f430d880a07c2185c1d508420562180c50b095e07c420488028523073c1374133852204ca17fc42f0431011602287fe85af107c16b42eb823e0baa071c04301c50bf608f813285eb0dcc138401f885e007a179c04f03010bc618182c885df04a40bf42eb86e61a0a022c1d500890ba6091801885cf028400c42e3866e0cec2b742e1812e0b7e13b801885bb107420f85d885b7001429c426588420992008c8310a3a142c4168011105d0b3e20381bc855303cc071428f86e209c2135c429065909762588132831b20c428587ff0b8900060c68000821b0074086424783ba01da11cc4510165000e1ce8002803f078c10a40038006007a101c41b029607d61c08018832f115401f4177812a080c0cb413587c601b41f24121854200e2061c42506e20b3c41740af885a0eea03fc83506c901a60d7825e80c705a40ec402b8056104202fc41306690016002834f048d010614c87ee806f0a743f44029823e04cc148812e801710c40574005800a091c01b829506d21134005838f005100fe1e9844c806f00ac41d402d884e09741474029807e06241dd40278dba017a008c4050269001629f835b006e06240088027052a00140358063005200b43d44027866e0ce429480a703fe14c4218853506c6009c14740378022010414d803703121542020c18900820cdc19c8529014e07fc2988431084214d4258828e8083004414a800500d6018c03f87fa807f10b40ff402d865205dc0164037865604c2016c3ff08990046014802d00221e5414e87ea802300dc14e830306120a5401f80b5000a06240318011021609ac034844d00820a2a034c44d07aa0f3c29e404187a208e42a6854106e60b3c098403f818614aa01bc189006e0cdc19c80c30a5100de01680290f4500b6184802d052e06242a681310a1611a42a6402d86060c0414b82990552115c1fa81f5006e00fc01680290f1100fe19f8029007e0d1c3d680410f4d00fe034802b00521ebc19a839d086210b4129803f0a6501061398121057e010201bc30b06020a5c14c82a908ae01a4016802b00521dfc3c481ff0f0610c401b82530f3907d60358359005200b43c587af073a00ac0fa803f066a10c4216853283eb01a401581f504a50aee139804085530a54005844d000b01ac014844106b20012022c50b095e07c2005c01107a20e3c14540038016000c022423987a20f2c2a3423787ae11320ffc02b066506260158429066505de0358063055101fe0b68328807f00ac014878103fe1e7a013c82d09d5007e013801e807b01fc01c403b85aa001e13b82ba800308e40bb803b007a000400381888077124424784a108f200fc001803a8313062411b42b18562020a16cc36d048e0c62168c04b07b20b62167c50b09de044a166c44308990b16218841a858710ac113843c85730dcc08942af8086031406d82cc855b10c41964137828604da155c373021e07ee0fd84f685530ff4194429f883a0a4e418850b026104f621a813d0a150a4606884b2851f075409a428d885a0cca13ac37302d20a9c1df4271818a0344089426d884e06e212ec0f504b909960eb881a84c720c427f419d883a0672130c42908a610f212ec511105d02be0578332827b1084418412185d209cc1ce813c821b0434090425b900220ba123c02b065d090e1b9810e847f09a43ff423b835e201a0d2c1a50ffd08de0bb803b08721172117c065021504460bb811108b9086e1bf842f0835084e12481e300ed035e04b80d6841f0f1c226420588821132100c44f089907f6062846b07e507ee07a81f083eb10c419a41f388b20db20e8c455089906f606280dd077d06e620e82d6836f100c08941b586f60de400c41ab81aa02420d2c3dd04b503ce07980cc833b09a421a419b838a09ba049c373077d01160228093004101e61be807881070d5c0414197817601f20cac3530105064e04b80e501ad01461c2805083230e1c20d418f833e07420c3c26d089905ee0ed81f880670f2c047401b80e6006c019417584a2094c0f1824082e30f44226416f8426082c20d416d87fe0ff4226416b802e0a2a0afc1250031056625881f082ab20640964153812a01f20a7c3cb089902360468106829709e420d4149811a0c920a1c0ed0191032e2188214804f)))) (q (q (q (ReplayFast.packedGroup 6 0x1402241e9800a07a20afc00502bd07c600281f085c300141704341800a21c2198c0050dad01be002806e8033001400c427387b2012c0c1425384e601460028050813b027406ac00501a901a6034825306510cae1e6844c864f20ac1dd4073833201ca16dc3d51015096e22b81708313083c0154005800a06242a183ab0a75062612d85510772096c0c482da85cb107c14742cb828e0b2a04cc09909790afe21883328577110420d4141879a0e14056407380e6000a068c0d1057e0502008c41d002106de0f48019070a0b12088c809065d01660c98058813f027c00c40ef83160442000c0ef0001034617282ba804b2174012408181d6020203cc3c700f1031620e80c51062034428581b7105d0bbe00a80b282ef0bec1f3410b87ae071417740bb8d161a441ed868e80fb032c03e408b8116042a04ac333012a05e204dc1670346026a00ac28b002a09e413b833301760c6c03e817700120b12192c35f015504160328104859b116416640d9812e0362040c081009d0be622a820e8077023c0c182f900750c7e2078046841f10fc1074317802a02aa18ac44b04dd0c4e221830b88c60942184c3cd011d0b5616a82c0860304d41f482f9011d0bc614c82f0819f033c23942f782960062178c07b004107261e981c905b90916316861b048a1802176c5fd0c56091430a42eb818615e210bc1af042d0ae618982b885bb049c0bf42d9810a00e2165c3a107750af61aa82d881af035c04440fb823e03ea0d0c2fb034105a62c885c702d217720d3c2fb034d05ee10f817a80f30f8403c400385da000a10bc1d9048a085a0d3c1a707cd004e00980aa8567026405542ab84f20a2a149c0150515005e00b801503da052a148c44b02fd09ee1e9817e81f709ec20180fa84f70c0441742738122022413d82bc843b08740bd4267902e0cb20a0c2e504e6050212fc2670899096e21281b88397108416e41c18396070403741a1834221c2101c0b1066501d60588218800301d400040618276046a02ec85f0011016e101863280b30d4c048402580c2009402c402780c20024013805c804b009402d424b86b20ab211fc317080108f615e832c8463069c1f541f583ea16fa101c625048a18120ffc2bd011107f621781e9083507ee032825083eb1a3c0b4862483d7077c0f0801883d307940f380188133026420d406780ce042a0d9c1b3105d074e125806e82af055c0fc41ab846208e207bc0f700d10636052856482f301f4199413d80ae0cca087c13b043103560af81f88193089c11c407f828e0862022c31f062a01ba015c045005619ac0648213015200ac0fe8045014a01fc19d856704d6158203fc02b008a07f4054807f0bb503260fe80450056029405480c9067615fa064c62b0bb6097c09e867f084a0e9c33d407f865617f2035c26b0bf5011602280c903ba01ac2ea85b103c60c2a035c045019207ac0f481d303fa06ac052806b02b214b42ab8019067a09f42d3406b819206ac05281fd008a07740f4855f00d60cf413e85ca808b03240f581e900fe035402280a5021e0cc419d827d0a4e07c2087c5490b02006419c827d0c91011606480d503fa043c0f185bb023e0114301410f8192077406a81fd03c608f42e040d58192078c0e981fd01aa043a0acc11f0555035606a8599084e096a087c1fd019207740f581e90826043c0fe80c903c6077420f818c821f029419b833b03fe156c13e801881ab107c0ac40c9819216cc01480d481f707ec08740f1885a080a076c37f03e9035606480a90bad03260fe81ab0676032401480a50ab103260fe80a903560cec06a80c90bc10356052855481930dcc0fe81ab06760cdc06a80a9083e02942ad80c9050a03b4078851d0aba03ec0bc810e835706ac0fe423d883e08fa11dc2210403115c14840d5848203540548201005216ba100c24101aa174a0fec07f00561a0403f85bf00fe1a3c03f82cf083e0bac2f241ab883e0a4a03fc1ab00fe00ac33541ab85ea01fc3374143883e08ea03fc07f026f08c4130407f805601fc09b862b0152194c2ed8421028619fc1d98643059602942bf41438bb6108441884ff047a16d209bc13705ea0ed4346413780fe050c05481ab0402107c0fe85ab026e16ea0fec41f035e0acc0fe86548567107c175841f026e1742100c143015208042d741ab883e189c314862f026f0a9c09b407f8056110c0d5807f0cfe02a403f802b0c56097e2da85db035e0c9a03fc443035601fc20f85bd0d1a02a417585e280ff029403f42018402174a03fc41f04be156403f82850b51097e12f82b2859f0394167425f883e097a159c62f0b4a107c05482eb0b91080620f82eb0cc906ae1e882008287035415981ab06ae050c04440b981720cca159c0d50112062415981f1048102fe0d780be80ff0c2403f42cf83ba0902129c46b0985091e129824685970c0c03f42c987b60ca215ec2f70579097e0d7825e847b0c1c11e426b83aa0c720bcc2a705920b2c1ae8179059e0d12121c057065d06ce21285de81b7109c2128600805700ac1418189085209ac121402b815206cc015406b8a5e090a015c0db050e00ac05285d700d6173419b83390ac501ae17885e480570a0c218831904d6090c035802a85e310740c6402b86b200aa121c1f10032034c12041f183d207ac00c41bd86f6046a06dc0db0367) (ReplayFast.packedGroup 6 0xf1c1bf834b087e1a2c032844d07ea05440b2816d01de0e4c1ce87f5053a1e6a032c01b003a0094116834b009e016c21f806480d3036c16b404f80360074012822d06960dfc115804f00d20cdc19e82ea80d300741bf801b087e0344032c01b003a093c001802502ca05b406b404f809e0bb42fe81a50c550076167801c809f0d1419e808c804309fc1a7401d8036009411580c680070094116800301861a4400d8025045a000c010801d02920f5c086404d8c9218d415386368043013c012822d0006030c01080bb00d201342df404f8036000c0618025045a18ca010c3a30039000e012822d00ca006c010824f004a05940a88161045a013c02d8633000604442df4003835e02fc12c87c70f1e1f64261807b053211ac001832880cb1a44027c2f50039008600e812b00360ddc0ee811b01460a0c00c401d804a08b408380c30d22006c012822d020e030c027805b049e04f405d8135025e0a540f7806502e6049c3e2863302c205440b287db0f961e840d8801d019e0082032c0c30281013e00d8025045a04f40838139009b049c0ee801b00ee090403281bf009a05f4074804e8273030c3488147083e030c347868b0b7e18cc13182c8820f04f4097801b004a08b40a7813902820f3409380a3020d0506348805b0d02050c2df410783ee0dd40288107028104e609e81fe8237046c09c8076829f0774097802502b60544051805102360dd20a4c0c30b7e189434886330c0a07d410b414781861a020a1c1430c6504f61d5812f804a08b41bf83ba82230f3416e410d82c20b72031c0c30b7e030c34786250c66018c3024107860204e408d41058d020a3c3454033870600ca012c0a9004903be0778297053a1e92077c7ab05361ff2070c26d0bf90366327810c804b029c01240d1833a091201bc3650fcd00960128037024a0dd201bc1f903be0dd4012c03702ba009201bc0370036031e0828246816f10fc0a74037816e006c05180d106ba015c063824f04720d84088834b07760be4061805b006e035e3fc879d05321fda068c27f03d5031e18880d6816f006c084409d883e1a0a046c57d05c615da00dc0a70035020e0d1825480670ad4019407f87b619ea039c2b70105006e039812506ea006a039c229043a009617781f88047036c417401b818202a41148023082e07e409382290036116401186e7004a008c114841702ad01c60a5828a8047008c10e84310452076c03f821d0862076c058881905ed008e00d81010046023400d8229047201041a54023803601cc1148057047204ac14683ba803708a4007822904c2006c12d807100460d6c1dd4071816e008e00d807108ae0f4410281cf07a2090c011823f06b101c6038801b064e104c0f08179013a0a041dd4071885a04f200dc22904c201c400d835b077602de0af821c80e308a4130807080e708a40fc8413027901c600d80710826028c053817880e3028c41580f10775006e1da81cf003500c621680ed0741006e0538457045209bc412801b043a076c1248193006202c41628253049500c6218807e8037115c114826f071a09541148823025608a4411811d08ae054c0ee8235020e01c44128149071a0cc41f68257069a051c092820f07d6090406c80a3018e0b8419f82f70846006c01b8345068e04bc07084f48037006c01880730ade15c415c857280631df43d487a70f460b1c068401b87220c1c0c581bb095612a40d682a301de02dc018801a816f02dc3dc403180621fbc17887ea81df1df4077878c800f001c0474133887e04ca183c7910fbe0a643ee410d8c9618d4183863c81b3077406c40b7853a0a643db4041806e0102039c10d06d602dc3df87b100e61f021b5c7b50fd601cc3f9410d8f9202dc3dd40418fd601043cc40cf819e0432056c301015902361fe836b01190e4e1c98787052e1e121c9c29b053a1f321c8c7890f9e0a643e8438d80ca041a04dc09b04dd0096012826e83d707ac06a4037806e1e5c14b8794806f0a6c01b438b85120c8a181c3030cad0d761c8835d03f10e26220823686bf06d40f482c4866b024413b808885eb0e8c0ffc0db0371030e06180a704da00442e2409183fe0242061c29f05ea09b42b4833d0bda0d8414385ff018617e217ac26d0ad60a7c136833d05ea0a1c2f742f584da0bd42fe42ef88260d7a0c4c443031108662098334807700ec056419988520bba001c1990005057e0ed842f043e04fc10c80b10436057a1c0c03902cd0dfe0538360813b08ac0f5809c86eb09f41a7436d814209f40f882e9048203a40be43658f7a02dc3c940d381a600621b1c427084a17da06cc0d904810d86216809486bf07840bc435d850607aa1adc12b02f50d5e1eb880a805f00bc3a742038862080a1a9c27d05cd08ee124823a866b083419a409f84fe027a0dbc43f036d0d461a982ac869f028c00c401f8492088400f434d83ba110c05180f082670df4099434b8c9a0d2613685ee84e3107c1384189807e06221a3c58f0aa60cec2c643458c820b8c31d41c7837e071c037409982b605f201ac1cd006900160028098836f00140db4343800a12f2174c00505d1027e002809e81db001407640f1800a03c217bc00505ed07f600281fc836b00140da4035800a00d20e0c0050381068600281a085bf001416f41d3800a074a173c00505cd07ae00281ea808b)) (q (ReplayFast.packedGroup 6 0x28400c80fd0012205c40982d1021605aa00dc00d002a03940048001021e02940508283015e05e2006c009014a0394060801d0142005400083ad0036047c00680c30c9a00840bc841304810086127805b0fce1e4c14e816d0fc9003608f800d049e049a006c051001a043a00ec0a50002103c04a4015814a00042148094802320641c2803a801b09dc184400987560ee400480c5024900261dc82870006000400e806b0bb10006004800b0002000c091835300ed00060058031002a0044000800d0776006e22b803e801b088416c800e800300240ad8431007a000401880090022002c0068443004a003a008c009002204fc00d401180220004078401b82b601d2008c00902ba056c007400980160084026827d0142006409d82ad08620ccc010804d04fa0104004801b005e032c0b080210012013401e8015006202a413e80410142006c01780d104f60a4402481350352033c008402f840e11841508166803702a4018801506da071c1aa801180220412004c03d00120084000804100620b1410e832506a6046415081c500e500260208021050a000401e8431082a11041608009065a006c088802f00a901061d58021808200c401083d90002112410d828a808300c4010801507a60eea010c2bf0062000401e843101620084020814b051609cc026c00300ed0106220804104ee099a020c00f06360022018c00100da0b141bc820306bd00560058001007a10c40018077002a111c20a8441016600c413f804b04ce0172018c2c10035005611380010862052c162800300ee028409b80b30032112c08b8119019605fc0c1819f012e05d2000c1e703ca078c0ed8417007a10c404f83210032017c02c800b04ee031c0c9808101820c5c0438199021a005406f819706660cb4020820d0416190c1dd8031034205f4000811d009e013202fc05f001608bc03780670662022c04c406f813e02cc02f806f07a60794005810906a6019c1eb803d01aa0f9c1dd81e7043200c206ac06f07ae079401e805f0016019c198834102fa027c059810906a60f4c0bb841908620b2a037c417013e113202fc417013e11340f381db001602ac0e281e501fa0d4c1e98417013e088406a822303ce1064218826f02de0824126806f00be035c1dd40d583ce105c043409f813e0da4156409f83d2112c0f281db082e04ac0c380eb013e0352075c44b082e04ac0c380eb030104ae005844b021203ac0458180807b04ac0f281e705be04ac20c8308804300f40108038825710fc162820300a100063e987e30fae1ecc00087c28023004414f85650676175a094c3db0bc5049e1a580f9020d0496172868a81db02f430940d781da035a082c1cb0209047e0018232800f0a24003403b879a00ea069c0d30481022604482d30669036606c85968237005c14541078fce1f8414d879281b303642fd410184fe006204fc09f062d03a60808106812f025c07480aa82230bec118410f83e20902086c3670659041e0948006819707a4065406d87ae10fc22083a3075a04a409a806d00120b540c2816302c2003a036c06d06250406094804b07ae060a07cc05b018a0bb2077c01903d2043a05fc101017d037620e80cd061a06e206cc11f01b1036e210825c81b3000c2e140d785f60e8206ac85b05e50346174817c80eb10c403a40cf857a01ba063c1e503ce0d4c055407583ce01d205fc00301fe01da056c0d90ce20c0c325409d887e0272053c43f0655028e0b5812c813b0df40fe407b86e2047c04e4071855e1622034c00302a901961e68064809f013c0dc406188ae0622013c457041d001e1d1800700f6009c17a8433075a116c038806100d208dc1c482c106160022034c2f5004e01ec0388061075a04d42188283011a08f4004805503f6063a030c1e305060b9c1bd8060800f0bd403d8007004e0d4416080a1050601a41af4007875a0bd41bb83c906a2001a049c00b00ed009e1d8802700f60bd414181e905ce05340de408d8406021e141835e804f01ec01383d701d60612013c07105ea03e42188283014207a40da835f05760b0401380fd007101ee17a800300ee002c17a4077840602aa039c22102cd01c61bb82f5050607a4046406d838a0152032c073038205fa010c0870309006e218841b0666081c004400d829620640c84003800600340ed801b085a087c09f821505fe0c4c10d80b101a90036001817b024a00840064025828a01ec01c400d815201b4221800d004a10c40ee8823024a0192036c00d00da00941ba812502f501b6006802503b601b41d780b3088e0aac162406d80da003401280a70036076c1ad83bb00ee0422036c00d004a10c40ed843f06b601c2003c0ad00da001a046c43f058901ee0fd821480ef10c402c83b7058201c4034c3130011019605182f680c709e41c3404f8806027200ec3630371003610f800380060eb400d8025003a0034116805b05da000c1d38068801b013c00d801d049e000c012806307a60032031c0650006013c22a801b003a093c012822d0c4a1a042df800d041e0f440fa80630d1e196425c80dd012609d415281950cd1003600681d080cb000c02782f90185013e00d8025045a007402780c300b6000c03b8065039207d203bc01b004a08b402780c30c6501963128605044a0762027c003076e006c00e824f004a08b4027805b0006) (ReplayFast.packedGroup 5 0x40c008402d8006009c00b4011835601340d5801f0022009c1aa81d2804f099401d401181fe000c22c819b062a014c166801101e6099401b803901c600b200fc003035607140e6803502c2007c07f80530023009c00886c30551007e0d581c5007e09ac13284210a3a036c41683a3000e012417e801f006d00d60e18035008a07ca017c02f063900fe02181ab039e016c02e8059007d01761c788291015016e09a8059887e0f240c34043835607140018043002e001c03d801a806b0d5401a405784d60122027c2870715005614b8014801f000c007404d8006005a017c1d703aa00ba003c0070d01004600380108097001c2c24049800e0362021c0070d15010600380ac807f001c05d403d800e182a01dc0070c4900e6003860c806f001c2d04031800e1882017c0070bd500b6003858a804f001c2c34025800e1a3a011c0070c09006e00385be802f001c2f240138036005a003c013004610741d18269000d008e06280e080430ce400a401d86f20dec069401b8cfa0f6c33f40178cee01fc33c4015802a191c00b82e50c8500662258198802b0ea400a4017875e0056326834900261932003c0070045004e4028007800e20bc202840300060c7413885da800f0a2414380070006047400980dd0b99004e000801301ba1652009c131067a004c20e80dd0bc617440c6830500e1004e1d6882f084a004c00b80150cf5005e03c82770139004e00b83ad105e109420283a50cf61a1400181b302b2004a00bc017074e005200bc3ad0262190c19e800b0afd00564178425000606cc07d8013800216e2008c5cf0b0e010c2c9400f876e02d40078011075a110c22b806102e20a4c0554011816a003c221823b020603fc1d681cf08ae0edc1d381d107a6004c01c812d0135003e0138011002a0eb41db8201001e073c12f83d107a6028c0418166802b080400783ad002a097c1e9812d022e04541624015839e059c1048211074e0eb409d800f00c6106a008c0b5010a0482006c565017a15b2004c0ed0bad0016006800100360024052801501520074060801901420144010842d0022005c0028064801b002400a800d0776000400d8009014a005405480c102160082008c001085a04cc00881ec8043009401080e901f10086127811f00421594016856a804b093c08f805b004a041c2ba40198036002405280c1002a000400c811f01861614012c24f00b6008602b80368033006c0068009003a02a400a80010032005c14180ae8033000400d801d015202840048019068609cc085811a80330074004801906ae0c7c14540198002015c072801901220ac4044804b0382060200cc32f001a))) (q (q (ReplayFast.packedGroup 3 0xea4223800b056600642f080290b6d0026002800100360ed41dc82270752002c1018077003a006409a811309ee03d4004800d00421f543f980230bc204a40b44023805202f42d14019814206dc028803304ee09f400c808e803b0c3c028802a80370324002400f8442003a002c0050125001e20c801c800b000c00b80070052001400d4011802202fc121401f84d6008a008c1ab002208840118003035609ac00b4011803e06ac0088315059a013405f802e8023000c00f81ab0096003c0088027004a005a013c459008e029c0d38054804b00440d58459005a009c22180b705b60094003805701cd00b6109802c8023) (ReplayFast.packedGroup 2 0x5c2108265019a00dc01e80f70061001600180050012111c1614009800a002c03b80010142006c00e8019001204dc2188069001a0ee411383a9026a004c3f9801504fe04040f480ef027601f40fd8251033e0e0200ac3230fe200543f6400d8766113c0b88198801310c4004836f06e20dcc00280010586)) (q (ReplayFast.packedGroup 1 0x10a405c4001800a0ebc005800505120a1c025800100220884007804f00821d4404640018406002c0028003015600040038318800300141d680010006) (ReplayFast.packedGroup 0 0xa0004001801f002d00162148001012a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16252 : (runProg 6 (evenMask 217) (s16252,get4 s16252 0) p16252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h79 h80 h84 h85 h94 h99 h106 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s16252 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1361,Z2928,(R (R Z5502 u63 63) u127 127)⟩,⟨(R u80 (R u71 Z362 71) 80),(R u98 Z1744 98),Z3385,(R (R Z5862 u63 63) u127 127)⟩,⟨(R u80 Z803 80),Z2035,Z3829,Z6352⟩,⟨(R (R Z1126 u85 85) u94 94),(R u121 Z2548 121),Z4899,Z6761⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1425 84),(R u62 (R u57 Z2972 57) 62),Z5584⟩,⟨(R u106 (R u74 Z473 74) 106),(R u116 (R u98 Z1860 98) 116),Z3517,Z5976⟩,⟨(R Z885 u20 20),Z2074,Z3878,Z6432⟩,⟨(R u71 Z1165 71),(R Z2665 u99 99),Z5233,Z6855⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1498 u85 85) u94 94),(R u126 (R u121 Z3156 121) 126),Z5696⟩,⟨(R u80 (R u74 Z583 74) 80),(R Z1922 u69 69),Z3616,Z6060⟩,⟨Z969,Z2310,Z4682,Z6512⟩,⟨Z1210,Z2766,Z5323,(R Z7256 u28 28)⟩⟩,⟨⟨(R u7 Z317 7),Z1637,Z3321,(R (R Z5831 u63 63) u127 127)⟩,⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R u7 Z1986 7),Z3733,Z6212⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z2477 u16 16) u46 46) u64 64),Z4793,(R Z6632 u99 99)⟩,⟨(R u121 Z1271 121),Z2852,(R (R Z5414 u63 63) u127 127),(R (R Z7734 u28 28) u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1378,(R u57 Z2946 57),Z5517⟩,⟨(R u71 Z367 71),(R u106 (R u98 Z1755 98) 106),Z3425,(R (R Z5867 u63 63) u127 127)⟩,⟨(R u80 (R Z807 u79 79) 80),Z2047,Z3854,Z6368⟩,⟨(R u7 Z1132 7),(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R Z4951 u63 63) u127 127),(R Z6814 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z1431 84),(R u121 (R u107 Z3047 107) 121),(R (R Z5631 u63 63) u127 127)⟩,⟨(R u106 (R u74 Z485 74) 106),Z1888,Z3546,(R Z5992 u28 28)⟩,⟨(R u84 Z903 84),Z2081,Z4042,(R Z6452 u85 85)⟩,⟨(R Z1177 u85 85),(R u116 (R u84 Z2701 84) 116),(R (R Z5257 u63 63) u127 127),(R Z6874 u108 108)⟩⟩,⟨⟨Z287,Z1580,(R u126 Z3197 126),Z5703⟩,⟨Z615,(R (R (R Z1945 u34 34) u46 46) u54 54),Z3642,(R Z6076 u99 99)⟩,⟨(R u84 Z1001 84),(R (R Z2342 u105 105) u110 110),Z4714,Z6532⟩,⟨(R u84 Z1221 84),(R u126 Z2803 126),(R (R Z5351 u63 63) u127 127),(R (R Z7593 u28 28) u108 108)⟩⟩,⟨⟨(R u71 Z328 71),(R u80 Z1649 80),Z3331,(R (R Z5837 u63 63) u127 127)⟩,⟨(R u74 Z683 74),(R u7 Z1993 7),Z3759,Z6240⟩,⟨Z1032,(R u80 Z2490 80),Z4809,(R Z6652 u99 99)⟩,⟨(R u121 Z1279 121),(R Z2876 u127 127),Z5427,(R (R Z7749 u28 28) u99 99)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1385,(R u121 Z2955 121),(R (R Z5565 u63 63) u127 127)⟩,⟨Z387,(R Z1790 u43 43),Z3447,(R (R Z5872 u63 63) u127 127)⟩,⟨(R u1 Z823 1),Z2054,Z3864,Z6392⟩,⟨(R u7 Z1141 7),(R u116 (R u98 Z2602 98) 116),Z5203,(R Z6835 u108 108)⟩⟩,⟨⟨Z156,(R u84 Z1438 84),(R u121 (R u107 Z3060 107) 121),(R (R Z5651 u63 63) u127 127)⟩,⟨(R u107 Z535 107),Z1899,Z3566,Z6012⟩,⟨(R Z938 u20 20),(R (R u107 (R Z2238 u105 105) 107) u108 108),Z4306,(R Z6472 u85 85)⟩,⟨Z1202,(R u116 (R u84 Z2708 84) 116),Z5294,(R Z6907 u28 28)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1603 u79 79) u127 127),(R u126 Z3302 126),(R (R Z5737 u63 63) u127 127)⟩,⟨Z625,Z1954,Z3651,Z6092⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z2427 u43 43) u63 63),(R (R Z4730 u63 63) u127 127),(R Z6552 u28 28)⟩,⟨Z1232,(R u126 Z2812 126),(R (R Z5372 u63 63) u127 127),(R Z7623 u108 108)⟩⟩,⟨⟨Z334,Z1659,Z3353,Z5850⟩,⟨(R u7 Z720 7),(R u71 Z2007 71),Z3778,(R Z6256 u28 28)⟩,⟨Z1049,(R u57 Z2509 57),Z4845,Z6672⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5487 u63 63) u127 127),(R Z7762 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1391,(R u121 Z2962 121),Z5578⟩,⟨(R u74 (R u65 Z421 65) 74),Z1825,Z3498,Z5930⟩,⟨(R u65 Z853 65),Z2061,Z3874,(R Z6412 u28 28)⟩,⟨(R u7 Z1148 7),Z2630,(R (R Z5221 u63 63) u127 127),(R (R Z6844 u28 28) u108 108)⟩⟩,⟨⟨(R Z189 u66 66),Z1461,(R (R Z3094 u28 28) u64 64),(R (R Z5686 u63 63) u127 127)⟩,⟨(R u80 (R u74 Z573 74) 80),Z1918,Z3594,Z6040⟩,⟨(R u84 Z944 84),Z2260,Z4506,(R Z6492 u85 85)⟩,⟨Z1206,(R u116 (R u84 Z2712 84) 116),(R (R Z5306 u63 63) u127 127),(R Z7027 u108 108)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3306 126),(R (R Z5752 u63 63) u127 127)⟩,⟨(R (R Z647 u69 69) u79 79),(R Z1974 u110 110),Z3677,(R Z6188 u85 85)⟩,⟨(R u84 Z1010 84),(R (R Z2451 u79 79) u127 127),(R (R Z4783 u63 63) u127 127),Z6580⟩,⟨(R u57 Z1248 57),(R u126 Z2818 126),Z5406,(R Z7698 u99 99)⟩⟩,⟨⟨(R u7 Z340 7),(R u98 (R u65 Z1695 65) 98),Z3376,Z5854⟩,⟨(R u80 Z796 80),(R u71 Z2019 71),Z3806,Z6276⟩,⟨Z1082,(R u121 Z2541 121),Z4884,(R Z6700 u108 108)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u116 Z2911 116),Z5495,(R Z7787 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1370,(R u57 Z2939 57),(R (R Z5505 u63 63) u127 127)⟩,⟨(R u71 Z364 71),(R u106 (R u98 Z1746 98) 106),Z3386,Z5863⟩,⟨(R u80 Z804 80),Z2041,Z3830,(R Z6356 u85 85)⟩,⟨(R (R Z1127 u85 85) u94 94),(R u121 Z2550 121),(R (R Z4900 u63 63) u127 127),(R Z6775 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1427,Z3018,(R (R Z5585 u63 63) u127 127)⟩,⟨(R u106 (R u74 Z476 74) 106),(R u116 Z1863 116),Z3519,Z5980⟩,⟨(R u84 Z891 84),Z2077,Z3879,(R Z6436 u108 108)⟩,⟨(R u71 Z1172 71),(R u116 (R u84 Z2696 84) 116),(R (R Z5234 u63 63) u127 127),(R (R Z6865 u99 99) u108 108)⟩⟩,⟨⟨Z267,Z1553,(R u126 (R u121 Z3157 121) 126),(R (R Z5697 u63 63) u127 127)⟩,⟨(R u80 (R u74 Z584 74) 80),(R Z1923 u69 69),Z3617,(R Z6061 u28 28)⟩,⟨(R u84 Z998 84),Z2313,(R (R Z4706 u63 63) u127 127),Z6516⟩,⟨(R u84 Z1213 84),(R Z2767 u85 85),Z5325,(R Z7356 u28 28)⟩⟩,⟨⟨(R u71 Z319 71),(R u80 Z1638 80),Z3322,Z5832⟩,⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R u7 Z1987 7),Z3739,Z6216⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z2478 u16 16) u46 46) u64 64),Z4797,(R Z6636 u99 99)⟩,⟨(R u121 Z1274 121),(R Z2872 u127 127),(R (R Z5416 u63 63) u127 127),(R Z7735 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1379,(R u57 Z2947 57),Z5519⟩,⟨(R u80 (R u71 Z368 71) 80),(R u98 (R Z1761 u66 66) 98),Z3428,(R (R Z5868 u63 63) u127 127)⟩,⟨(R u80 (R Z809 u79 79) 80),Z2048,Z3859,(R Z6376 u99 99)⟩,⟨(R u7 Z1135 7),(R (R Z2582 u52 52) u54 54),Z4977,Z6815⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u84 Z1434 84),(R u121 Z3048 121),(R (R Z5642 u63 63) u127 127)⟩,⟨(R u74 (R Z487 u66 66) 74),Z1893,Z3547,Z5996⟩,⟨(R u84 Z905 84),Z2082,(R (R Z4046 u63 63) u127 127),(R (R Z6456 u28 28) u85 85)⟩,⟨Z1182,(R u116 (R u84 Z2702 84) 116),(R (R Z5267 u63 63) u127 127),Z6877⟩⟩,⟨⟨Z293,Z1581,(R u126 Z3201 126),Z5705⟩,⟨Z620,(R (R (R Z1949 u34 34) u46 46) u54 54),Z3644,Z6080⟩,⟨(R u84 Z1002 84),(R (R Z2344 u105 105) u110 110),(R (R Z4719 u63 63) u127 127),(R Z6536 u28 28)⟩,⟨Z1222,(R u126 Z2806 126),Z5356,Z7604⟩⟩,⟨⟨(R u71 Z329 71),(R u80 Z1651 80),Z3335,(R (R Z5842 u63 63) u127 127)⟩,⟨(R u80 (R u74 Z689 74) 80),(R u7 Z1995 7),Z3760,Z6244⟩,⟨Z1044,(R u80 Z2500 80),(R (R Z4812 u63 63) u127 127),Z6656⟩,⟨(R u121 Z1280 121),(R Z2877 u127 127),Z5429,(R (R (R Z7750 u28 28) u99 99) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1386,(R u121 Z2957 121),(R (R Z5571 u63 63) u127 127)⟩,⟨(R u1 Z398 1),(R Z1791 u43 43),Z3456,Z5902⟩,⟨(R u1 Z827 1),Z2055,Z3866,Z6400⟩,⟨(R u7 Z1143 7),Z2613,Z5206,(R Z6839 u28 28)⟩⟩,⟨⟨(R Z162 u20 20),Z1443,Z3071,(R (R Z5652 u63 63) u127 127)⟩,⟨(R Z540 u79 79),Z1902,Z3568,(R Z6016 u108 108)⟩,⟨(R Z940 u20 20),(R (R u107 (R (R Z2239 u99 99) u105 105) 107) u108 108),Z4350,(R Z6476 u85 85)⟩,⟨(R Z1203 u20 20),(R u116 Z2709 116),(R (R Z5297 u63 63) u127 127),(R Z6995 u28 28)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z1604 u79 79) u127 127),(R u126 Z3303 126),(R (R Z5742 u63 63) u127 127)⟩,⟨Z631,(R u98 Z1956 98),Z3663,Z6172⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u107 Z2428 107),Z4739,(R Z6560 u28 28)⟩,⟨Z1235,(R u126 Z2813 126),(R (R Z5396 u63 63) u127 127),(R (R Z7646 u28 28) u85 85)⟩⟩,⟨⟨(R u7 Z335 7),(R u1 Z1672 1),Z3357,(R (R Z5851 u63 63) u127 127)⟩,⟨(R u7 Z722 7),(R u71 Z2012 71),Z3780,Z6260⟩,⟨Z1076,(R u57 Z2512 57),Z4847,(R Z6676 u108 108)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z2904 u52 52) u54 54) u64 64),Z5490,(R (R Z7765 u28 28) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1393,(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R Z5580 u63 63) u127 127)⟩,⟨(R u65 Z424 65),Z1827,Z3500,Z5956⟩,⟨(R Z859 u85 85),Z2067,Z3875,Z6416⟩,⟨(R u7 Z1149 7),Z2631,Z5224,(R Z6849 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1464,(R (R (R Z3097 u28 28) u52 52) u64 64),Z5687⟩,⟨(R u74 Z575 74),(R Z1919 u69 69),Z3613,Z6048⟩,⟨(R u84 Z945 84),Z2261,(R (R Z4510 u63 63) u127 127),(R Z6496 u28 28)⟩,⟨(R Z1207 u20 20),(R u116 Z2713 116),(R (R Z5309 u63 63) u127 127),(R Z7217 u28 28)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z3315 u127 127),(R (R Z5822 u63 63) u127 127)⟩,⟨(R (R Z649 u69 69) u79 79),Z1977,Z3689,Z6192⟩,⟨(R u116 (R u84 Z1011 84) 116),Z2454,Z4787,Z6584⟩,⟨(R u121 Z1265 121),Z2826,(R (R Z5407 u63 63) u127 127),Z7704⟩⟩,⟨⟨(R u7 Z341 7),(R u65 Z1704 65),Z3378,(R (R Z5856 u63 63) u127 127)⟩,⟨(R u80 Z797 80),(R u71 Z2023 71),Z3823,(R Z6280 u108 108)⟩,⟨Z1088,(R u121 Z2542 121),(R (R Z4888 u63 63) u127 127),Z6708⟩,⟨Z1341,Z2914,Z5497,(R (R Z7823 u99 99) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1372,(R u57 Z2941 57),(R (R Z5508 u63 63) u127 127)⟩,⟨(R u80 (R u71 Z365 71) 80),(R u106 (R u98 Z1749 98) 106),Z3388,(R (R Z5865 u63 63) u127 127)⟩,⟨(R u80 (R Z805 u79 79) 80),Z2042,Z3832,Z6360⟩,⟨(R Z1128 u94 94),(R u121 Z2551 121),(R (R Z4903 u63 63) u127 127),(R Z6811 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1428 84),(R u57 Z3020 57),(R (R Z5586 u63 63) u127 127)⟩,⟨(R u106 (R u74 Z479 74) 106),Z1871,Z3524,(R Z5984 u85 85)⟩,⟨(R u84 Z892 84),Z2078,Z3881,Z6440⟩,⟨(R u71 Z1174 71),(R u116 Z2698 116),(R (R Z5246 u63 63) u127 127),(R Z6868 u99 99)⟩⟩,⟨⟨Z268,Z1554,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5699⟩,⟨(R u80 Z589 80),Z1924,Z3619,(R Z6064 u28 28)⟩,⟨(R u84 Z999 84),(R (R Z2316 u46 46) u61 61),(R (R Z4707 u63 63) u127 127),(R Z6520 u108 108)⟩,⟨(R u84 Z1219 84),(R Z2770 u85 85),(R (R Z5326 u63 63) u127 127),Z7538⟩⟩,⟨⟨(R u71 Z321 71),(R u80 Z1640 80),Z3326,(R (R Z5834 u63 63) u127 127)⟩,⟨(R u80 (R u74 Z679 74) 80),(R u7 Z1990 7),Z3754,Z6224⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z4798 u63 63) u127 127),(R (R Z6640 u99 99) u108 108)⟩,⟨(R u121 Z1276 121),(R Z2873 u127 127),(R (R Z5417 u63 63) u127 127),(R Z7736 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1381,(R (R u57 Z2948 57) u61 61),Z5540⟩,⟨(R u80 (R u71 Z369 71) 80),(R Z1787 u43 43),Z3443,(R (R Z5870 u63 63) u127 127)⟩,⟨(R u1 Z814 1),Z2052,Z3860,Z6380⟩,⟨(R u7 Z1137 7),(R (R (R Z2586 u34 34) u52 52) u54 54),Z4995,(R (R Z6825 u85 85) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u84 Z1435 84),(R u121 (R u107 Z3058 107) 121),(R (R Z5646 u63 63) u127 127)⟩,⟨(R Z519 u43 43),Z1895,Z3550,(R Z6004 u99 99)⟩,⟨(R Z915 u66 66),(R (R u107 (R (R Z2236 u99 99) u105 105) 107) u108 108),Z4226,(R Z6460 u85 85)⟩,⟨Z1196,(R u116 (R u84 Z2705 84) 116),Z5288,(R Z6880 u108 108)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1584,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R (R Z5707 u63 63) u127 127)⟩,⟨Z621,(R (R (R Z1950 u34 34) u46 46) u54 54),Z3645,Z6084⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z2346 u105 105) u110 110),Z4722,(R (R Z6544 u28 28) u99 99)⟩,⟨(R u84 Z1225 84),(R u126 Z2807 126),(R (R Z5362 u63 63) u127 127),(R Z7613 u99 99)⟩⟩,⟨⟨(R u71 Z332 71),(R u80 Z1652 80),Z3341,(R (R Z5846 u63 63) u127 127)⟩,⟨(R u7 Z716 7),(R u7 Z1996 7),Z3763,(R Z6248 u85 85)⟩,⟨Z1046,(R (R Z2501 u108 108) u110 110),(R (R Z4825 u63 63) u127 127),(R Z6660 u108 108)⟩,⟨Z1282,Z2878,Z5450,(R (R Z7753 u28 28) u99 99)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1389,(R u121 Z2958 121),(R (R Z5576 u63 63) u127 127)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1818,Z3458,(R Z5914 u28 28)⟩,⟨(R u65 Z845 65),Z2058,Z3868,(R Z6404 u85 85)⟩,⟨(R u7 Z1145 7),Z2625,(R (R Z5207 u63 63) u127 127),(R (R Z6841 u28 28) u99 99)⟩⟩,⟨⟨Z163,Z1447,(R (R Z3092 u52 52) u64 64),Z5661⟩,⟨Z546,Z1903,Z3570,Z6020⟩,⟨(R Z942 u20 20),(R u107 (R (R Z2241 u99 99) u105 105) 107),Z4362,(R (R Z6480 u85 85) u108 108)⟩,⟨(R Z1204 u20 20),(R u116 (R u84 Z2710 84) 116),(R (R Z5302 u63 63) u127 127),(R (R Z6997 u28 28) u108 108)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1605 u79 79) u127 127),(R u126 Z3304 126),(R (R Z5749 u63 63) u127 127)⟩,⟨Z635,(R u98 Z1957 98),Z3668,Z6180⟩,⟨(R u84 Z1007 84),(R u107 Z2432 107),Z4768,(R Z6568 u28 28)⟩,⟨(R u57 Z1239 57),(R u126 Z2815 126),Z5399,(R (R (R Z7648 u28 28) u85 85) u108 108)⟩⟩,⟨⟨(R u7 Z337 7),(R u1 Z1674 1),Z3372,(R (R Z5852 u63 63) u127 127)⟩,⟨(R u7 Z723 7),(R u71 Z2013 71),Z3782,(R Z6268 u99 99)⟩,⟨Z1077,(R u121 Z2535 121),(R (R Z4848 u63 63) u127 127),Z6680⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R u116 Z2909 116),(R (R Z5493 u63 63) u127 127),(R Z7777 u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1421,(R u62 (R u57 Z2966 57) 62),Z5581⟩,⟨(R u74 Z469 74),Z1836,Z3501,Z5964⟩,⟨Z864,Z2070,Z3876,(R Z6424 u99 99)⟩,⟨(R u71 Z1161 71),Z2632,Z5227,(R Z6852 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1469 u30 30) u61 61),(R (R Z3120 u108 108) u122 122),Z5691⟩,⟨(R u80 Z577 80),(R Z1920 u69 69),Z3614,Z6052⟩,⟨(R u84 Z948 84),Z2262,Z4542,Z6500⟩,⟨(R Z1208 u20 20),Z2735,(R (R Z5311 u63 63) u127 127),(R Z7248 u28 28)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z1630 u16 16) u30 30) u64 64),Z3318,Z5828⟩,⟨(R (R Z651 u69 69) u79 79),(R u7 Z1981 7),Z3694,(R Z6196 u28 28)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2459,Z4788,Z6592⟩,⟨(R u121 Z1268 121),Z2837,Z5408,(R (R Z7714 u99 99) u108 108)⟩⟩,⟨⟨(R u7 Z344 7),(R u106 (R u98 Z1740 98) 106),Z3382,(R (R Z5859 u63 63) u127 127)⟩,⟨(R u80 Z798 80),(R Z2024 u99 99),Z3824,Z6284⟩,⟨(R (R Z1123 u85 85) u94 94),(R u121 Z2544 121),Z4892,(R Z6727 u108 108)⟩,⟨Z1355,(R u116 Z2916 116),(R (R Z5498 u63 63) u127 127),(R Z7826 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1373,(R u57 Z2945 57),Z5513⟩,⟨(R u71 Z366 71),(R u106 (R u98 Z1752 98) 106),Z3390,Z5866⟩,⟨(R u80 (R Z806 u79 79) 80),Z2044,Z3833,(R Z6364 u28 28)⟩,⟨Z1129,Z2556,Z4950,Z6813⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1429 84),(R u57 Z3022 57),(R (R Z5607 u63 63) u127 127)⟩,⟨(R u106 (R u74 Z482 74) 106),Z1879,Z3545,Z5988⟩,⟨(R u84 Z901 84),Z2079,Z4034,Z6448⟩,⟨(R u71 Z1175 71),(R u116 (R u84 Z2699 84) 116),Z5251,(R Z6870 u108 108)⟩⟩,⟨⟨Z270,Z1556,(R u126 Z3195 126),(R (R Z5701 u63 63) u127 127)⟩,⟨Z599,Z1928,Z3620,Z6068⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2336,Z4710,Z6524⟩,⟨(R u84 Z1220 84),(R u126 Z2800 126),Z5335,Z7579⟩⟩,⟨⟨(R u71 Z322 71),(R u80 Z1642 80),Z3328,(R (R Z5836 u63 63) u127 127)⟩,⟨(R u80 Z680 80),(R u7 Z1992 7),Z3756,Z6232⟩,⟨(R u84 Z1017 84),(R u80 Z2489 80),Z4807,(R Z6644 u99 99)⟩,⟨(R u121 Z1277 121),(R Z2875 u127 127),Z5423,(R (R Z7737 u28 28) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1384,(R u121 Z2954 121),(R (R Z5541 u63 63) u127 127)⟩,⟨(R u71 Z370 71),Z1788,Z3446,(R (R Z5871 u63 63) u127 127)⟩,⟨(R u1 Z817 1),Z2053,Z3861,Z6384⟩,⟨(R u7 Z1139 7),(R u116 (R u98 Z2598 98) 116),Z5000,Z6830⟩⟩,⟨⟨Z141,(R u84 Z1437 84),(R u121 Z3059 121),(R (R Z5649 u63 63) u127 127)⟩,⟨(R u107 Z529 107),Z1897,Z3564,Z6008⟩,⟨Z917,(R (R u107 (R (R Z2237 u99 99) u105 105) 107) u108 108),Z4286,(R (R Z6468 u85 85) u99 99)⟩,⟨Z1197,(R u116 (R u84 Z2707 84) 116),(R (R Z5291 u63 63) u127 127),Z6882⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1602 u79 79) u127 127),(R u126 Z3301 126),Z5736⟩,⟨Z623,(R u98 Z1951 98),Z3649,(R Z6088 u108 108)⟩,⟨(R u84 Z1004 84),Z2401,(R (R Z4725 u63 63) u127 127),(R Z6548 u28 28)⟩,⟨(R u84 Z1226 84),(R u126 Z2809 126),Z5371,(R (R Z7614 u99 99) u108 108)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z1654 u94 94),Z3351,(R (R Z5849 u63 63) u127 127)⟩,⟨(R u7 Z719 7),(R u7 Z1997 7),Z3776,Z6252⟩,⟨Z1047,Z2507,Z4843,Z6664⟩,⟨Z1288,Z2888,(R (R Z5453 u63 63) u127 127),(R (R Z7759 u28 28) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1390,(R u121 Z2960 121),Z5577⟩,⟨(R u74 (R u65 Z418 65) 74),Z1823,Z3495,(R Z5926 u99 99)⟩,⟨(R u65 Z847 65),Z2059,Z3873,Z6408⟩,⟨(R u7 Z1146 7),Z2626,Z5220,(R Z6843 u28 28)⟩⟩,⟨⟨(R Z164 u20 20),Z1458,(R (R (R Z3093 u28 28) u52 52) u64 64),Z5685⟩,⟨Z555,Z1911,Z3589,Z6028⟩,⟨Z943,Z2259,Z4390,(R Z6484 u85 85)⟩,⟨(R Z1205 u20 20),(R u116 (R u84 Z2711 84) 116),Z5303,(R (R Z7018 u99 99) u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z1606,(R u126 Z3305 126),Z5750⟩,⟨(R (R Z646 u69 69) u79 79),(R u98 Z1963 98),Z3675,Z6184⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u107 Z2438 107),Z4777,(R Z6576 u99 99)⟩,⟨(R u57 Z1242 57),(R u126 Z2816 126),(R (R Z5402 u63 63) u127 127),(R Z7691 u28 28)⟩⟩,⟨⟨(R u7 Z338 7),(R u98 (R u65 Z1692 65) 98),Z3373,Z5853⟩,⟨(R u7 Z725 7),(R u71 Z2018 71),Z3783,Z6272⟩,⟨Z1079,(R u121 Z2538 121),Z4883,Z6688⟩,⟨(R u74 Z1317 74),(R u116 Z2910 116),Z5494,(R (R Z7778 u99 99) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u84 Z1422 84),(R u62 (R u57 Z2970 57) 62),(R (R Z5583 u63 63) u127 127)⟩,⟨(R u106 (R u74 Z470 74) 106),(R u98 Z1857 98),Z3505,Z5968⟩,⟨Z882,Z2071,Z3877,Z6428⟩,⟨(R u71 Z1163 71),(R u116 Z2646 116),Z5231,Z6853⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1495 u85 85) u94 94),(R u126 (R u121 Z3155 121) 126),(R (R Z5692 u63 63) u127 127)⟩,⟨(R u80 Z578 80),(R Z1921 u69 69),Z3615,(R Z6056 u85 85)⟩,⟨(R u84 Z952 84),Z2295,(R (R Z4670 u63 63) u127 127),(R Z6508 u99 99)⟩,⟨(R u84 Z1209 84),(R (R Z2744 u54 54) u61 61),(R (R Z5312 u63 63) u127 127),(R (R Z7250 u28 28) u99 99)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z3320,Z5829⟩,⟨Z652,(R u7 Z1984 7),Z3696,(R Z6208 u99 99)⟩,⟨(R u84 Z1013 84),(R (R Z2475 u46 46) u64 64),Z4792,Z6600⟩,⟨(R u121 Z1270 121),(R Z2849 u63 63),(R (R Z5411 u63 63) u127 127),(R Z7723 u108 108)⟩⟩,⟨⟨(R u71 Z361 71),(R u106 (R u98 Z1743 98) 106),Z3384,(R (R Z5861 u63 63) u127 127)⟩,⟨(R u80 Z800 80),Z2030,Z3827,Z6292⟩,⟨(R (R Z1124 u85 85) u94 94),(R u121 Z2547 121),(R (R Z4893 u63 63) u127 127),(R Z6760 u108 108)⟩,⟨Z1358,(R u116 Z2921 116),Z5499,Z1358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16252 ok16252)
