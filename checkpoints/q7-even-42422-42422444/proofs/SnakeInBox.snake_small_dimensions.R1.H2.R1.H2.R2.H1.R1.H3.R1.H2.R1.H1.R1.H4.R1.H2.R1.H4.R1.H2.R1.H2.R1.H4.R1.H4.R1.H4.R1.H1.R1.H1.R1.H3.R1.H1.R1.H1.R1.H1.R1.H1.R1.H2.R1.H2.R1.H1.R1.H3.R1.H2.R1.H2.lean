import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s39008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 5903651740395191353366) (lf 57349)) (node (lf 123708011454621) (lf 109962706092076) (lf 123708011454621) (lf 123708011454621)) (node (lf 927851487757353094) (lf 112157300260940) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856929871) (lf 134701315325990) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 900799099506311300) (lf 12483354682) (lf 882795693897973796) (lf 900799099506311300)) (node (lf 101166882275492) (lf 8412616116499787612212) (lf 101166882275492) (lf 101166882275492)) (node (lf 129756131000460) (lf 1080989262411546724) (lf 129756131000460) (lf 129756131000460)) (node (lf 136905775325369) (lf 1130525566756962392) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 139273) (lf 1117002667811340360) (lf 8781623067663315697738) (lf 139273)) (node (lf 62126769446959) (lf 123158724870216) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288981) (lf 134702523580428) (lf 6510288981) (lf 6510288981)) (node (lf 3227941) (lf 7305703361494888349704) (lf 3227941) (lf 3227941))) (node (node (lf 85231410240267290920763402) (lf 774704904928591900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126002723126591642) (lf 1035930175990972474) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1035953273856082082) (lf 1130493676758532122) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359063) (lf 765688909446594572) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138823) (lf 85770967531548) (lf 7969759134248457289750) (lf 1138823)) (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 9150621000632472748108) (lf 5973286981) (lf 5973286981)) (node (lf 1974385) (lf 138001058758704) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 15033524320) (lf 909818391173873702) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 98963160727604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 1103458883646619656) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7231754255613330292744) (lf 3227907) (lf 3227907))) (node (node (lf 5570256915) (lf 125351037141003) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766673) (lf 15301640276) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 1130491477332590612) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 8781541966586139164680) (lf 3211569) (lf 3211569))) (node (node (lf 8043618172539877081226) (lf 126454307012636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115221553312) (lf 981890277923520576) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029942616103) (lf 1103472079396962336) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457381) (lf 5682272796012252938260) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409392645) (lf 94567328989228) (lf 828750302701420570) (lf 1409392645)) (node (lf 11611185315) (lf 9150593961442522431532) (lf 11611185315) (lf 11611185315)) (node (lf 118760746287240) (lf 1080989262411497556) (lf 118760746287240) (lf 118760746287240)) (node (lf 679987) (lf 134703731900490) (lf 679987) (lf 679987))) (node (node (lf 139275) (lf 102263910203450) (lf 1071953475720249392) (lf 139275)) (node (lf 95119232770189) (lf 8855464075059188760628) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1103478674856214536) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 7305586267904576503816) (lf 3293449) (lf 3293449))) (node (node (lf 5704687637) (lf 1117012563684425818) (lf 5704687637) (lf 5704687637)) (node (lf 12148170899) (lf 15301689444) (lf 12148170899) (lf 12148170899)) (node (lf 794719) (lf 1103500665894404116) (lf 794719) (lf 794719)) (node (lf 3309887) (lf 7305577262904345001996) (lf 3309887) (lf 3309887))) (node (node (lf 86321998758028) (lf 9150449837458353291292) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530505150531) (lf 1080969471202246720) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720617126) (lf 1130525562998865952) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309935) (lf 6272613642368306118676) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7231862348606289805445) (lf 98961684070411) (lf 972878685319921696) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 131953475846196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300426) (lf 1035947768177016922) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 1130534361507938372) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 1026926277217255488) (lf 8191246189211708604484) (lf 1433739)) (node (lf 7449485359) (lf 12483117114) (lf 7449485359) (lf 7449485359)) (node (lf 5570617367) (lf 1130534357481406472) (lf 5570617367) (lf 5570617367)) (node (lf 3522841) (lf 720650714149552136) (lf 3522841) (lf 3522841))) (node (node (lf 2214780949) (lf 1080989264223535204) (lf 2214780949) (lf 2214780949)) (node (lf 1098979476296204436) (lf 8486403096093294919738) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123710025179297) (lf 1130496975025029142) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375437) (lf 7453178237092054122508) (lf 3375437) (lf 3375437))) (node (node (lf 10671579287) (lf 8855464061865049227292) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 8855419050058031251528) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 1103500666968145956) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539321) (lf 7969759133148945661972) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548869) (lf 810733703893778460) (lf 6125039690877872898070) (lf 548869)) (node (lf 1008911880453079196) (lf 123156845821996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 981896876067078220) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 1103478677137915946) (lf 7449960551) (lf 7449960551))) (node (node (lf 352267) (lf 12885426187) (lf 828755801064947750) (lf 352267)) (node (lf 101166882259080) (lf 918833285667848244) (lf 101166882259080) (lf 101166882259080)) (node (lf 778319) (lf 9150666050922397696102) (lf 778319) (lf 778319)) (node (lf 136905573990584) (lf 138003608305758) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 9731940489) (lf 1026932874555457612) (lf 8781650096957661364312) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 131954818023496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769417) (lf 1130512367516958732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 999900281473581064) (lf 3309863) (lf 3309863))) (node (node (lf 87421711769747) (lf 810733700471226396) (lf 87421711769747) (lf 87421711769747)) (node (lf 532511) (lf 7527172407557188288576) (lf 532511) (lf 532511)) (node (lf 13134604255219359170628) (lf 1130500273828397082) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3440987) (lf 792710507210866700) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 810742494416699403) (lf 101165136936982) (lf 1204363)) (node (lf 11476983971) (lf 918828889097732140) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1026940568519524436) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161841) (lf 1103492971191943216) (lf 7584161841) (lf 7584161841))) (node (node (lf 95118293082253) (lf 15436177510) (lf 7305703380186586021930) (lf 95118293082253)) (node (lf 1417261) (lf 8412697181293080428596) (lf 1417261) (lf 1417261)) (node (lf 7584096335) (lf 1103464381204840456) (lf 7584096335) (lf 7584096335)) (node (lf 3318163) (lf 5534689829625983565832) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 131950724382804) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 16643981396) (lf 16174817457) (lf 16174817457)) (node (lf 1558295504352788506) (lf 1130494775867523092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326257) (lf 972852293282758664) (lf 3326257) (lf 3326257))) (node (node (lf 15944730714125) (lf 7527109337371195686940) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1116998268757901376) (lf 5033746499) (lf 5033746499)) (node (lf 13208364209916567371814) (lf 1130496975696117792) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3424615) (lf 7969669061156398088212) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630683653) (lf 12080701492) (lf 828755800259641370) (lf 4630683653)) (node (lf 125906229436579) (lf 9150620983040286703660) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 131948912394324) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 134705074077790) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 102261695397899) (lf 107764488405060) (lf 385035)) (node (lf 130304007577765) (lf 9150620987438333214772) (lf 130304007577765) (lf 130304007577765)) (node (lf 119860928987282) (lf 1103489669972656136) (lf 119860928987282) (lf 119860928987282)) (node (lf 3244301) (lf 675614717875765256) (lf 3244301) (lf 3244301))) (node (node (lf 810733704834072708) (lf 1035951068926492768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (node (lf 123710025195679) (lf 134700107366420) (lf 123710025195679) (lf 123710025195679)) (node (lf 3547567) (lf 666609717644263436) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 1026906483659014172) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 918844282260521032) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 1130534359092019232) (lf 57731273498697) (lf 57731273498697)) (node (lf 3482023) (lf 7453205263087864905748) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 1008905281906409524) (lf 7305793446681575456800) (lf 319495)) (node (lf 15503581351) (lf 837768493851426868) (lf 15503581351) (lf 15503581351)) (node (lf 5167996997) (lf 9150666044325327929434) (lf 5167996997) (lf 5167996997)) (node (lf 958565) (lf 1130525565549002822) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 105560230330379) (lf 972885278631592004) (lf 1695879)) (node (lf 385063) (lf 112163071557696) (lf 385063) (lf 385063)) (node (lf 1777753) (lf 1103464381473275916) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 8191093033839028895752) (lf 3277083) (lf 3277083))) (node (node (lf 5972959255) (lf 1080990363466727526) (lf 5972959255) (lf 5972959255)) (node (lf 16711688377) (lf 1008908577555513402) (lf 16711688377) (lf 16711688377)) (node (lf 123709958062240) (lf 1103489670912180246) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178833) (lf 7453205258689818394636) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 1116978477548781596) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 8486529204579442917448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545428901930) (lf 1130534359360454692) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391869) (lf 972878684514615316) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 900805696441352220) (lf 720658410730946582) (lf 548883)) (node (lf 1335331) (lf 7379535393577343860780) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1008918473831350348) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192058063) (lf 1103490771766001706) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1400971) (lf 1106004) (lf 909828290939273254) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 8486421107193269551156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 137999447662624) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 134706147213416) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 1080976070084001868) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 123158993305676) (lf 11879702701) (lf 11879702701)) (node (lf 15034163400) (lf 1130525561656688652) (lf 15034163400) (lf 15034163400)) (node (lf 3244331) (lf 7453367386077380771848) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 8855247889082935050268) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 9150485886046581620800) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 1130512368456482842) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375457) (lf 999900281742016524) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 900814488306286599) (lf 882787997316579350) (lf 1597587)) (node (lf 15235113123) (lf 1026915279752036396) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 1117012562409111636) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507124990128) (lf 1130525564072607792) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112710479093893) (lf 16107266160) (lf 8191264189316566958122) (lf 112710479093893)) (node (lf 26941055082509) (lf 9150566944242804670516) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096329) (lf 1103469878763061256) (lf 7584096329) (lf 7584096329)) (node (lf 3449251) (lf 7305577260705321746440) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 1008926172358901850) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 14630600794) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868874) (lf 1130500273425743892) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473717) (lf 5682263784414951669772) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305586188) (lf 837755299711893532) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 8855419045659984740416) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 138001058627616) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342697) (lf 6051225691885624573972) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074084997) (lf 864790093561856052) (lf 972878684917268506) (lf 11074084997)) (node (lf 12148056197) (lf 109963242962996) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385855918090) (lf 8486511200076538052698) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 134706147819630) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 1116994970222804999) (lf 1071965575314260038) (lf 647215)) (node (lf 1062946280693907620) (lf 105565599039546) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623764) (lf 1130514566271811592) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162383) (lf 7453178234893030866952) (lf 3162383) (lf 3162383))) (node (node (lf 810733704834072708) (lf 1117015861950873696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363716796102272647188) (lf 136355548954736) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008928926708908190) (lf 1103466581167652886) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162439) (lf 6272568601973985820684) (lf 3162439) (lf 3162439))) (node (node (lf 253979) (lf 1116978477548601372) (lf 253979) (lf 253979)) (node (lf 97926681079912863791333380) (lf 1008916274136907848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 1103478676735262756) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506547) (lf 6272631656766815633428) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1368199) (lf 98965107064884) (lf 7305676355290286866468) (lf 1368199)) (node (lf 11208532105) (lf 8043645206227906461748) (lf 11208532105) (lf 11208532105)) (node (lf 1495237412451287052) (lf 1035951066711900256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 1130534361642156102) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581133446) (lf 1116998270033264704) (lf 909835983359918150) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (node (lf 729173) (lf 1130491476795719692) (lf 729173) (lf 729173)) (node (lf 3473693) (lf 7453232278088559411208) (lf 3473693) (lf 3473693))) (node (node (lf 5972860937) (lf 131950724382826) (lf 5972860937) (lf 5972860937)) (node (lf 3959840795) (lf 1116994970223018042) (lf 3959840795) (lf 3959840795)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3293521) (lf 738667311682322444) (lf 3293521) (lf 3293521))) (node (node (lf 53330676293661) (lf 8043591158634331406380) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 1035937872572366920) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 101166210785318) (lf 16175177901) (lf 16175177901)) (node (lf 3506557) (lf 7453367392674450538516) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 1008892087498440732) (lf 828753600967917590) (lf 1138821)) (node (lf 6644080675) (lf 9150422824656682041388) (lf 6644080675) (lf 6644080675)) (node (lf 4899528713) (lf 1026932872340865100) (lf 4899528713) (lf 4899528713)) (node (lf 1080995317645164718) (lf 134701583761450) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 24740957888517) (lf 14630469643) (lf 1071957877524906022) (lf 24740957888517)) (node (lf 102816082665643) (lf 981883680853753908) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 138000521404464) (lf 13893198023) (lf 13893198023)) (node (lf 25636487262) (lf 5682227753418909384712) (lf 25636487262) (lf 25636487262))) (node (node (lf 1543675923) (lf 123151745449995) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 131955086458956) (lf 132504104607919) (lf 132504104607919)) (node (lf 136354476007624) (lf 1103464382010146836) (lf 136354476007624) (lf 136354476007624)) (node (lf 3457325) (lf 7453376393276635529224) (lf 3457325) (lf 3457325))) (node (node (lf 6862900449933387776138) (lf 109961632350236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953518256) (lf 8412634137495366893632) (lf 12953518256) (lf 12953518256)) (node (lf 9003074083391570215076) (lf 1130525562596212762) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 8191264172823892541452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 94567328809004) (lf 8781623039076013375510) (lf 872488965)) (node (lf 55528894275589) (lf 1116987273641623596) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502109321) (lf 1080987063388209236) (lf 119310502109321) (lf 119310502109321)) (node (lf 958563) (lf 1130534360165761072) (lf 958563) (lf 958563))) (node (node (lf 7526974222789667537028) (lf 864793392365174842) (lf 1071957878195994672) (lf 7526974222789667537028)) (node (lf 1351106279510409228) (lf 8855446060660679245876) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396716473472877395984) (lf 1103473177297993736) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 3178761) (lf 8781316786604770230280) (lf 3178761) (lf 3178761))) (node (node (lf 3556941843) (lf 119855827992666) (lf 3556941843) (lf 3556941843)) (node (lf 3959840803) (lf 15033253984) (lf 3959840803) (lf 3959840803)) (node (lf 9224371956382669815962) (lf 1130511268542185492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506491) (lf 6272559594774731063308) (lf 3506491) (lf 3506491))) (node (node (lf 88521223348365) (lf 864776895999770652) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 9150593972437638709312) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 1130512368859136032) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457387) (lf 828747003763834900) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 900818890849321012) (lf 828753601639006240) (lf 13221601413)) (node (lf 125905692565637) (lf 123157382692916) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 8486529214475047567450) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 1130514570298343492) (lf 2056403) (lf 2056403))) (node (node (lf 1302673) (lf 900825483422728203) (lf 1071975470918910040) (lf 1302673)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 6376071239) (lf 1130525561388253192) (lf 6376071239) (lf 6376071239)) (node (lf 3293455) (lf 7231844327605877866504) (lf 3293455) (lf 3293455))) (node (node (lf 86871553228934) (lf 125351439925259) (lf 86871553228934) (lf 86871553228934)) (node (lf 101716973625493) (lf 8855301948771138011194) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338137) (lf 1103472078725873686) (lf 6510338137) (lf 6510338137)) (node (lf 3342663) (lf 6125012663782550487052) (lf 3342663) (lf 3342663))) (node (node (lf 778271) (lf 8412724189696705167388) (lf 778271) (lf 778271)) (node (lf 125907571876035) (lf 1117002666804412488) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282160193960349040712) (lf 1103489671851704356) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424633) (lf 828753600833699860) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205138888510980100) (lf 1080962875944468532) (lf 7305703376888051138596) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 7527172400960118521908) (lf 12416589989) (lf 12416589989)) (node (lf 130305886822541) (lf 9150666047623862812768) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 138002266128458) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 1008916276754251848) (lf 8781623065464292442182) (lf 3288473613)) (node (lf 16040452263) (lf 136352327729216) (lf 16040452263) (lf 16040452263)) (node (lf 729161) (lf 1103475376589717516) (lf 729161) (lf 729161)) (node (lf 3277089) (lf 7231889363602151653384) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 6641602571436743295004) (lf 50029725442067) (lf 50029725442067)) (node (lf 102816351084699) (lf 8855419042361449857082) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789635) (lf 137998776467478) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 7231889365801174908940) (lf 3424597) (lf 3424597))) (node (node (lf 123705863954589) (lf 810742498040643628) (lf 123705863954589) (lf 123705863954589)) (node (lf 113812943986883) (lf 1117002666804592712) (lf 113812943986883) (lf 113812943986883)) (node (lf 1080994217999302828) (lf 1130512369261789222) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3408255) (lf 8191327227616722354196) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90117) (lf 1138695) (lf 6125012669280108625942) (lf 90117)) (node (lf 123708011454609) (lf 112161729380396) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 1080976068271833164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929839) (lf 137999850209318) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1138699) (lf 12482723851) (lf 891802893152731172) (lf 1138699)) (node (lf 96768164659336) (lf 8486403092794760036404) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 1117018059967381604) (lf 1695823) (lf 1695823)) (node (lf 136905708437720) (lf 134704670769240) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288604689) (lf 981896878281670732) (lf 8781650089261079969866) (lf 3288604689)) (node (lf 35737416605713) (lf 125357748158536) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426865737) (lf 1103489670241091596) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 882806691161735176) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362559519) (lf 8855473085556978401338) (lf 4362559519) (lf 4362559519)) (node (lf 1876069) (lf 1130494776270176282) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 8781415867995595816972) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204359) (lf 85769020735499) (lf 828759098526138390) (lf 1204359)) (node (lf 11476967587) (lf 8043681230626878980140) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 1117004865827848268) (lf 7047028805) (lf 7047028805)) (node (lf 7584211049) (lf 1103489672657010736) (lf 7584211049) (lf 7584211049))) (node (node (lf 81000834017446539126980612) (lf 15301927012) (lf 8781559997477323096102) (lf 81000834017446539126980612)) (node (lf 837765199746654346) (lf 1080962874132299828) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040845519) (lf 1130480481410842632) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 7305541231908302716936) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 9060565076) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 15435874388) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224275530) (lf 1103472078591655956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 8191264170624869285896) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1008911876090396736) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1130493677161185312) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506533) (lf 6272568606372032331796) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483134469) (lf 1080958476085461003) (lf 7305631313796454940698) (lf 2483134469)) (node (lf 12148056227) (lf 8486529189186280128556) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 1117018059967332436) (lf 1663051) (lf 1663051)) (node (lf 1666395640378834994) (lf 138002266783818) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 253969) (lf 981886982677020730) (lf 891820490707484740) (lf 253969)) (node (lf 130303739125925) (lf 9150611980239078457396) (lf 130303739125925) (lf 130303739125925)) (node (lf 745555) (lf 1130500272620437512) (lf 745555) (lf 745555)) (node (lf 3326217) (lf 7453160220494521352200) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 1026943867054456843) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (node (lf 6510338127) (lf 1130522263658627092) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 7453151215494289850380) (lf 3350935) (lf 3350935))) (node (node (lf 87971467526284) (lf 9150485866255372320796) (lf 87971467526284) (lf 87971467526284)) (node (lf 46734412161093) (lf 918844280784126024) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 134700912672800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342703) (lf 6493974571253223391252) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 98965375320116) (lf 999900283084193824) (lf 1105927)) (node (lf 1324114368627269638) (lf 136351522422836) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 981896882577490058) (lf 8855473103149164445786) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 1130514570432561222) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695883) (lf 1026926274868150283) (lf 891820485338775620) (lf 1695883)) (node (lf 3154468903) (lf 131953878499386) (lf 3154468903) (lf 3154468903)) (node (lf 6375923735) (lf 666609718516678668) (lf 6375923735) (lf 6375923735)) (node (lf 3162395) (lf 6272631650169745866760) (lf 3162395) (lf 3162395))) (node (node (lf 1543675913) (lf 1117018059967332363) (lf 1543675913) (lf 1543675913)) (node (lf 12953526453) (lf 8043699252721969889338) (lf 12953526453) (lf 12953526453)) (node (lf 15101313240) (lf 1103478675795738646) (lf 15101313240) (lf 15101313240)) (node (lf 3457357) (lf 8781343810401557757964) (lf 3457357) (lf 3457357))) (node (node (lf 14966579355) (lf 9150611967044938924060) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 9150566955237920948296) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830516477995) (lf 1130525563267301412) (lf 58830516477995) (lf 58830516477995)) (node (lf 3187075) (lf 828759098391920660) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 810733704162213916) (lf 828750302432985110) (lf 286731)) (node (lf 8265006124671624773776) (lf 11543593004) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 8855419052257054507084) (lf 1646665) (lf 1646665)) (node (lf 7449960527) (lf 1130500274902138922) (lf 7449960527) (lf 7449960527))) (node (node (lf 614411) (lf 12886040640) (lf 828759099599880230) (lf 614411)) (node (lf 1400875) (lf 8043699249423435006004) (lf 1400875) (lf 1400875)) (node (lf 909391) (lf 1117024657037197418) (lf 909391) (lf 909391)) (node (lf 2056411) (lf 1103512765488545886) (lf 2056411) (lf 2056411))) (node (node (lf 10805715085) (lf 1035940073810214988) (lf 1071975465952804952) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 136352864600136) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120967257) (lf 1130514566540247052) (lf 8120967257) (lf 8120967257)) (node (lf 3326247) (lf 101164197412872) (lf 3326247) (lf 3326247))) (node (node (lf 102815008792731) (lf 8412526031313100505116) (lf 102815008792731) (lf 102815008792731)) (node (lf 483375) (lf 900825484228100160) (lf 483375) (lf 483375)) (node (lf 13134604255219359170596) (lf 134702523695130) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3473755) (lf 882806691430170636) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 11543863340) (lf 1071957876451164182) (lf 1335435)) (node (lf 12013854883) (lf 9150503889449974857772) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 1035947767908483156) (lf 7047159881) (lf 7047159881)) (node (lf 1657386792662138928) (lf 1130514568956166192) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112710479126669) (lf 868363) (lf 792726999885283370) (lf 112710479126669)) (node (lf 26941055131685) (lf 8486484157588052852788) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510190665) (lf 1130485978969063432) (lf 6510190665) (lf 6510190665)) (node (lf 3326211) (lf 5682263782215928414216) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 136348502523988) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 123159932829786) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066955) (lf 1103475377126588436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 999873891047030792) (lf 3375413) (lf 3375413))) (node (node (lf 18143888187405) (lf 8043618171436002656284) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 8265123235300205346880) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526599) (lf 1103478676466827296) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178857) (lf 675621314945531924) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630814725) (lf 12080021515) (lf 7231889373497756303386) (lf 4630814725)) (node (lf 12148121765) (lf 9150666019036560490540) (lf 12148121765) (lf 12148121765)) (node (lf 58829979607107) (lf 136347495776340) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 138003608961118) (lf 2007251) (lf 2007251))) (node (node (lf 647179) (lf 102263910383674) (lf 972886383511928902) (lf 647179)) (node (lf 130304007577741) (lf 1080962874132480052) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 1103490769484300296) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260685) (lf 6272586614173472079880) (lf 3260685) (lf 3260685))) (node (node (lf 85771907383428) (lf 123154362876000) (lf 85771907383428) (lf 85771907383428)) (node (lf 29140480991253) (lf 136354877866086) (lf 29140480991253) (lf 29140480991253)) (node (lf 123160269373646) (lf 137998642249748) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178821) (lf 8781316788803793485836) (lf 3178821) (lf 3178821))) (node (node (lf 270367) (lf 1035913683047972892) (lf 270367) (lf 270367)) (node (lf 46734412128261) (lf 8855355999663247949896) (lf 46734412128261) (lf 46734412128261)) (node (lf 66528037642343) (lf 1130494776941264932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359091) (lf 7969714097152671875092) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1026919680147488820) (lf 891800694129475616) (lf 581639)) (node (lf 1035923583015338118) (lf 9150422829054728552500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996941) (lf 1026943867457142880) (lf 5167996941) (lf 5167996941)) (node (lf 958549) (lf 134703462809670) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 1080969471201902599) (lf 8781623064364780814404) (lf 1433759)) (node (lf 7449468967) (lf 12885590080) (lf 7449468967) (lf 7449468967)) (node (lf 6510288981) (lf 1130485979237498892) (lf 6510288981) (lf 6510288981)) (node (lf 3293467) (lf 6272640657369000624136) (lf 3293467) (lf 3293467))) (node (node (lf 5972877321) (lf 1080990363735162982) (lf 5972877321) (lf 5972877321)) (node (lf 136352328261812) (lf 1026922976333430842) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101264032) (lf 1130511268676403222) (lf 15101264032) (lf 15101264032)) (node (lf 3211601) (lf 6272631652368769122316) (lf 3211601) (lf 3211601))) (node (node (lf 6509830175) (lf 9150666010240467468316) (lf 6509830175) (lf 6509830175)) (node (lf 1026930679425286276) (lf 1026930673317609544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 1130496976098770982) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 999900282278887444) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 85770967351324) (lf 6272631657866327261206) (lf 548899)) (node (lf 2617548835) (lf 7527109346167288709164) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 8855446073854818779212) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058031) (lf 1130512369530224682) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1663115) (lf 688139) (lf 972878685722574886) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 918833287144243252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 137999716098084) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 138004682096744) (lf 2007277) (lf 2007277))) (node (node (lf 11879587985) (lf 1117004866834595916) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 125358016593996) (lf 106114751783085) (lf 106114751783085)) (node (lf 16644833497) (lf 134699570495500) (lf 16644833497) (lf 16644833497)) (node (lf 3309867) (lf 7969876220142187741192) (lf 3309867) (lf 3309867))) (node (node (lf 120409073885339) (lf 9150395794262824747036) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362477601) (lf 918839882737614912) (lf 4362477601) (lf 4362477601)) (node (lf 1099008066820260036) (lf 1103492969715548186) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408225) (lf 7453367388276404027404) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 900814488306286603) (lf 891795196571336726) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1035922479140995116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125765) (lf 1026943867054456916) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507124990128) (lf 134701986414640) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112711552835717) (lf 16644104312) (lf 909820590197129258) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 8412724202890844700724) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396644405983100600336) (lf 1130491476527284232) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3482023) (lf 7969660047360073564168) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 1008926172627337306) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 131956025983066) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868826) (lf 134702523645972) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522869) (lf 5903624713299868942348) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 8855274910680699322396) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8486511185782886891584) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 1103489671583268896) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 6125012668180596998164) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 864790093830291508) (lf 999900282681540634) (lf 13221568645)) (node (lf 15369412773) (lf 112162266251316) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 1008926170412744794) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 138004682702958) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805003) (lf 972888582535184458) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 109963645616186) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974708232082422267924) (lf 1103500665089097736) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211535) (lf 8191047997842755108872) (lf 3211535) (lf 3211535))) (node (node (lf 98966516703364) (lf 1117015860944044043) (lf 98966516703364) (lf 98966516703364)) (node (lf 1387172460461588500) (lf 864793388674187322) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123160269275294) (lf 1130488178931875862) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211591) (lf 6493929530858903093260) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 8412697168098940895260) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 1026930672914825288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 1130500274499485732) (lf 62129454227529) (lf 62129454227529)) (node (lf 3252619) (lf 6493992585651732906004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 98963160465419) (lf 7453250307880231714852) (lf 1630343)) (node (lf 12416589991) (lf 8265006135112823734324) (lf 12416589991) (lf 12416589991)) (node (lf 130305886871749) (lf 9150621011627589025888) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007221) (lf 999910175803162698) (lf 2007221) (lf 2007221))) (node (node (lf 1187857) (lf 918844284475113544) (lf 8781560015069509140550) (lf 1187857)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (node (lf 6510288969) (lf 1103472078054785036) (lf 6510288969) (lf 6510288969)) (node (lf 3490077) (lf 8191102041038283653128) (lf 3490077) (lf 3490077))) (node (node (lf 5972959241) (lf 136347495776267) (lf 5972959241) (lf 5972959241)) (node (lf 3959775259) (lf 8265123232001670463546) (lf 3959775259) (lf 3959775259)) (node (lf 6778806339) (lf 1103500666028621846) (lf 6778806339) (lf 6778806339)) (node (lf 3342673) (lf 828753600296828940) (lf 3342673) (lf 3342673))) (node (node (lf 6510092321) (lf 8264952087519248678956) (lf 6510092321) (lf 6510092321)) (node (lf 6912811079) (lf 8855473093253559795784) (lf 6912811079) (lf 6912811079)) (node (lf 15906676941) (lf 134702523793446) (lf 15906676941) (lf 15906676941)) (node (lf 3539325) (lf 8191237155624174780436) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 1026906486007955484) (lf 8191102048734865047574) (lf 1204357)) (node (lf 2886000675) (lf 864785692092792876) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 8855464088253328293964) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957436039342) (lf 138000118644778) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 42333143932933) (lf 14630871130) (lf 7305793449980110340134) (lf 42333143932933)) (node (lf 102815948431523) (lf 1008905279020630068) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 138001997799494) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 6051162634893771505672) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 123154631229524) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 136353133035596) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 1130485979774369812) (lf 1794139) (lf 1794139)) (node (lf 3506477) (lf 7969885227341442498568) (lf 3506477) (lf 3506477))) (node (node (lf 8043492070650799079562) (lf 112160655638556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953518240) (lf 8486421113790339317824) (lf 12953518240) (lf 12953518240)) (node (lf 1099008066820014244) (lf 134700510019610) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375461) (lf 909804097522712588) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409359877) (lf 1008900880973791243) (lf 1071939182069088278) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 8412697176895033917484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118760746303684) (lf 1117015860944044116) (lf 118760746303684) (lf 118760746303684)) (node (lf 958547) (lf 134703329247300) (lf 958547) (lf 958547))) (node (node (lf 7527046280383705464964) (lf 900822189115768890) (lf 882802290967740464) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 9150593965840568942644) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473472743178256) (lf 1130494775062216712) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 3211529) (lf 6272568599774962565128) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465171) (lf 1080983766665396314) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959840787) (lf 131956428636256) (lf 3959840787) (lf 3959840787)) (node (lf 1826911) (lf 1103490770289606676) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 6493920523659648335884) (lf 3522875) (lf 3522875))) (node (node (lf 720662262378037388) (lf 8043645193033766928412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 8486529200181396406336) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 1130514567882424352) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506539) (lf 7305604288900155785236) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074183301) (lf 918833285130780683) (lf 8191102054232423186464) (lf 11074183301)) (node (lf 125906229436549) (lf 125356405981236) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439491) (lf 1026940568922259546) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056371) (lf 1103500669115629636) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 918839886160166976) (lf 122058139566174) (lf 1433745)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (node (lf 6376071191) (lf 134699302060040) (lf 6376071191) (lf 6376071191)) (node (lf 3326223) (lf 7305631303900850290696) (lf 3326223) (lf 3326223))) (node (node (lf 86871553228934) (lf 125353654567012) (lf 86871553228934) (lf 86871553228934)) (node (lf 1098979476296319140) (lf 900822185693216826) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510338081) (lf 1130493676490096662) (lf 6510338081) (lf 6510338081)) (node (lf 3162443) (lf 6272586616372495335436) (lf 3162443) (lf 3162443))) (node (node (lf 10805829787) (lf 8855446047466539712540) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 8265123239698251857992) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196226605860044872) (lf 1103490771363348516) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3449251) (lf 8191102047635353419796) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9731907717) (lf 1116991672695062580) (lf 792723701350400036) (lf 9731907717)) (node (lf 11879620745) (lf 900818887158333492) (lf 11879620745) (lf 11879620745)) (node (lf 129756131049668) (lf 1035953265735155812) (lf 129756131049668) (lf 129756131049668)) (node (lf 1693419988130267224) (lf 1130534361910591562) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 139277) (lf 1026930672914726923) (lf 8781650087062056714310) (lf 139277)) (node (lf 1071953480082866342) (lf 112163608428616) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 991321) (lf 1130496974353940492) (lf 991321) (lf 991321)) (node (lf 3326241) (lf 7305676339897124077576) (lf 3326241) (lf 3326241))) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (node (lf 137451504287914) (lf 8412724206189379584058) (lf 137451504287914) (lf 137451504287914)) (node (lf 15369789603) (lf 1103512760656707606) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 7305676342096147333132) (lf 3473749) (lf 3473749))) (node (node (lf 123708011454623) (lf 9150395803058917769260) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007083520195) (lf 9150666034429723279432) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 1130514568285077542) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 8781623037976501747732) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 125353386082315) (lf 6272586621870053474326) (lf 155653)) (node (lf 864779649745649808) (lf 11543412780) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035937878814244998) (lf 1117004865827668044) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584211047) (lf 1103512761730449446) (lf 7584211047) (lf 7584211047))) (node (node (lf 106507) (lf 12483387450) (lf 8191327236412815376420) (lf 106507)) (node (lf 101166211170440) (lf 900818888634728500) (lf 101166211170440) (lf 101166211170440)) (node (lf 647243) (lf 9150666049822886068324) (lf 647243) (lf 647243)) (node (lf 136905708437688) (lf 1103512765085892696) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 270353) (lf 1008918475777507404) (lf 1071967769371410506) (lf 270353)) (node (lf 62126769446957) (lf 126457259802696) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385289) (lf 1130511268005314572) (lf 5973385289) (lf 5973385289)) (node (lf 3211559) (lf 891813890416492552) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 98966515908636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532539) (lf 1080966172667363386) (lf 532539) (lf 532539)) (node (lf 57731139264549) (lf 765696606900404250) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359067) (lf 7305703363693911605260) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 972878684648833046) (lf 1335431)) (node (lf 12013838499) (lf 8043699245025388494892) (lf 12013838499) (lf 12013838499)) (node (lf 4899512329) (lf 9150666036628746534988) (lf 4899512329) (lf 4899512329)) (node (lf 62129856913457) (lf 1103490772168654896) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81000834017453136398098442) (lf 15436144742) (lf 8781623047872106397734) (lf 81000834017453136398098442)) (node (lf 837764100167843978) (lf 1116991671688134708) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1071978770998051014) (lf 1103463281693196296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3260675) (lf 7453115184498247565320) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 7114227723) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 868436) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275482) (lf 1130493676355878932) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260721) (lf 909801898499457032) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 1026926274868314176) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1103473178908606496) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 828744804740546580) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630618117) (lf 1116987273641295883) (lf 6272631660065350516762) (lf 4630618117)) (node (lf 15369281699) (lf 1026915280154820652) (lf 15369281699) (lf 15369281699)) (node (lf 50032947060803) (lf 1080990361923141716) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 134704671424600) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 1026922976333217803) (lf 909834889216999492) (lf 647185)) (node (lf 130303739125901) (lf 1035926877456089140) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 134702523547656) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 7969669054559328321544) (lf 3178765) (lf 3178765))) (node (node (lf 99516339626131) (lf 1026943869671735392) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (node (lf 778331) (lf 1103503964429336596) (lf 778331) (lf 778331)) (node (lf 3408193) (lf 7969660049559096819724) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 8412634117704157593628) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 8043699260418551283784) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 137999447556128) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408241) (lf 828750302298767380) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 1008905281637974068) (lf 101165808025632) (lf 73735)) (node (lf 10847144907794593103878) (lf 7527109350565335220276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 1080983764853407834) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007157) (lf 1103500669249847366) (lf 2007157) (lf 2007157))) (node (node (lf 1302663) (lf 1035933476472012864) (lf 909834883848290372) (lf 1302663)) (node (lf 385067) (lf 136351925076026) (lf 385067) (lf 385067)) (node (lf 1540282755513466950) (lf 1103463281961631756) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3195163) (lf 6493992579054663139336) (lf 3195163) (lf 3195163))) (node (node (lf 5972877333) (lf 126452897759334) (lf 5972877333) (lf 5972877333)) (node (lf 136902151184565) (lf 9150503897146556252218) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709958062240) (lf 1130500273559961622) (lf 123709958062240) (lf 123709958062240)) (node (lf 3490125) (lf 6272613637970259607564) (lf 3490125) (lf 3490125))) (node (node (lf 14966579351) (lf 1035913683316555804) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649893058) (lf 1008916274808094792) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1630363545429098570) (lf 134701181108260) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3219847) (lf 882806691967041556) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 10470121500) (lf 7969714098252183502870) (lf 548875)) (node (lf 1008911880453079184) (lf 136350985551916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4899528773) (lf 9150566957436944203852) (lf 4899528773) (lf 4899528773)) (node (lf 7449960495) (lf 138001058709546) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155211) (lf 13422878792) (lf 882806693175001126) (lf 1155211)) (node (lf 32438747504683) (lf 8265060178308352278580) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 137997837049864) (lf 5302214727) (lf 5302214727)) (node (lf 2056379) (lf 1130534363252768862) (lf 2056379) (lf 2056379))) (node (node (lf 11879456909) (lf 112157300195339) (lf 1071978764487688286) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 13690896460) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136904298930377) (lf 1103500665357533196) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162411) (lf 1071957875511640072) (lf 3162411) (lf 3162411))) (node (node (lf 120407194837147) (lf 8486313007608072929308) (lf 120407194837147) (lf 120407194837147)) (node (lf 483359) (lf 8043681241621995257920) (lf 483359) (lf 483359)) (node (lf 13134604253569890156580) (lf 138001058578458) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490139) (lf 909828289194442764) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 837764092583575563) (lf 7305793441184017317910) (lf 1597579)) (node (lf 15235080355) (lf 981879282807242796) (lf 15235080355) (lf 15235080355)) (node (lf 5973286921) (lf 119853881704532) (lf 5973286921) (lf 5973286921)) (node (lf 132507192107185) (lf 1103500667773452336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112711552868493) (lf 1138794) (lf 972878685991010346) (lf 112711552868493)) (node (lf 26941055131661) (lf 981883681927544884) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583932489) (lf 1103466580228128776) (lf 7583932489) (lf 7583932489)) (node (lf 3350935) (lf 828743704423596040) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 136347495596043) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 125358956118106) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 1130496974890811412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 1071931485487693832) (lf 3391797) (lf 3391797))) (node (node (lf 1279039888305635340) (lf 8264979100320919928860) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 8412697187890150195264) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 1130500274231050272) (lf 131407143526567) (lf 131407143526567)) (node (lf 3228009) (lf 8781325800401094754324) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9463472261) (lf 12080734260) (lf 7305676349792728727578) (lf 9463472261)) (node (lf 11611185285) (lf 102266661453876) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1117024657037197396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 16443179112) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 1080966172666970119) (lf 999907981276201030) (lf 385055)) (node (lf 130303739076749) (lf 1116991671688314932) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 1130512367248523272) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 7231817306008113594376) (lf 3293453) (lf 3293453))) (node (node (lf 98966516703378) (lf 123152416636939) (lf 98966516703378) (lf 98966516703378)) (node (lf 1387172460461703204) (lf 16107044970) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008928926708908190) (lf 1103512760522489876) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 5682272791614206427148) (lf 3227973) (lf 3227973))) (node (node (lf 6375612447) (lf 85769021194268) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 9150503904843137646664) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129454243913) (lf 1103475378200330276) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391859) (lf 720657311219318804) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 1026919677798285323) (lf 1071944679627227168) (lf 1122439)) (node (lf 11879637157) (lf 7527136372163099492404) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 8855464099248444571744) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 138001997692998) (lf 958517) (lf 958517))) (node (node (lf 1695903) (lf 1080969472745799744) (lf 999906876395864132) (lf 1695903)) (node (lf 909359) (lf 119859653066816) (lf 909359) (lf 909359)) (node (lf 5973385289) (lf 1130488178260787212) (lf 5973385289) (lf 5973385289)) (node (lf 3326235) (lf 828753600028393480) (lf 3326235) (lf 3326235))) (node (node (lf 2214764553) (lf 131950455947370) (lf 2214764553) (lf 2214764553)) (node (lf 1531963) (lf 102261695610938) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 7305649320498383061004) (lf 3244369) (lf 3244369))) (node (node (lf 4362346525) (lf 7527082324569524437036) (lf 4362346525) (lf 4362346525)) (node (lf 1026932878448541828) (lf 8855464086054305038408) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177957) (lf 1103478676869480486) (lf 16175177957) (lf 16175177957)) (node (lf 3441021) (lf 101165002719252) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235786780) (lf 6493992586751244533782) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8043618180232095678508) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 9150593979034708475980) (lf 5973286983) (lf 5973286983)) (node (lf 131957436235982) (lf 1130514568553513002) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1155085) (lf 1138772) (lf 999900283486847014) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 8855355988668131672116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 137999850315814) (lf 7449731143) (lf 7449731143)) (node (lf 16779215084) (lf 5460866824533992112136) (lf 16779215084) (lf 16779215084))) (node (node (lf 792721505079361672) (lf 1117004865827602443) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953460911) (lf 126457528238156) (lf 12953460911) (lf 12953460911)) (node (lf 16644776136) (lf 137998105378828) (lf 16644776136) (lf 16644776136)) (node (lf 3375405) (lf 8191237149027105013768) (lf 3375405) (lf 3375405))) (node (node (lf 120409073901723) (lf 102265050841116) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 8043699256020504772672) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820260004) (lf 1130514567479771162) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440993) (lf 882782499758440460) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 94567060373548) (lf 8781541974282720559126) (lf 7158066364012550996100)) (node (lf 1351717) (lf 94565114216492) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1035951066443415636) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175186096) (lf 138000521297968) (lf 16175186096) (lf 16175186096))) (node (node (lf 112711552966797) (lf 16643981323) (lf 8191327239711350259754) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 8486511179185817124916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716463577138528272) (lf 1103472077786349576) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3514795) (lf 8191020976244990836744) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 1026940571136852058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 136354072559706) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967331803290) (lf 138001058529300) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3359035) (lf 6051198665889813790732) (lf 3359035) (lf 3359035))) (node (node (lf 88521223397517) (lf 9150422815860589019164) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1008911876761583680) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1130511269347491872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 6272586620770541846548) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 900818890580885556) (lf 882790196339834906) (lf 10000375941)) (node (lf 15369281669) (lf 12080283700) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 8855446081551400173658) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 1103490773510832196) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 1116994971498381370) (lf 999917876880851032) (lf 1187979)) (node (lf 1062944631225090188) (lf 112162668904506) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308434414017740820) (lf 1130522262853320712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244303) (lf 693629116385280008) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 1117015862219309152) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 8043645209526441345082) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610177917086) (lf 1103469879702585366) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227975) (lf 7231799293808627335180) (lf 3227975) (lf 3227975))) (node (node (lf 253975) (lf 981870487788011548) (lf 253975) (lf 253975)) (node (lf 97926681115943860034904068) (lf 109958277005384) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500738633) (lf 134702523777060) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375481) (lf 7305649324896429572116) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 98965375500340) (lf 8191120070829955956772) (lf 1122313)) (node (lf 11879637129) (lf 864790091615698996) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 1080987063388291168) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 1130525565817438282) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 109960223162440) (lf 8191327255104513048646) (lf 1140957193)) (node (lf 11745452199) (lf 12885770304) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 1130493675819008012) (lf 8120967257) (lf 8120967257)) (node (lf 3522845) (lf 8781397851398063046664) (lf 3522845) (lf 3522845))) (node (node (lf 1261056276323008520) (lf 136348770959466) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 32439015923739) (lf 8486484160886587736122) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 1130525562327777302) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 7453232280287582666764) (lf 3375445) (lf 3375445))) (node (node (lf 87046201075363972919820304) (lf 8412526040109193527340) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6912794691) (lf 9150620998433449492552) (lf 6912794691) (lf 6912794691)) (node (lf 15906676909) (lf 138001058676774) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 891794097059708948) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 1026906483658555403) (lf 747680008495218710) (lf 1335429)) (node (lf 3422904355) (lf 8043645201829859950636) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964745) (lf 9150611993433217990732) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080995317645164718) (lf 1130534359763107882) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 42334217805837) (lf 15033491552) (lf 882796793409601574) (lf 42334217805837)) (node (lf 102816082649251) (lf 1026919677798547508) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 138002266234954) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 6272523563778688778248) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 125351037140999) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 14630469716) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905995) (lf 1130488178797658132) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522861) (lf 8191246156226359771144) (lf 3522861) (lf 3522861))) (node (node (lf 8043618172539944263818) (lf 10469670940) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953452704) (lf 918839884214009920) (lf 12953452704) (lf 12953452704)) (node (lf 1892455) (lf 137999044902938) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 8781559983183671934988) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 6125039693076896153626) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 8486484153190006341676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514207752328) (lf 1035953265466703956) (lf 110514207752328) (lf 110514207752328)) (node (lf 811091) (lf 134703463465030) (lf 811091) (lf 811091))) (node (node (lf 7527046286980976582794) (lf 900822189384204346) (lf 972874283515314224) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 8486529193584326639668) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1103475376321282056) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 828744803935240200) (lf 3227913) (lf 3227913))) (node (node (lf 3557007381) (lf 1117012563415990362) (lf 3557007381) (lf 3557007381)) (node (lf 12550840499) (lf 136354475212896) (lf 12550840499) (lf 12550840499)) (node (lf 6510338139) (lf 1130512368053829652) (lf 6510338139) (lf 6510338139)) (node (lf 3244351) (lf 828743704692031500) (lf 3244351) (lf 3244351))) (node (node (lf 87971467575444) (lf 864776897476165660) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235375299) (lf 1026926275271098432) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 1103500666699710496) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539307) (lf 8781343814799604269076) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221666949) (lf 918833289358835764) (lf 7453250305681208459296) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 126455917625396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 8855464095949909688410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 1130525565414785092) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 105562176651328) (lf 130854232637544) (lf 1695889)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (node (lf 5973270551) (lf 137997836943368) (lf 5973270551) (lf 5973270551)) (node (lf 3408153) (lf 7969714090555602108424) (lf 3408153) (lf 3408153))) (node (node (lf 10134634630) (lf 1080989263955099748) (lf 10134634630) (lf 10134634630)) (node (lf 1098979476296319124) (lf 8043681238323460374586) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288929) (lf 1103473178237517846) (lf 6510288929) (lf 6510288929)) (node (lf 3195211) (lf 828747003226963980) (lf 3195211) (lf 3195211))) (node (node (lf 10805829783) (lf 9150593952646429409308) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 8486484168583169130568) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196226605860028488) (lf 1130512369127571492) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473785) (lf 6494019607249497178132) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13490004101) (lf 1116991671687872523) (lf 7305793448880598712356) (lf 13490004101)) (node (lf 12416491657) (lf 8043681235024925491252) (lf 12416491657) (lf 12416491657)) (node (lf 112713499443340) (lf 8855473108646722584676) (lf 112713499443340) (lf 112713499443340)) (node (lf 206716307144808) (lf 999917872384557144) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 2214731785) (lf 109960223342664) (lf 1071965570348154950) (lf 2214731785)) (node (lf 1450033) (lf 13422461000) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 1103478675124649996) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178789) (lf 7453250292487068925960) (lf 3178789) (lf 3178789))) (node (node (lf 50031738740763) (lf 774704903452196892) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451504287898) (lf 1008908578226700346) (lf 137451504287898) (lf 137451504287898)) (node (lf 15504007363) (lf 1130534358420930582) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 7453250294686092181516) (lf 3490133) (lf 3490133))) (node (node (lf 106113677893777) (lf 102266124582956) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007486189767) (lf 981896874993287244) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856929895) (lf 1103500667102363686) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473791) (lf 999880488116797460) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 9060565003) (lf 8191048005539336503318) (lf 286725)) (node (lf 1008894837821505680) (lf 119858310889516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278150) (lf 8265123241897275113548) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211023) (lf 1130534359494672422) (lf 7584211023) (lf 7584211023))) (node (node (lf 221195) (lf 12886007872) (lf 1071946878650482724) (lf 221195)) (node (lf 101166882275464) (lf 8855337974269622157364) (lf 101166882275464) (lf 101166882275464)) (node (lf 647239) (lf 1117019159479009382) (lf 647239) (lf 647239)) (node (lf 1121531563521802424) (lf 134705073422430) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 401425) (lf 1026932871938015243) (lf 999917871512141912) (lf 401425)) (node (lf 11215908654132681342992) (lf 13422641224) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901717) (lf 1103490769752735756) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 972878683709308936) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 7527082315773431414812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532527) (lf 9150666026733141884986) (lf 532527) (lf 532527)) (node (lf 57731139018789) (lf 1130496975293464602) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391835) (lf 7453277316283856453644) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 1116978478823964700) (lf 999900282413105174) (lf 1597575)) (node (lf 15235063971) (lf 8486421102795223040044) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 1008926169741606996) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584210993) (lf 1130512369932877872) (lf 7584210993) (lf 7584210993))) (node (node (lf 81000834017453136196747268) (lf 15435874315) (lf 1071947978162110502) (lf 81000834017453136196747268)) (node (lf 837765199679471754) (lf 8265123228703135580212) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302231113) (lf 1130484879457419272) (lf 5302231113) (lf 5302231113)) (node (lf 3293443) (lf 8190984947447971807240) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 131948912214027) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 16107044948) (lf 12953460881) (lf 12953460881)) (node (lf 1558297154224209946) (lf 1103473178103300116) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 8191327221019652587528) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 7084387479601361141788) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 105560230494272) (lf 5033730115) (lf 5033730115)) (node (lf 13208364209916567371846) (lf 1130494776672829472) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3408231) (lf 7453160227091591118868) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 828753601236353050) (lf 2483200005)) (node (lf 125905692565667) (lf 9150611975841031946284) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1117019159478976596) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056437) (lf 138003206307928) (lf 2056437) (lf 2056437))) (node (node (lf 253963) (lf 102261695397895) (lf 972885284000301124) (lf 253963)) (node (lf 97318390243469) (lf 8855473082258443518004) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 138001058430984) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 8191029983444245594120) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626117) (lf 1035951068658057312) (lf 99516339626117) (lf 99516339626117)) (node (lf 837768498751226002) (lf 15435907174) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025195727) (lf 1130525562193559572) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522881) (lf 8191020978444014092300) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 918820093004709916) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 8265060189303468556360) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1103512761327796256) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457393) (lf 7305631310497920057364) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 1008905279020367883) (lf 1071957877122252832) (lf 188423)) (node (lf 15503515811) (lf 8412553066105004310580) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1117012562409242714) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 1103503967784779846) (lf 991349) (lf 991349))) (node (node (lf 1433735) (lf 105560230330375) (lf 8191327254005001420868) (lf 1433735)) (node (lf 7449468971) (lf 109964048269376) (lf 7449468971) (lf 7449468971)) (node (lf 1540282755513466902) (lf 1130484879725854732) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3244315) (lf 7305649318299359805448) (lf 3244315) (lf 3244315))) (node (node (lf 2214780937) (lf 126453166194790) (lf 2214780937) (lf 2214780937)) (node (lf 16711622837) (lf 981886979388637242) (lf 16711622837) (lf 16711622837)) (node (lf 15101313184) (lf 134702523662358) (lf 15101313184) (lf 15101313184)) (node (lf 3539277) (lf 7305631306099873546252) (lf 3539277) (lf 3539277))) (node (node (lf 999887088878043286) (lf 1080949679992946716) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 918844288368394372) (lf 9150593976835685220424) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1630363545429098538) (lf 1103512761596231716) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375485) (lf 891813891221798932) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 837755296490422283) (lf 8191075027137100775446) (lf 286739)) (node (lf 1008911880453062800) (lf 7084387488397454164012) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964805) (lf 8412724216084984234060) (lf 48933166964805) (lf 48933166964805)) (node (lf 110620845065368920025317422) (lf 1103489672254357546) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 13691347020) (lf 891813892429758502) (lf 1269899)) (node (lf 58827831877675) (lf 8412634130898297126964) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 137998105485324) (lf 6375989323) (lf 6375989323)) (node (lf 3113076) (lf 130849736343656) (lf 3113076) (lf 3113076))) (node (node (lf 10805715081) (lf 1080976068271767563) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333661712) (lf 119860458373196) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 136354476007624) (lf 1103503963892465676) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195179) (lf 7305793433487435923464) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 810733701947621404) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179869768597534) (lf 8265042170506912530496) (lf 1432179869768597534) (lf 1432179869768597534)) (node (lf 125909316706469) (lf 1130511268944838682) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 972878683977744396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 7453367393773962166294) (lf 1335443)) (node (lf 12013887651) (lf 1008900880974118956) (lf 12013887651) (lf 12013887651)) (node (lf 7047028745) (lf 1080983764853276756) (lf 7047028745) (lf 7047028745)) (node (lf 16175186156) (lf 1103503966308384816) (lf 16175186156) (lf 16175186156))) (node (node (lf 95118293049477) (lf 16107044875) (lf 7453367404769078444074) (lf 95118293049477)) (node (lf 24741897609229) (lf 8855419039062914973748) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096333) (lf 1130488177992351752) (lf 7584096333) (lf 7584096333)) (node (lf 3416479) (lf 7231790284410349322248) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 136348770959444) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 126458467762266) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 1103478675661520916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 5534689831825006821388) (lf 3424565) (lf 3424565))) (node (node (lf 1279038238836817932) (lf 8412553052910864777244) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 981890278997311552) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 134702523744288) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309929) (lf 5903651739295679725588) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000343173) (lf 837768496066019380) (lf 7453250302382673575962) (lf 10000343173)) (node (lf 15369347237) (lf 105565196386356) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 8412724223781565628506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 16845832296) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 1080966172666970123) (lf 108864000032838) (lf 647199)) (node (lf 792728653582860428) (lf 9150666023434607001652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486623812) (lf 1103492968507588616) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326221) (lf 7305604282303086018568) (lf 3326221) (lf 3326221))) (node (node (lf 98966046916740) (lf 1080987065200279648) (lf 98966046916740) (lf 98966046916740)) (node (lf 1387172460461703188) (lf 16643981418) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123160269373598) (lf 1130534358286712852) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342661) (lf 6051207673089068548108) (lf 3342661) (lf 3342661))) (node (node (lf 2080595991) (lf 1080949679992766492) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 981894675970031688) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 1130496975964553252) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424627) (lf 8781370836397368541204) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 1026919680415924276) (lf 828753601907441700) (lf 1237127)) (node (lf 12416508069) (lf 864790090139303988) (lf 12416508069) (lf 12416508069)) (node (lf 5167947789) (lf 9150612004428334268512) (lf 5167947789) (lf 5167947789)) (node (lf 2040053) (lf 1103512763877933126) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 1116998269764829248) (lf 1071964470836527172) (lf 1695919)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (node (lf 8120901717) (lf 1103469879031496716) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 7305658325498614562824) (lf 3375389) (lf 3375389))) (node (node (lf 5972959253) (lf 131948912394251) (lf 5972959253) (lf 5972959253)) (node (lf 3959840811) (lf 1080966172667183162) (lf 3959840811) (lf 3959840811)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3260753) (lf 7453223273088327909388) (lf 3260753) (lf 3260753))) (node (node (lf 6509830173) (lf 810742496564248620) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878649892996) (lf 9150611991234194735176) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175177933) (lf 1130500274633703462) (lf 16175177933) (lf 16175177933)) (node (lf 3473789) (lf 1071957876316946452) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 981870486713761803) (lf 7231862349700968775702) (lf 1106053)) (node (lf 3422855203) (lf 837764095804915756) (lf 3422855203) (lf 3422855203)) (node (lf 7047028807) (lf 8486529206778466173004) (lf 7047028807) (lf 7047028807)) (node (lf 131957436235950) (lf 1130525563669954602) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 24740957921293) (lf 14630838362) (lf 101166210678822) (lf 24740957921293)) (node (lf 90068884532267569981440010) (lf 9150503893848021368884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 138000118751274) (lf 7449862223) (lf 7449862223)) (node (lf 909407) (lf 5534653800828964536328) (lf 909407) (lf 909407))) (node (node (lf 1204243) (lf 123154362794068) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 13691076684) (lf 16174686383) (lf 16174686383)) (node (lf 136354476007624) (lf 1130534357749841932) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391789) (lf 882780300735184904) (lf 3391789) (lf 3391789))) (node (node (lf 120409073868947) (lf 105563585773596) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 8265060184905422045248) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099004218327990436) (lf 999883787524096026) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490145) (lf 7453376395475658784780) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 94563637493771) (lf 7969903249436533407766) (lf 1089541)) (node (lf 55528894341157) (lf 1080958476085788716) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125705) (lf 123152416637012) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175169712) (lf 1103512762401538096) (lf 16175169712) (lf 16175169712))) (node (node (lf 6346382602072256233604) (lf 16644137080) (lf 972878686393663536) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 1008905279691817012) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396716473472877428752) (lf 1130493675550572552) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3383707) (lf 666607518621007880) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 1035947770391609434) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 125359358771296) (lf 3557187603) (lf 3557187603)) (node (lf 1126020317460381850) (lf 1103489670777962516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473723) (lf 6124985642184786214924) (lf 3473723) (lf 3473723))) (node (node (lf 86322065875085) (lf 7379562406379015110684) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 8855446067257749012544) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1103490771094913056) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 6493947549655459119124) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 900818886352863243) (lf 6272631663363885400096) (lf 11074117765)) (node (lf 125906229502117) (lf 119858847760436) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 9150593986731289870426) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 1130512371275055172) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 900825487650652224) (lf 118759604682840) (lf 1187975)) (node (lf 1062946280693858444) (lf 12482936890) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486509076) (lf 1103503963624030216) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260687) (lf 828750301493461000) (lf 3260687) (lf 3260687))) (node (node (lf 253975) (lf 1035953267681312868) (lf 253975) (lf 253975)) (node (lf 101716973740181) (lf 864793390150582330) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843297) (lf 1130491477466808342) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 7453160222693544607756) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 9150566931048665137180) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 1080973869248577608) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642313) (lf 138001058660388) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408249) (lf 8191093040436098662420) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4899020805) (lf 1080962874132037643) (lf 765702103586127908) (lf 4899020805)) (node (lf 12416508041) (lf 9150449850652492824628) (lf 12416508041) (lf 12416508041)) (node (lf 130305886871693) (lf 1117015860944126048) (lf 130305886871693) (lf 130305886871693)) (node (lf 16645021926) (lf 134703731245130) (lf 16645021926) (lf 16645021926))) (node (node (lf 2214731789) (lf 109960491597896) (lf 972886378143219782) (lf 2214731789)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (node (lf 794713) (lf 1130494775330652172) (lf 794713) (lf 794713)) (node (lf 3178785) (lf 6494019600652427411464) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 1117024657037197323) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 981886980462428218) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 134700241584150) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 828755799320117260) (lf 3391829) (lf 3391829))) (node (node (lf 106113677910173) (lf 8486313016404165951532) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 1080973869248757832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 1103490771497566246) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 7969903248337021779988) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 1026906486276390940) (lf 6494019608349008805910) (lf 1597573)) (node (lf 6644129827) (lf 864785693569187884) (lf 6644129827) (lf 6644129827)) (node (lf 57729259986953) (lf 8855473095452583051340) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407076245678) (lf 134702523875376) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 80999653353768227677749252) (lf 15033171979) (lf 7453376409769309945894) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 1035926877187506228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 138003608412254) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 6493884492663606050824) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 125353386082388) (lf 3422773267) (lf 3422773267)) (node (lf 16174686381) (lf 15033172052) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 1103469879568367636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 891787499989942280) (lf 3178801) (lf 3178801))) (node (node (lf 8043618171440365453450) (lf 125354795368476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115221553312) (lf 9150503900445091135552) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029942616135) (lf 1130534358689366042) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424613) (lf 1071933684510949388) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630585349) (lf 94565113888779) (lf 6272613645666841002010) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 981879283881033772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118760746303624) (lf 125351439925332) (lf 118760746303624) (lf 118760746303624)) (node (lf 811059) (lf 138001998348358) (lf 811059) (lf 811059))) (node (node (lf 7527046286980775231620) (lf 918836587893719098) (lf 8781623053369664536624) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 1026919678201331764) (lf 130304007577771) (lf 130304007577771)) (node (lf 696403) (lf 1130496974085505032) (lf 696403) (lf 696403)) (node (lf 3260681) (lf 7231799291609604079624) (lf 3260681) (lf 3260681))) (node (node (lf 5704491029) (lf 1117012562409111563) (lf 5704491029) (lf 5704491029)) (node (lf 12148170915) (lf 126459138850916) (lf 12148170915) (lf 12148170915)) (node (lf 6510338139) (lf 1130514567077117972) (lf 6510338139) (lf 6510338139)) (node (lf 3277119) (lf 7231790286609372577804) (lf 3277119) (lf 3277119))) (node (node (lf 87971467575436) (lf 8855301932278463594524) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 8855473088855513284672) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 1103503965234642976) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3285391) (lf 6125039689778361270292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 98965106884660) (lf 828759099197227040) (lf 13221798021)) (node (lf 1324083581831888902) (lf 12080463924) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 927853687049044106) (lf 9150612001129799385178) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 134703328591940) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 105562445086784) (lf 7969885260326791331908) (lf 1302667)) (node (lf 401455) (lf 126456320278586) (lf 401455) (lf 401455)) (node (lf 6376022039) (lf 1103512759717183496) (lf 6376022039) (lf 6376022039)) (node (lf 3490073) (lf 8191075019440519381000) (lf 3490073) (lf 3490073))) (node (node (lf 10604437638) (lf 1080989262411497483) (lf 10604437638) (lf 10604437638)) (node (lf 1098977826827436180) (lf 8265042167208377647162) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1585320401457315872) (lf 1130494776001740822) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342667) (lf 7305604284502109274124) (lf 3342667) (lf 3342667))) (node (node (lf 14966595743) (lf 1026906484061798428) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 981894677043822664) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030076801099) (lf 1130514568150859812) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506553) (lf 7453250299084138692628) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13490069641) (lf 1116991672963498036) (lf 8191237164420267802660) (lf 13490069641)) (node (lf 12416589961) (lf 8265042163909842763828) (lf 12416589961) (lf 12416589961)) (node (lf 129756131049612) (lf 9150621013826612281444) (lf 129756131049612) (lf 129756131049612)) (node (lf 206716307144792) (lf 1103503968992739416) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3288473609) (lf 109958276907019) (lf 8191327257303536304202) (lf 3288473609)) (node (lf 35737416622125) (lf 119860189937736) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769429) (lf 1130500272888872972) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 8191120055436793167880) (lf 3195173) (lf 3195173))) (node (node (lf 50031738707987) (lf 8412490002516081475612) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451504222362) (lf 8855464078357723643962) (lf 137451504222362) (lf 137451504222362)) (node (lf 15504007331) (lf 1130491477735243802) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 8191120057635816423436) (lf 3539285) (lf 3539285))) (node (node (lf 123705863938193) (lf 105564659515436) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007486173379) (lf 1008918473160163404) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211051) (lf 1130525563401519142) (lf 7584211051) (lf 7584211051)) (node (lf 3506559) (lf 1071938082557460500) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p39008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196c949916f15e94a4e32386570d22297c57a8369169e4a4c94bc2370b2a2d0294ac1db23dd4a4e336834d0e661d243f09118a52309fc13e8d89055636020f5c10501a607ac25951bd83c246f2947c08f0d161a3409281b7033d4a361b18a5ea3ef042c8fb528b82ce058c69091ef19cd4a266c385e11b2944e689c8caea50f1a4425192858c6e186a941c6570c9e4a062df861ea4ff0ea400a527d82ce32fa93dc493091e499293cc109246946c606c80df2361347693c8d1d19ce06946764d1d8356069c68e52799a4235fc0d48cf09a4b34940b08d5aa4ef185c30f8621090647fa92ac7e30e19373e6e7925519f549d6345917124e7059c6b752718d1638548b88e12a4df0e44186526d84361694132526b8fa61c1a92bcd6124ae34b2934c0ff01f2328a6e7c2b1055a373a35ec7d30d79499e2f08dfaa4cb37ec8b88df8a4c71a2c27185551bfd498608380d2a4bf1fdc39a525d9c26496e2718e16a4b3040c07f8cb2a4af058c65f52058e1e48141845255855633d2929c04f22bd49465a68605168d493e6fd85a51cc549363f286c6a37346e4184524b9bf2167c70152498b4a168473652478d16360c6ca85a522e23642896c6430d1e44b43e551cd8c8647343cd5245a2b2162a921c057016d49063f2870ea407480c383523f80d2487291ec49f241d48ee36887e30d8948e602c80baa46f03e41588308a46b023402680b697031a342ff8b808ea3013402781c08d3b00e4354807904c21ae4009869d0ea20fda919c491092a398a918c7590d5b034c35686da8d531c0c384869d0d521ae43ab91fca45f1b54069522d820e0b84346868b23f2361c7098cbf092a189c6318b8302fa1a8e06986d10daa1a7435186b90eaa47f68fe8078a457034c1fb86d524531f4c3aa522785820a8a912c7090f1e1d5a911c06900d637e2910c261243f0844153521d8436098290dc06f02bd48660dc8204a42f00bc1535215a3de36b2909c68b0922125471591711c4d4846078802902b546f604791bca41f1a2c2aa520da2e239a2905cd9122e23652900c107091648028ffd1ff01a5482604f8307240f1b1c902c7e50e412efe5e08609177d480e3e986d4a403034c31391ff8db20c2c393c6a90e4d47f600483f6a3f717846b851f9810e02246c351f5a3ea375a8fbc08d037246c28fac2ab1c1947ce04681a3034a02dc02a8d248dd31efc37451f18d1a08a415351cfa39e1c0a8f7c1b523ad47b63f18702a3d71f9437251e985ae479e11182a6a3cb126c2aa51e38fc61d428f0c48700d6074c06986d10d3a1da48efc53d0965477606991db8dca47663f286d2a3af1a3434591d5811e06728d9d1b3034e023468b51d382ce35f28e8c12302b1473e3f186b8a39b1fdc3e551cb8a3e39ec8b884e31ce147260778554a2a7024c8a951c78d521c228e2c5710bca1ade35b87b2a3871fe43dac7eb0f69470638480d30d521b628dec68d0d1646f28dfc21b04bd46f609581a0a3770c1c8dcc0d3236f1c7c3f186d0a36b1a2c08383070e3e1a7436880d3090a121c3e351b3834606940d38d4f1a2e46c602a80b6a35f1a2c249848f0f8f39c48b88e7a8d671acc3e351ad84a645ba8d5c68d0d1646a604781a0a34f127c2aa422d8cae193c2dd422b845608b433151a58cde0da4342467f89a21df433f86b58d6a1f7a8d1c07f087946860f7855ea33f02ac2405133877e1202357c6af0fd244ca396c7eb0e591fd63fa86b78d6e46763f3868ea33746443c951998cde1a128cbd1970abd1e562af866b097e1e548c784d08ef319ac358c7790d621fb63f6868ea32f1ddc3f58792a32b130c2925157869e1cbe34791570e5d464e3a291918d5e1fa434747cf8f9e190a8c7c7db0ef11b7e35a86dea31b1e343cc8738a3171dd48c4c7f70f09461e3c287f70fa946163378682a30708042b551818c861e243ed87ce8f031fdc3c0517f8d1a0df41bf834305410cb63ed872e86330cb418c80f08b0300bc0188580a2fb08c417b82a0a2f7195c3248694a2f30bd41505177879e00543a587e30d3545d633584ed097e133a8b9c01b00620f9a112c22504460e0289dc3b5227545c60498499076a11928b7c67306c60d6a60fd16f183e17142e88c20983f30942e38c1ea2df307460d85cb182d45b68b184171e3545ae003800105ba098418491698e06459e3f1871e87031a341c0516581ba03b410351638856105478f516180e610028afc06d021e02028aec33d06b5456e07180e900694566347879f22af1f6c3f64227844a089c331515580e612642005153893611928a8c3590291453e03986830cea10228a6c62f0c6e0bcc25180f0a297077c2a65149890a12da8a3c10f00da10e4040420f8246052a104c20f01b20822344c50d0d1145163378688a287044c19751418ea244fe3f18768a27b0bcc30e513b8126126422e513999a2147c66c454f8ce6094c2cd454b8a9e03b42a5424984b6092401a51378fd21abc3eb867ea26b142c33f51338cce1a3a898c4470a4644be3478785225b1fdc3f3512b888e17a2894c6670cfa162c3eb879d8fd61e72893c2b3224b1a3c38c87c90fdd448e32c864b224317dc34a511f888e14a288ec5b52221446e3fb87f4a233199c27d867ea22f04cc0cd511589ea13bc61c51138cce19fa888c22905ea09aa887c53d0986148a33dc6670cf5) (ReplayFast.packedGroup 6 0x77c6ff927b01d635ac6c18087038a03b406f80650d161a349888e070c3618849218deb054e0a8c01982a908ca37ec28f9313064637bc07f82df23fd4c4e3458aeca487059c6d381df1bfe35ac6c1868b0d1a0dcc921854516a9490e07581671b4e0b9407693111c0e186c31081df1bfe49ec0fb92431bde0e5c6fa52439ad6360c04381c501b2037c03280ff23fe0aa415682ab19ee490c6e5531182ce369c0ef930f8d2e37fa8a8c05b22a14c361b9838ea6171af43915309875a1002983c5570a954c162ce861ea607387495f8de8a603187c71c52ef8112022c97a51fd99e24a3c6904d6b9ad6076c0f191fd25dd4bfe07680eb091a12447348e8d25fb16d430f52ad8bc239d28fecd6b255a076c8fe81671b4d49ee345927aa5f70bb470e52f987260c3297bc68b1bbe45c42718ddca5eb138c93851fda3fa35ac0ed868b02ce36ec8b884e31b7147f69618d6b02ee06740ed91fd0bc2059c6d452f39bd209bc72951fd9ad6076c07680eb23fa187c27185b502ce36e28fec1671b9135ae9568177033a076c0f191bd038a01946af8d571aea4b0c07e92db1ac2022417280d30da21b543f187d30d721d546b58d710bc247f46be4d6b81da03ac07280df00ca1a2c8b884651ade00cc1d183af04d635ac2ce92e788260fda8fec0ed01d6019430f85b50b3a35bc6bc841f23f94b7e2ad84b8a55b076c0f191bd038a03ac03292ad1aae35d407e82e925b64b9c96f80d30daa1f4c383921f81d6037c34691bf04be487c6b052e7a37a4ab417481db1aae03f4032839d1aca0e4c4449290a55b076c03a92e7255a03f492c8daca55b076c0f191bd038a019417492ad02ce34846e0928f19e2021497892b18e121e3c95852f181d6037c34691bf04be487c6d452e783b6078c97392ef82ce3702976d21f1c2d4bae0b18d20a5d3125c8d752e78a8a4b9a901d20304c54b9e0ed80ed01d61a2c972869715da059c194861b1b914b96345868d070a2b62971cdbb22e236e2970cda9257e368a948d1bd03b6355c1c981e31aea4b6c0e280eb01a61b443f1871f061a188494852df811202146b092dda59e33aa96dc68b091e124c6b891711add476600a80d323b21a7a389c78f0e254b663468dd31c1602448f352d782464b52969d2d31b3d4afe11192bea5ab01bc0f2815aa5a70dcc70e52d188ca38aa966c1d1010e4b323a6c7d30e991d663a18758a59f023434682bd05454b361c781810e821e3c37552cba476034a964c6d301a5476e1b980d323b6060289fc0d3227e12ca963c0d3097244fe89f86d0a58b0dcc70552c381224a8a960c3d904914afe346809105760a92956c16325594a3632b864f25194af61b98180a5770dcc14852b989864ade29e8524a56b0224148467d8cce19f2959c2ef054d4a8e34692a2a5631b64957c48901a54ab60b68d56a5571dcc3a186cea5531c4c953c78f0d994a96046810d058e490a356c6ad0ee54a8e11482f5054d4a8609e814113994a663c786a6a52346f407681e30c3648066ba86971af947c633e87e98d1e1f5c3f587e8a2cf006c02681c3033d19fe33384c10a0e19fa35ac6b50ef944de3fc87878fd61e1a3ecc7db0fb1443636c80d28eef1e0c3cc87fe8e1b1fac3bb428d86660d3a0cec28d226e067438648418d224a120cec8410d16195c32786910d1a22ac505929307320e741b481db034206748f7802f04020b4c16b82a704de093c07782f70b761544318868b16622d3c59c8b41168e494429f85c7221922ae1c892988e1b1a34386839125211c361468a0b226e362416f869125260e644558d8723f24a841688d8304fa086c657829301fe1c348b38306915744dc8f88d89051a0bd417b8d831b3e01a495182df071a22ac90052938d1a4a4a951cd9f1b121a443468633253f189c5c24a178d1a285c1c28a1ea3e344dc14691f1253e360a8f8c84123e24a863488a0b05a209bc6c6529f851a44dc420929907224a7a420c691012202341698840a53f44dc6c482df051a4a5c38187e30e3e041c183529d9b3e4a6e34b8d98a5331a34948d29115c14a5e034868d237e097c90f8d86a5274a445ab5137851a44dc948831b14154a461c28af4a51b16ec2df84a10c350a3614691378d1a2b8289ac20107391e16199834d8cda0d3239ac08f0d1a0a94151802f01d646aa146c28d226e1cd43fb872b05521a3489a8385251a1e140478af507320c541518e0c8f0b0aa43468d870f0a024410882a4a51b191c32b869115ea4a34336834d046a4a5a89ac28d226944de1468377226b0ce41998785070a44d49468af4a26b023c323868b0cb61a3457a8a5f07360d740ed812503411e16154868b0d1a361c04882a5054600cc11480ef05b20bbc17b84651b0636246cf8d9500d2097c04584910e121e3c36c8107071a034a146c28d0f0a0e1489a8d8d252209bc13c8caf1b0636746c4806501fe46fc38187e30e3e18a418651359b02363432386570d22165457a8b41046e4a323c2c08f06de1a2c34683850f0a08d489b827915ea4a341b4839d0cda2d3c0ed834d033a1ccc100874916721f8489a5137811e191c345864f0d1a2bd41cd81db0d0a06745a782010cce2ce4285c50b0fcf44dc3474785811e191c345865b0d1a4a4c1ad8a5f16622bd4336839b03b606741008b390a7e1a3c3f387f70f0a14942608b24a527)) (q (ReplayFast.packedGroup 6 0x3b4075861b03d20e745e0932725860b7c6b591f9038a01948da8d6b02aa4b0c8fc81c500ca181c8dd5327860a4a4c07680eb0c36055496185ff1c3a0aac9794bc183d2055407680eb24ea186c1ce92c30d1a4c9c1c98b5917820a3c70e927d8d2e49f2994c1e522d14c9e0aa92c301da03ac93a861b05be07a41ce8d6b038a01941c991f90d1a47fc5ac8bc10c164b4a919d2331ce2123473d52e38da2034a93ec0751c2e079493e8d60a5b7001c03c527b87260dcc50752758d2218da8b4c1671ac105560aa81dd25c6369c07e8d6b1b06021c96d81c500ca45a46ff927b01a61b443f1876901da03ac93a861b0c42380c976c55b085e12e2971d2db01da03ac93a861f0b3a05540ee91691ad601949718d991b82021c07e92ed264303b4075861f0d16195c32785bf22e2121473a52ed838a034c36a87d30e0e03ac06f868d2382487497652e3a5b603b407592750c3e16740aa81dd1ad6071406f80650d161a349718d7f01fa482c98e82a70066084423291c10116365298ed1f91b0e4c4610d91c0a4171a2c247849324154b8e96d80ed01d649d430f859d02aa07740e280650d16021c988931702024704247849325c54c5e07580df0d1a084410d9320a623021c96d80ed01d649d430f859d038a037c03286570c9e1a3407e85bf07e24c44108821b054e49c42479203a406034a988c48923814b9e0698393236f46dc18652e1883212e296ec37316e54b6e17480ed01d649d430d80df0d1a0b9416f8deb1bde4ac618f82a2a4eb49d4953c2ed05d2381a93ac10102aa07748b48d6b038a03ac06f80650d1a49d47038d9f1b923a348d7808701a61b443f186b90dfa4a9c70e82a70546084411182a91bd200f48e08079047a172474952a79ad6367c04381c500ca46bc06986d30fca1c3c37280ed01b2037c345837304360a4415491b3030a147c73d917108c211947388467075e398420991e0a4eb04048b48d6b0d161a5c6ff8d9924ea385c1b992a709221254906d20d1ce94a9e93a8e17043635ac6cc8087038a03b406f80650d16034c36986d50fca1f4c3878755052e178473a917108ca39a41d183af0b4a4a5e9738e5ca4eb35ac6cc8087038a03b407580e501be0194345868d054e00cc108822308ca378c73a803d09224704069859d0b4a1b4473487e30d724c7290fc68b0d1a487a921c5e116ed487e6dd83730bc2147c5bb4155a2d205546b581c501d6037c032868d1aa6357c6ba8087243e4b6c9218d61054e00cc93a8d7d05d64a5c8e080ff01ea4b746b2529781da03942ce85a5081235ba93ac1551ad6354c8b48d7501be03b434680eb248635846af82a325b6487c04381c500ca187c30d859d0202470416e831f1ac947068e08260a48705548b48d7525b6357c90f8d6b1aa6021c0e280ed01d6019417192431afa187c2ce82610e121e3c36c810101a5490e0aa91690d2e35d28b4c15503ca357c90f8d6b1aa6021c17481df1aae03f432781c501da03ac032868b0cae45a445592e5248635f430f859d04c216fc38491710f1e35c436c848501a5490e90f8d6b1aa6021c17480fd038a019492187090f1e1b640698449092a49d46b8524385d209842d08d78a43f03ac06f868d0422086c1538d60a2d301940aa81e51ad6354c6af81df1aae03f404382e9038a03b407580df0d161a3490f87090e0e1e3c3e986d90e7a034c1c783731ac20a9c0198465090a35c20aac1c501d601940b3924326220ba494b9169256203d40aa81df262e4bc46788707259e1f4c6d4873d261905560aa8d6b03ce4b8495353258d2e3872970c68b0a82151498981fb16554ac694b808705d205546b581c500ca4b840f392a7264e084c958825ea5c30714174929700ca077c98b92f10e121c1c3c787d30d821cf41c7837325c200f403c842f1b894c7e3458491092a4b8a953cd6b0d1a079c7258e31072e4c4c9538ad0a2d3059c9219311252e0ba403282fd01fe45a49929317263e3a3298bd29703be0e74989931715e94c7e04382e90d161a349948e1706e62b6498f8ae0a653071407680eb01be1a2c34682a7054600cc15484652376124473a532580ca0ba407f9169252e021c6b581c501d6037c99286970d1a46d4969931585520a8a8b4c0ed01d6187c30d859d0c4245a4131529785d235ac07580df262a4a5c384878f0db21b046b581c500ca36740808489085e034c0018078a64f03ac992837325b24c9c1cb931302f614fc4cb81f915dd4c9e70692bf1bad4c96345868d2647151456c5169a2d20c32990c2a71b514c76201840b00f11f363f587cd0c854c4692181671ad6019417492e511564c4498a8087262e4c7471880ff263f071407680eb0d164c7c13187090f1e1b6406984490c1639d4746917125054c7e07680eb263d4c7617480ed01d6019498e878f0e12098c98fc59d0c12187c746531d80ca1b0472582791bc63a2401e842f020201e2953c08705d203ac06f80650d1a0dcc0bd8e17054e0a8c96782110552344412f80f50072027c9538708a62f0ba498b531b84360dcc98cc2a905214c5e0ef8087263236e40ef81c500ca04042439316a633077c04381c500ca1a2c8b88dbb0892040498bc0d30daa1f4c38392f0a62b36640ef8d7ea6231514972524382ce35ac3458d831b4e077c6ff924325ca147c6fd917109c637e2921c1671b4e) (q (ReplayFast.packedGroup 6 0x4bb47364cf5a4e2147c70b4759a3a61d6426f8d6b02aa4b0c8fc81c500ca4bec06986d30fca1b943878d3919ea07740ef92011a0a47cc0c09333001e046c08e82911a360aa413691f71ab60abc67551f383be07740aa92c323e548068fc91f3030e047490051f386e64cca682c1a31ad6055496191f923a60714032875925f6034c69c8cf503be077436987e50e1e1b9426f817b266634148f9826d25d64bdc154829124fa08546ad52f781da036406f868b0d2202dc05e801f00b2119423d52eba68a138c67551f3812a06a49a284e31a3534160e281551ad64b0c8fc84df23a61d6497d806501a634e467a81dd03be4ccc99886d30fca1c3c07680df0d161a4413691f326964d449a6927d055246c4682934908fd49f66b58155258647e41488295042a37a46f185e125ed47ce01c84191ad6055496191f923a60714032875925f6393e0698db58da21f8c35c80789a731d646b580ed01be1a2c99f8465265e0ebc6c74cf582aa4b0c3ac8cf524fa387267accf51ad6055496191f923a60714032875925f6034c36987e50e1e1b9426f83730302003c14882a91c9d3476233846099eb35ac0aa92c323f2474c0e280650eb24bec06986d30fca1c3c37280d901be068c6da8cf51a3a47cc1b99331030e003c08d82911a720aa402c80b6a3e736a40d28d2c99eb36d46b58155258647e48e981c500ca1d6497d80d30da61f9438786e523e60dcc0c3800f05220aa420c8cf4a3e7068c6b58155258647e48e981c500ca1d6497d80d30da21f8c3b480d901be36a420c81a719f6015405c846703de12ca6dacdb50ace07948f9934f25d6355a9a7c1a502ce346a8f9cdb50ace07942ab8155258635ac8fc875925f6474c0e2806501a61b4c3f2870f02f6137c8f9934f03461b443f1876901b2037c9a5935102ce33c420c80b908ce12ca6dac68b0a9636d29a8cd6119d6356c8d89319842a4c629a7c1a71b52368c10a82af052136d626f87591ad647cc0d181e71b6a06940d3934f1a9e1a5c6a3534f89be0554323865b02464d2c0a4827306b54d3607680d901be1a2c23080b91a16147c688534b82aa4b0c3ac92fb23a635ac8fc81c500ba01549988d049b6b0554961875925f6474c6b591f9038a03b406f868b1b9236a46e09331243e36d49a4c3af08c947ce13681549c9f33d420f82731c9d33d66b58155258647e48e981c500ca1d6497d80d30da61f9437286d10fc61ae426f80d904da01e40028039007a06046d191f319e94cc60329330a68f019401b8078a68b35d46a38d11023a06a40c0534389c635f29a0c4e31ae14cfe0aa92c31ad64cf60ce92891b3d4cee2f08452a6731a5c73d53378d2e385a99ac37122594ca60aa92c3265149f693e8da8a667496c6b052fb85ca4bea998c0d3265f1b443f186b900ca4a5e01f841300f1474e3ac849509263a340ef81e523a637223acc48701da03ac30d86210c3e16740aa8d6b258647e40e280df00ca1a2c3ac8e1b05ca1064069932d0daa12d43e984670eaa11841fb83a91cf11d6607680eb0c3e16746b581552586037c032868b083e4cbc3ac929707ee138c1d183a908ca35c40ee8dbaa52f47e40e287550fa61b5406982e51b5207742718d608eb3019406f80ed038a05549618d6b23f203ac30f859d083e4cb430d8621252e077c3ac8e16a52f4cbc03280df01da07140aa92c31ad647e4075861f0b3a107c996861b0c4236a43acc2e50972034c2ab86db0eb24a5a997c06501be03b40e28155258635ac8fc80eb0c3e167420f932d0c361884345932f0972155c94b87550fa61b5406982e50a96385a94bc0650d160fdc1d4854b252d4cbe03280df01da07140aa92c31ad647e4075861f0b3a107c996861b0c424b7a996c68b0eda1dcc3e987430eaa1b6c1fb80d307460ea4172932b88ca3852993c55b258d4c063f18769260e12e28e5c6bd0ed9137e26f80ed01d61a448e59213250a38e28e5c1552586137c70582e51ad636241b98c9923f2071407680eb00ca1a2c34680d30da61f9438791cb1c4e45c471592fd1c7217845bb82970a424bd610f821d22594b4617283730022004c0c3844b052d472e6b58155258647e426f8e0b05ca071403280d30daa1f4c3aa80ed01be1a2c71a841f23960fdc1d183a925a1472e07680eb0b3a167c98044df81da03ac348928509bd46be74484e31af11a8e20f860780ca1a8a26fc4df02aa4b0c16f86071ad647e40e280650d1a46bc97980d323961b546bf8da9073a1f4c1b98b570eaa178499352f389224bd28e5c1df0c0e055496182df09be46bc6b591f9038a019406986d10fc61c7c34b8e171c9609bc8e58de2a35f35ac0aa92c323f207140328dc91c3a077c74691af01a61b443f1871f25e6472e155830689bf055496182df0c0e35ac8fc81c500ca1a2c26f8d9f1b924b4c0ee81df1afa3a3408e91af01a61b4c3f286e52396061a26fc0651ad6055430392c305be47e40e288ab09be178497a80d30daa1f4c3aa9327a5ea03b406f80650d161a5c304929703be36ec8b884651b720e8c1d783f7082636d294bc0ed01be01943458e7522e2119473483a3075e4a5a97ac68b263e125c99344dfa3f207146d48d87192e122c0ee81df01a6358470b86d30fca1b9497a811d0a3e177c0c3837109be44b2993c49503be48325e0d1711ce9181e1c9927502aa) (ReplayFast.packedGroup 6 0x3c4192863682fb05fc73a817f094239a420c83a901ba038c242810102fa021c03281d11782385c17280d30da21b4c36a87e30fca1f4c3b4870f0eaa0fdc2ce86170c4212d4233844708d211ac14a8e5d1a220aa491c4bc180ca1a3495182a71bfe088c1748bc11bc535ae07f80f519fd347607f84930b461a8a0bfc17f05f20b6407780e10a3e074c043868b1a3a46cc8b8846108ca119c1d791df0b3a185431081d3010e019408084891ad6034c72b86d1084a1f8c8f9c7690969477e0e9808700ca04042448d6b262237e28d9c0651bf604042448db58436034c36a87d30e0e097a68ec17f05ee039c28f81d31a3905fe0aa868b0d2205fc049849d08c2119401391fa82ff05fc17291f30a3e074c0be808700ca49f408e81010912034c36886d30daa1f8c3f287d30d721da4372870f0e0e060493f810101c603742508e630832477c8d9829082ff147c0e980870d1605fc6da8093093a009c23252ad855a49ea8f9c06f02fa055434586911b6a0b948f98093093a118423291fb81e20ebc8fd8480a3e7147c0e9808700ca040424480d30da21b543f187d30ed21c1c8f9927f8c36187c310859d24e6398c97e921d1bf549ce2448101083214f425c51f3810e147c08081d300ca122406986d30fca1c3c37286d10fc61da435c806f02aa038c06e84a11cc610648ef82912366060408b815aa3bf019496d51b383461a4415491b3016e02f402c847aa3671224685809d23bd36d628f81d3010e05fc8f08d1d9a3a49c20bfc68d1c2a122404892a3054e341410891b282fb05f40bf8db523e547ee08688409b6b147c345868d06e636d40128021004e039c07482a7265547ce043868d06e6385c04892a305ee47841538dff1cea084411182e91bc600f40328101090a4704069859d0da6187c3f284a10d3e49fc7344db58a3e05f4043868d06e636d467a809125460bdc153821123664786346809105ee0a9c019868b093a11928d9c0651cc637ec250810109120ba430f91b18b3a47026dac37302fa3476249851f010e055434586911a3a3416032868d1c2a024495182f70202341268ec093093a1184232846700660ebc2408d1d1ad7021c080841923c1347634682d905be03c4153810d1c15341615384191bf6088c1748ddf1783034c01e8db482ab04040aa4759a6863a3226fd2e91cf505560aa8d6b01da03ac345875909be36448b892fd267d137e3ac8d6b02aa4b0c8fc81c501da03ac0328d1d09be07740ef91d31782034c36987e50dca1c3c3ae8d0525fa1a2c68291711c7e4bb46eed2f31af934166b792f31c25137e68e87591ad6055496191f9038a03b407580650d161a3468281e523a64ab426f91f322e249cc6ee86e50fca1b4c06991fb06e62ddc0b3860b1b9137761b9818489bf4ab468e87590d161a3497584df06e62ddc30591b089bf4bac95680eb01da05543ac8d0523a6079468e84df1ad64b0c8fc81c501b2019434580d30da61f94372870f0eba46cc6ee917125db4bb4979c11d06e6061a976cd7125a24cea6eec3731bb94bae9398d04a55b03ac07681551a0a4bf48f94d0582aa341407580ed0eb2474a682cd0502aa137c3ac8bc11a3a35ac96191f9038a019406986d30fca1c3c37291f9038a4ab40c283731c7d4ab60e280d91c7e46cc345868d06e637745bb91710d2e4ab28d9cdc923660dcc1548187001e0a4271fd3251c2d34160aa8759178235ac96191f9038a03b407580651a0a1dcc3a191d31a731b6c0694d1d8eb2137c6b58155258647e40e280ed01d601943458d3903be474c67a8bc101a61b4c3f2870f1a3a38fc8b89169257a4ba634b8e74a57b0dcc2f0851f0a420a5c64f92f4a4fb35d428f8d70a2d33a3428f87c69c7f09cc71f4d1d9ad6055496191f901d603b43ac8d3923a6071403281df1782034c36887e30ed2037c345861b25fa18847368e69085e147c25a8d1d1cc534e63ac815501da03ac3458d3903ca474c8b491f322e24bf48fd816724f947ee6be84911ae147ce0f291f2a3a70b949618e1325fa4bea8b4d1691a7207943ac8d6b02aa4b0c8fc81c501da03ac032868b01a61b4c3f286e50e1e474c8b892fd24e64af40c0800f023a0a5c8fd8d7ca57b34e41b9927382aa4b0c9948da8a3a735bc709811d257945a669c81e522d2474c939527da5e63722939c759091646c624287c68d431f4c35051699a7207940aa92c323a64bec69c81e523a605ec0d1875909be35ac0aa92c323f2071406c80df00ca1a2c06986d30fca1b94387875d22d237748b891b11b9236ec96885e1089e0a54233809d055202f467851b182f6068c0f284df1ad6055496191f9034a069c0b38d1b19d64a949a84ddd834636e40d281a71a7a342495291b1263237728b4c155258645a46d451d38eb2055407680eb25fa474a8f9c75923a749cc6dc4d3982aa1d645e092c319ea35ac8fc81c500ca1a2c1b982e501a6474c36886d30fc61f943b486e50e1e34140c0800f052e34e47348e8d22e24ab269cc7591a712f0607680eb0d1647cc9748e6925fe2f028f9d2fd091239a28e9c1a302aa4b0c3ac8cf505ca0dcc6b591f9038a019434580d30da21b4c3f187e50ed21c3c6828d391cd23a346e09171034a069c73a8d471a2217848d882a9052934e628f86970f8f1a2c3e34d058eb2055407680eb0c364bf43108e691b72)))) (q (q (ReplayFast.packedGroup 6 0x369c2fe92dea5bb159c0bc868b0d1a3a346e493430ab64b721fac179010e1a2c00883a907ea060c6dd81ef18a14d5e3f1876926ab150425c53538832121c0aa9355254e4d4c04381d100ca034c36987e50dca03bc071817902ee1a34900875917820a9c2718211269a357a9aac1d101de03a40718487010e0554032868d26aa034c17282e91bfe37ac27182a71abe00bc0ad5355893a121c0aa86d30daa1f943e986e50eaa34148fd91af26a703a40af51afa35e168c6ff84e31abd34160e88179010e00441d4818706e634129a8c68b2693024c2324b83970218145c2421f8daa1f4c3aa86d10fc61da420c868b23be16946f7854b0c4e087a5c0c68d17022e0a6e5d349010e01946e58e2b2697189c8dc534985c20bac6f7522d80ca01d47058deb0b4a48b29a3c03908d6028436387e50ed64a8a0bcc10102f14c1e2f08ae0a5fb01c417880f0a503387495e8d16843b195c327928082ff1b94387875d043905e6345817902aa47940bf52f381261a2c23283af004e118434882f125e603c20bfc17902aa1a2c0bf84830aa94b8617c92fca50f0e4c5ab51c98cae193c179861f247a16fa0bfd1c905ca07440bc808702aa019434580d30da61f94372870f0eba05fc943821d26a54a1e0bf817902aa1a2c736c44f0aa9324e34581550aa2155c17c9287191f0bc497e861b0c4212e42178e6c919701948d8444f893e128c738417fa3920b9404381d100ca034c36987e50dca1c3c3ae92e1043a106404381d100ca034c36a87d30eaa1b443f186b9052a05fc8fd429580ca002403c421f8aae12e210ec37305ca0744043868d0a424b442f0844f052e232c14a8467001e085410f821d055206040d1809d225a323c6498057017d4b860bc869125c24c1c9a38e7b09464d1617c9284a60f4724172808703a2019406986d50fa61c1c9838dfb243a168c73c52e1a3920b9404381d100ca034c36887e30ed205e40aa868b268a0bc49a38e7b0946186c2a886210aae4b829a3d1c905ca021c0e8806501a61b4c3f2870f0da21f8c3b486b906e605e40aa868b0d1a10649518467088e11ac9a388cb052a155415480dd094602ec68b534587e205e432b864f260e39ec251928185e64a02983d1c905ca021c0e8806501a61b4c3f2870f0da21f8c3b4837302f2055434592a3088e0a5c2aa821b0946381a951c68b08324c1c25951c982f24a8c8e449b7872626da951c68b02aa47928e4c17902aa4c949a292a305da07440bc808702aa019434580d30daa1f4c3aa91c92586385496d934aa41f055490752dba5864b6c8ef51c9a54605e49a4935123914d4e8d38e62a39305e40e880872392055434591a71bf14726176806501a6055434591c901221a3415382110daa1f4c38382ed00ca097a9a8c2ed010e074403280d30daa1f4c38383f11b9637ec92782629b97021c03280d302aa1a2c1d493512392024436987e50d3e1b443f186fd010e019434682a3054e0aa400e802f0422088c6e5803d002a08ec08d8349029e34a29a8c09100ca0554345868d0b4a155407782a7269f08448e0534d80ca4c629a4c2ed010e074403280d30daa1f4c3aa81550d1638546f593492697469c70953498b4a477a951c179264a05549519345a47a48ca951ce1d01224a8c95381d1010e0554032868b01a61b443f186b9244e469c7385227883202440aa80650d161a3403c8039007a155468b8de901de489a9a1c6d50fa61c1c70e80912546381c95380652606084c12f533f82b235f2997c2df05d237ba995c69126530bdc942522180ca1a346fc8e1301220bdc91053258d1605540be46078d1605f6251855482f305f42a28179259e181a98cc5a523814b3e080808703a20dcc96753118d221a3431386330c122e12967c68b22e24b3c7468e69092a0b9c03280d30da21f8c36a87d30eaa1b4c3f2870f0ed24c448fd859f1d114c4617380930d160e8c0098463052e119c2ff84b48c0f05f42a28e8d0d1605e48b88e69092a024c0438e17254637fc17585a502020744967868b22e2181c73452cf8d1645c420c8e6882f304040bc52bd85de4b3a0bcc5451cea05f42a28e8d0922021c03281d105da034c36987e50e1e05e496192bd1c2d05e60be85451d1a124404381d100ca0bb406986d30fca1c3c6ff81791c2e17841b9821b052d05e62a28dff02fa3a34248808703a2019417680d302f238c4222c4450c4a3a2297fc5df2259111604882ed01a61b543e987070d1a46e415482a50422097a0bcc0910da61f9434f86d10fc61b142a2808700ca1a3417792cf05460a9c68882a9042200e48a0809f088a05e400a52f58c523a4a979c10d09014bb62d18e92a52f019473892971cc14bae9619324a5b7167c70d51418072028a72ec5a50c0d05fe2cf8e7882fb1a2c0bf817d012645c424e846108ca39a423383a3075e397401f8413228149fe35e8710a283021c0328101090e450416c81d11c9d450624381010c36187c310859d096a45048fd51b381fe1234351417d82fe39d40438065020212140be82d905f20bdc6ff8e1703a236d20bec17f02fa46cc70b81d102fe48e473a51df890a01941d491dea473187c2ce84850202021c03282e501a61b4c36a87e50fa61b9438787550e0e4b448fd8e6925fa48746ff51fb80ca477e20c83f6a367186c0aa86910d1a024415182a7004a) (q (ReplayFast.packedGroup 6 0xfc4345846308ce11d425a8627252d37761f8864f0cae170c3488633245a38726dccdef25b238e4109934c9a0b074424e80ef052a021c0328691265e24ce0698bc1118716741c5c6370c2d0a560aa82950716120c243848b090a1f1c97092f31cc5047e1b9811e871707446ee829505e2021c032838b23a6034c36887e30ed2230c49992c302f205543458c938aaa323e345868d1cd2385c746917106e6490c73a4933a5c2324c73448c3810e01946ee829505e20e2c8e980d30da21f8c3b489331bba0a5417892c300e205e40aa868b0d1a4b846478e130ab60dcc6dc88c323610e2e6ee82952586021c032838b1a0a4bec06986d30fca1d7414a92c302aa1a2c2aa8179010e3a3470b92cf1cba39d2682c41907e20a5417892c3241e05e403a868b0d1a385c91c837325b639d21c5c2952586021c032838b25f6034c499cddd052a0bc4961807102f205dc0aa868b0d1a24cc08980f111861a5c96949338a761a5c96e490388d6240a1c5c29505e2377430f859d0c361884961807102f2021c0aa80650d161a34499811301e2024c4618bc10716034a499c53b08320fc40bc808700ca01d4345868d0ace24cc6828da901a60dcc5e092db91862d74230846525470f5c21e49338d16156c96f8933265939761d4933a9caf1a2c346854116e537760e882952586377497d808700ca034c72b81790d161a44346935f0d2e39741b98b770bfe18bc5bc4e5d9c2e127c7094e5783a20a549618ddd25f6021c03280d30da61f9437286d10fc61ae472b841902f239741b99201830e001403c4e5da586385c24d86d50fa61d54961934325b6385272bcddd010e019406986d30fca1b940bc8e5706e64cc40c281870d2e39840d181170236353c02e814a9caf4bac14a4ddd852a4b0c0bc808700ca1a2c346849d094207446ee8c9b1c26398c1b982e5023f2ddc06985e30da61f94372811f030d377604380651cae034c1728295258637747064e579bba106424e84a3052a0bc43688bc10fc616743b486170c4212e42a08e4a9bbb09cc14a4d0585ca36a25e0c6d50fa61d5436987e50dca34148fd4b7585c646fa090c3230545047e090811f22590fd63f2875c852b0fd40aa82950906121c245848523921f1a14ac3f502aa1a2c14a855488a7024417780f088a3024c230429583a20fd40bc808700ca127c251849b254e034c36886d30fc61f943b4875d052a37e46fd8e0707524d749514295810e074403280d30da61f943ae870f0da21f8c362849b093e03bc07181790d1a0a5420c844f1cc6114c228844d0bc2002472b4295810e074403280d30da61f943ae870f0da21f8c35c864f0946195c24f85c3093603a40bc8b751cc6114c14a844c96eb021c0e8806501a61b4c3f286e502f20554345868d17820dcc0c38b75022e04742d2933e9783021c0e8806501a639749a143f587ea2f0468ac68b091212149064bc197820fd468a92a7263637749b151b1822603c26eec68b22e2021c0e8806501a61b4c3f2875d02f248048d8935325d2074404381790da61f943728373030e045c039815502b637728d8c40b00e6021c0e880650746004c8d88402a4031a2c8b886d30fca1d7437281d102f2021c9ac935706e606140d192e902aa4b749008e52a6af1a2c8b893538da61f943ae8179010e4d949a1520182264d4a68ac1d1010e0554032868b043a0bcc30d861f00e645c4310859d26d6480468a8dff1c0637ac21782e501a64d5c3684d1583a205e4043815500ca1a2c34682e901a61b4c3f2875d26d210bc73c8e1b089a11ac1b98d1511860434078536980ca034c36887e30d7201e400391c0a40307440438065002248046ff8e03085e37ac9b482e501a54dae346809105460c94078536982f2021c0aa86d10da61f8c3f287690dca12e496f81830aae369c0d193678226081a900c01303a2021c03282e923812f0624183f502f2021c032868b03a2480495380d30da61f943ae931b22e24d7c5e0936525d34cec97453658d2e39d470b844d257a11ac6884bc187ea01940bc92010906021c0e892a701a64c6c9b18bc108161b543e9870701d20e8c00984050b3a09829afc6d30fca1c3c37281d1010e1f1c9a192d126bd4d8e6ff93618d2e381a5e0c68b22e21b4c3f2875d26b24d7c34b81d1090603bc0718179010e2f029afc6d30fca1d7437281d1090603740718179010e1f1c9a1844d06e6119c234846b030a398468b81a300b202e25e0cbc11cea4cec70b53598da21f8c35c8294a6a70e5c102531b9cd21a5c738520183a2120c07780e3010e1a3424e84a11cc637e417480d30da21b4c3f187e50d8a1b94387875d08a6113400492d11caf384c95e82a31a120aa4051445385d20374071808708ce11a42358e571a124af402c8e13263602ea1fac3f126a60874953848702f2021c0bb815500ca1a2c0e880d30da61f9437283f50226114c0498465004e00c407882ef02b64802229c6d50fa61d5436987e50eba0fc42438179010e114c8fd9359249e1694226935da67611ac9adcdeb257a33da9acc6d50fa61d54243845323f64bb470344538752137a1fac48708320fc410e86d50fa61d5436987e50eba1b9436887e30ed2074432786570b861a2c96e83f5012611842328467074612d430291fa87eb159c20c848707e205e404383f523f6493c2d284531bfe) (ReplayFast.packedGroup 6 0xbc135859d1b960b9499951b1a35e4b0c00884a31cc2120c06e80e302020bcc6c382e51bba372c233846908d616746c78ced0c2e016418f80baa35f0044251849d242e00442518e610906038c17981550d161a348d891bd034200bc15391af23930b941748deaa35f04048d78dcaa36300442518e61090604046c182e91b9637162d18d9c917f023c8eb81a10046049491080f088c30404913801102aa1a2c3468461117e4b846c8808f23ae068497e8125244122fe1798101244e187c2ce920d05ca0a2c008819d00ca1a2c348868d043a45c46e2808f011a360c6ca847f090a111c45f838d263937163458101244e08748b8807308c20bcc30d861f0b3a483417280890022055403291c901e2398468a811301a61b443f187691b8a37ec73c842f26d137163108101002206742239149096a10bc744855b1b8911861798101244e186c310920d05ca022400880650d16121c20c920f1cc2034c8d886d10fc61da493984b51b3239d4233808f08c1489e00884a31cc2128424e848301c6483417282f3244e48e600881550d161a34916cd91237a06846b781251a7b058c69e5227802246c490bcd951cea46f49a0520d85e600440aa868b0d1a48349618d87011e475c0d08125242e4bf4910c10d0226070a90bc0111b0e46f46b0808f0946128470b84e323a5484e8f186b8a41b0404179801102aa483410e861f0c3601cc1f8859d26d649c46f58e1b01161214174842f247a39849b4520d82020bcc00880e3093a128c250921323a6483473082e909060bcc8d851d380220554345868d1b22474c709521380220554345868d1b06474c6f5520d80220554345868d1b2a38548e9d217034146c6008819d088e3772730c1d503b235d48de8d989bbb022c20c80651b96034c2ce86d10c2e1f8c31091f29b970194045923123bd36d63a487470729326e70392ed1ce10046080801099270e4c5aa4c8fa5ca4c4a5bcc393262524ce345920c8ebb484c71c475589064caa14ad2671c0d087e15282a9237105e60328db480230044243848b090a345499287c6823f0dcc56c40118022087c0bc81550d16323c08f92c3052a1a5c64942958022047c96192fb010e01940bc821f052a1a4431981d101a61b4c3f2875d0e1e1b9436887e30d7205dc345868d1265047e0e88011254e021c03280d30da21f8c38f811f052a1a4431981790d161a343aa862716f20e1418647559936024400892a7010e019406986d10fc61ae40bc821f052a1a44319811f0eaa01cc64787c71b9601e42058425261239826e5c08700ca034c36987e50eba1b940bc80370012001401c844d0306372c68b846703460aa405f4c9b80224a9c3458c8f02aa155464d4c8f823e00446ee92c325f60744043806501a61b4c3f2875d0e1e1b9436887e30d724b0c14a8691002218cc10f817902ee1a2c34691b1093e323a8d8c68b0d1a39c4709862706e62de26eec1d10022047c9538179043e004414a86910c661d5424f80ef01c61a3464d82a30552372e043806502f24b948dd4c9b810e019406986d30fca1d7438786e50da21f8c35c82950d220044319821f02f205dc345868d191f323c34b89338f8e387496992d123622de4256844c8eab195c3278e710b8648b208fc2950022087c7138e39023e483c6e5411f852a127c6e54011843e0a540bc808700ca1a2c346893300224b0c5e082df093a12840e88c9b1cc6047c709401183a20a543488637010e019410f893305be034c36987e50eba1b9436887e30d7237740bc868b0d1a18543aa83732362061c5bc8011001e12b4465844d24c91d5610f89331bba186c17b8755085e386a6eec179010e019407784a103a237e417480d30da21b543f187d30e3e1c1c6ee859d0c2e1884972830c9bbb37e4032921d244124ce14a80870d22389c0e884a126564b847058def265e086c46586370c29087e0e88933244e4b0c97d808700ca034c36987e50dca1b443f187690d7205e414a86910c66377410f841902aa474c3458e1d0c4e12e434b85570aa2385a913c2951266087c0bc83f10c9e195c2e186910c6605543458555240248b43ac806f244d48b63138d04a44f05540af8758a40338e46e5c6971c6124ce14a821f178207444994bc18d224d12499c419010e019449982e501a61b4436987e30fca1ae437291d292670a54997821f0832021c03280d30eaa478417b930517811d56043806501a61b543e987070da21f8c35c8deb00f2001c12f421f83a205e414a821f258624cc97d8419010e019406986d10da61b543f187e50fa61ae437287551b96474e1b991b182f2021c03292009bbb1a2c34692c51c722ddc2ff8b789b971a44319868b1c1638743138c650d2e182470b91df09363852499c1d1126536e671884e31ac924ce24e80ef052a021c03286911b720b944994db9893a087c96180ef052a021c03286911c160b7c499421f83a2087a682c68b18ca1824631421f852a34149538db90516021c03280d307e2193c32b85c30d2218cc20c8ddd1b9637fc703849b06e6087c9278b809bbb0a2c95393611b97021c03280d30da61f9437286d10fc61ae40bc817726d201e42d2800525a6061a6dcc691052a03bc071868d02ee10646828ddd05460a9c11182d7055200cc1f8808700ca034c36887e30d721da46dc91b1094a372c91351b18832))) (q (ReplayFast.packedGroup 6 0x4bbc70b4d3d8da21f8c3b484191a53189c25a438b802205543458d530716138c2aa8d98919705548de838b26a200c40ad469d893a2f0210fc68b02f200440aa821f052b4794730421f8d1605e48b8809300220554346922d089e05e4997821f0d16024c0aa868d0d3a0684018829508c91a76997821f088600440328d9f1b12360c923849501fe0e2c9a883af1b1e104c9b486a9001609821c5c49b235d087e345917100220554032849d23c24d4401883af2356363c6c48d911b06361c01f841301fe01e435c87e30e06371490e417982f2087c961869d0d161a340478155034204948de920d02f2087c961869d0d161a340478155034204948de8011033a4b0c2528d4f0bc2058c696421f871605e4227801102aa1a2c953821f237a232c0ea8e61234e35ba465c44f02f20e2c953821f0d161a340478155034204948de920d02f24a9c227838b043e34a424287350d161a340478155034204946b591bd242e34f4465808b00ca034c36a87d30e0e1b443f1871f055200440ce83090bfa098a69ecd6502c634c2694c68b0d1a023c0aa81a1024a46f49329216843f00440aa8d9f0d3a36246ca8d911b06022c248821f247a398210fc0ff012200440ce80650d1a034c36a87d30e0e480c12f85fd0422087a1c5c179089e0e2c961869d1ad61a74345868d011e05540d08125237a0fc49198d29241a022c008819d237a1294345868d011e05540d0812523ae068c9a3928a9a531a748de8011033a48e4252925b0bc21d62252d2211af911867158e0b0bc238e21c5c179089e4a9c1c58461052a3772230c44f02f24a9c1c5868b0d1a023c0aa81a1024a00bc8de84610aaa05e4953844f0716023c8de868b0d1a05540d0802f024a11849078179089e4a9c1c591bd1a5235ac1f89233094934a604592389a3b138c73a44a580ca474c2d2920288c31a3407784a487170fc432786570b8648cc00886911b3e36546c185a5071618cc1c6c38d17010e2e2d2808b0022362407f86a31b3905e6227838b17820e2c6ee838b02aa1a2c2aa844f071605e404791bd02aa1a2c34681a1024a1184465cd5f02c634a2230c44f071611840bc808f237a05546b5868b0d1a0684011812510820bdc018932f244e34f4204920d04360224465848f1ae905e6997801102aa1a2c6ca8d830aaa00449958d870116362407f8e611b32482c0bc451d8a3a44b2230c38b089e2f041c58d1d237a37742278d6b0d161a3404781550342049423082f71b9648326eec01102aa1a2c2aa8e609ad7055407e80ff242a35aa6e5c48d01164cbc0aa91bd00ca034c36a87d30e0e372c6ee920fa4c6357a6eec065237d372e345868d011e05540d08125237a489a68ec38b089e00446ca8bc1089e00446c481550d1615540088d8301160b7c7308d991a3a3672230c3f125050e2e22781550d161a3407184a108c246f40d081251a7a113c34680ef01c61a2c0aa8461034200bc15388bf024a46f400884a31cc20e2c2ce920e917f0b9416f8e0a87171a441c544618022128c73081010942120c06e80ef01c605540328d891b2a36646c882df011637746e5841901a6119c234846b0b3a1b446c78ced0c2e1f8c02c80bb0c421da415484b925be49dc2ab8d7f07220832227c44f00220554345868d24761184049917108ca364401881a088c348ec230844f02aa490c45f82ef0d161a340478155034204948de9257241a4996345868d011e05540d08125237a00440ce85e1244d495e345868d011e05540d08125237a485a921c01102aa1a346c8869d00e6024417782a3063a03c291dc44f02aa1a2c2aa8461089e00440aa868b2476024c232803123564a7291dc461089e00440ce8155235e46f445f82ef1c7e474c2f09239a68239d28e9d1bd0eb122fe345868d117d1a76008933c894b0a9c91c444f81c6118400881550d161a34252844f1cc2474c96192fb0d3a46f40d08125258600440ce8e3f242e1784499c6971265474e00884a5089e398423092a72475113e07780e3002206740aa844f247a126c8e985e11cc548ee07780e302aa1a2c346869d237a06840178125054e48e48b88d3d9a7a35ba91cc011033a489c90b85e12419489e03a92568d3b040424180ef01c600440ce80650d161a346c88d9f22e24a246ca92bf257a0a8c0458d8119da0aa4069803d08d648ec05144a58c9e118434e829501d21a2c34680e302aa0684017865707e203bc2dc826a852b1a3407780e30d1605540d0802f054e04948de8011033a129424d829503aa35f46b892218bc2358214ad2fb0022067490791b1052a169490bcd7d1a9f058c6a7520f8202120c6e5920d9ae2058c69f44a5a37a0fc434680ef01c61a2c0aa81a1005e0a9c97d81250062106408084830022019473084a508c6119c6ba93330112034c36887e30ed215042594d759aea058c6a351b19c3a16946f5469d802206746cf869d258646c234ec0111b3e0bb420c8101090606746c185a50d3a46c6944849b25351a760088065257a1a7467651af80224a72230d1af08c20044481920d05e646c430d520d85e646bc30d846102aa08740398319191d240e3458691011e02340498ced08fe240c6ca51b182aa0cac97e51afa35e12840719238a35f0044251849d242e46bc96180110946398424180e901c6040417981550d161a348d891bd0342) (q (ReplayFast.packedGroup 6 0xa9c01982a305524af495f864f03ce048404381c501da039432386570d222c5c23f862f0b76165420184370d061cf668486910c5e345c749846b183d055608f873d03ce4a9c09081550cae193c348868d0c5e16ec46583731706195c32785bb0d2218bc3468e9315be1194571847b0b9a10d456948cb9c3a37ac4cd85a11c351cf60f3812107e21cf414592bd07e2195c32785bb19391cf671f83730d161a345708ad90bc245a2200c51f1a9d079e0908087023e071407680eb01be187c30d859d0c42079c6fd8e7900d20ba42008d71023a240c1b9821b1196099473a87090e0e077c3c787d31b761bac39e818103da4c32481c68d25623852465c68b0d1a0dcc991440187e2071407680e503ba07946dd87c71cea345406986d10fc61da496f840b08464c2472c41e7823e03b4075861b01be1a3495888cb023e03ac076861f0b3a186c0908087038a47240f381df1206266c1b984011abe369c033811d090a041406986d30fca1b940c081a313430c7c97b440183be086c03480eb01da187c2ce81c501ca1a2c348868d08ca2b8456c826508f6112438483ad0f1e1b64069869d086a10024cdc1df010e07146d48deb090a0414499c0692405240e348847f037e24cc6d48cfb08d6069c4cd41e7919604841f8811f01da0394008869103ce240c4d08c8f227233d41b9846508f610d498449a181da03ac30d81f706464bda481c69108fe240c499c37308c9240e3458cfb19ea3772465c11f01da03ac30d80df0d1a4ac408f81e503ba04841f880872392240c1b986a1126637fc10d88ca9267077428f8c8f04fe0e6a465c06903ca077407580ed0c3e16740e2932111963702481c5670d1636a467a8e170ab62caa3acc68d1a2237040d3846b13511a862b380110d161a3489c8cd91966156c5b944658d161a345708ad9088e2b52090c64f023e03b410e86570b8603ac06f868d08ca39ec927812088cb047c076821d0c9e195c2e186a103be1d6423292bd037e240c925924912071a2c3468adf165e05ec4d047598c9e195c2e1868b0d1a381c7388e930b462b7c59792d302f64af40df89a08d431a8408f80ed043a1d62350c11f01da08740ee81e51aa609fc1cd844f889e323a090cadf168e0dcc1c285ff1c2a2bcc0908b4888cb1a34481822d86e64c1a0aac011197e0dcc6dc411f823e0044232411f82aa047c95e828b0d420fc491e822d193a24cc73d4c9d8d2218bc23f8c9d1a1335f464fc60924a13276345928122d2377258bc01119c2124465d80691b891a860aa811f257a1a2c32b864f0d22170c6e58c9f0a7611fc3508c9d1cf6493c5978b47162a130c89846a18d224af423f809105de1a3415182a9054e193c32b85c32446084414586a1257a0a2c6be8d09162e4d6a6bec68b1afa2cba684c5a51a122c5e2358609162d35f65a3844716291a860438d7d25024c0c738811d0d41327e0aa84df02aa372c3acc64f0cae170c34587591c0e37e46ff8e030a3e167c59747598d16327c59792490eb239c264fc68d0a3e14847468c9f24922d1c56f85df2669372e346811f01220bbc6e582a69aa700446708d1d8d2e33620aac68d023e024417782a71a3a128c25081551b3236446e584e31aa5055608f8d1d0942055268ec68d01220bbc153802526d6186a0aac11f01220bbc34682a702aa372c6f18d1d1ae1378e0aa9223010e4af4346809105de0a9c10882a305524afc709811d1bc6147c18d8c8e9bc739a46f18d110d430ea4021846b01f6028c00a86a10d91384e348847f0d1649f46758ddd88d62c3a6e5c02f004a05626e2c011197632dc65182e91b1f010c23580fb19374b2c051411f823e326c0e8933c99370744730923d02a9047e08f933d1b1e326c3458dc51cf61a5c8d38e749b8b0fc41b9868b0d1a2b64570851f0bc239b47464c9b8c9e047c32b85c31b1e4cf43468373193639ec9278ade9937363c08f933d06e6193c32b85c30d1a2b8456f85e1193536e6008868d260e33826c7c11f267a1a2c70a8e1d1206469c99b49039c3a325c34586570c9e1a3470985c323622b7c5978b470a3b0dc429092fe823f486c008869105e6047c0ce8d95195e01b4088851d094203c40468db9120514766a981551b22138c6cc436f86de147208fd21b1b1e371403984a1247a0bcc08f811101e21a341b988849b8b47248fc8155023e055410e83731b8a372c93e8d1d0d221a3493e851f1cd22b8422384dd15aa3a0423f847b009a451a6e2d2230ace372c93e8dc51a3b34747314dcb8d161a3456c4dc589061a3428f927d1b8204740828adb01a61b4c3f286e503de060208fc0110d161a3489c811e9b1f0bcc008868b0d2232fc70a806d0222363c25080f1011a22b444d8db988fe111c4474d8f9ac2055492e4d75862a03c26b5c31701e1353e2b38d4e970717845c14d4f8d161a341b9869716e6156c6e44d3d8b7e185a465c10523811f1e0828dba8d3b00440828cb288cb32bc13f8d8c889f147c725438b8a3e323a14ac291001e086c0c38dfb0a3e37fa10fd28d0c2d05e62518bc082ab128c10e4011889e00440aa868b02f2087c03892c3117e1a7414a868b22e2024c221801102aa1a341c587c71b2206840188465093624ca1c5c68b01260554032868d11960e2c0d08d6b0062049423284630906126c2338db9242e34f406980891ac2) (ReplayFast.packedGroup 6 0x370232cc39324011476345868d16aa2d5c28f85e11d1905fe08f8121265e0744043868b02fe37ec7158dbb0726040c28e93391cea155424186588a3b38ac6dd83931cf60e74348868d1c2a0dcc5ab81e78bfe18cc5ac417f823e0e74090932f03a2021c345817f03ce100428e8da71b921d542aa47598b0e31f23aac069263e024434680ef05460aa4083934a8e1f177c372d33515a11476997868b072614742aa8e070cae193c348849f0c66170c14a451d82060e4c0e880870d16147424885550cb301a4048868d01de0a8c15491ba8a3b0e4c0e880870d161554222c06901221a3407782a3055246d2200c11f024211142009362888b372434b8dc088030e7420081030d2e124403481d1010e1112200ce8d0a3e2de20f3d32f03a2021c3458def0eba38e434b8e3103ce1552148c06904c1079e0348dad01221a34077849f054e389c10881052631061604886910d1a47a4151417f823e0e74090932f03a2021c32b864f0d220bec0f38185043a01b4148808d021203c4241849f0c66488c2e1840106e6268436987e50dca1c3c28e800f0436061c0bf8e068a3b1a3414b85e11b920e4c97a8b58880338746d48393052b189c5df4291823e04841ce81e70d221a3416981bf08020a5408f8121073a079c0df840106e61a4416989a9030a1a2c2aa821b00d24cbc0e8808709060a443f286d30eb10a461b980870e1e05fc14882ad1a2d1006345868d1c3a325c6d48cfb0726069c4dd89a70a3a26f210ec0110d1a338465f8cb30bc20dcc9434185823e04841ce817d0cb205549978185080237fa0f3d32f0d161a342308def1c164b143ae8e39118e2ddc34b817f1c621f94382923d24da389a090c11f0d221a34090809105ee0a8c153802504460b5c0f3810b043a1a4408f812105ee03b4942421d81e2128432b864f0d2218dc69e41e782421a3417b809105460aa408f932f03a2021c0f38dfb1c5636ec034839302061d548dd41e7823e048417b81e701da21020f3c69101220bdc34682a3054e088c16b8211004a0aa499781d1010e00443aa81e7094603c408488cb1985079e1ce932f03a2021c345821d1196042407884a10ace488c4618da703ce37fa461c08703a24cbc3ac86d50fa61c1c34888c304c1232e0088cbb1966496403484a7872646ea10ec68b0d1a36b4718851f0ace156c5d5838516e5048609080ed01d6087430d42959b4e4ab467b421d823e49d20bec11f073a0872090c11f265e074404380110d2204846688dfb1c2a01a410d837302fa129c14a84a311960b4413e8e42852b0dcc6fd80691c564cbc0e880871cea0a543f286d31337041c95742958022334408780870dca1c3c14a82a9246a47dc0d1899b1a7d129e70a8e2b00223344348868d05a6342c15680f905221c3c3f286d301a611fc2438a131cc6129c2378a11086a39620bece1506e638ac345839d1b760e4c0be89ab8d161a345aa85451ce9240e36b80d28cb31a4434682d3037e19641b989031352147c6e092ad1a2126a6345868d16aa28541c982ad19e1240e345868d1b5a33fc71881a70a3e26aa32cc68b1c1633ec6d48e17034e0e4c28f89ba82ab0044345868d197e330c659913906e6324a090c11f0d2204840aa8deb06e6196448184a31352232c168827d1be926a66f78deb0d221a34169847f19ee11ac1568a12920737ac1b989031bfd19660aa8deb06e6047c6f7868b0d1a0e746d3839316aa147c0be8dfe82ab047c09081550c0e19624d0c48524c1232e026808d021e01b432b864f0d2202ec23d8081086a18dc2df86148cb301a499781d10cb2232c1b9821b120612144d049038cb20134046810f0d22147c481827d05a202ec23d91470ac6395a4d0c10f010e38c408380d30da61f94372870f05220aa491a91f70346351c4cdc11b0301232e026808d021e01b499781d1010e1a447058e17020e123c28f80d312061b4413e87e301020b443b4840b0176386c23386290969196634882d308fe19641b988cb0d220b4c345868d19fe344428f8a151b9e09f4481c399191d232e345868d08d6284c5b182ad0a3e38c232cc68b19f6385c28f8ddc82ab047c090932f0d160e740aa817d030b042403481d1010e08741b9821b0eb21b4c3f286e50e1e0a4415492350cb2068c0c28181023a49f23acc48501a6041c0828dac8cb30424036923523a206f210ec5670d16382c6d48e1703cf0e4c28f855b1755055608f839d0d161a4423f81bf02fa1a44169868b0d1a159c0aa83730eb2147c4d58b6316e62d5450a809d03e233c20aac5671c1633ec6d48e1708d60e4c2ad8b9682434cbc0e88087002232ec65f8cc300d2041c24283730436034c36987e50dca1c3c14882a9055a0aac6518cb7011a015c09091f70216329c05b811b03460602090c3730d1605f4350411f8d1a047c06f80eb038a04846ca8d83011601a41748155267a367c95f92bd054612446c08ced0552363a0aacd8305d201a46ca808b038a03b407580df0d1a187c2ce848503ce4af41538ced042205520f3cd95090a03ac076861f0b3a08746c18011195e071406c80e501be196c32b8659120603ec0828ced1afe01340f381dd1195240e17480692639232e0dc808104f604d41fd82330069079e07680eb1342186a0aac0fb23810486090801119a209fc72141218d1a047c07580df02aa))))) (q (q (q (ReplayFast.packedGroup 6 0x5e432781eb0d0a195c13d86910b2a0c54194821f251a390c348847f0e7905e61cb827f02f10e3634692b283d700446634179991e00443488cd1088e11fc0bc4121823e05dc0ce812104fe0e6c0f592bd045b1a4423f822c83d7047c090827f04f604440f54265809e023c345868d22cd05fe0bf8c8e83d70e6c08f91c91c86195c32d8233191e01b48de815502ee067404786910116112422584471c1a05e423f847b251e01346fa821b237e1c243c786d90d4e1dc4040840b07ae00d408b801503d634840238da2845b323c721817f888e05e62328ae882ab019c0348d5e824305dc0ce808f00221a3465d8cd119660ba40e5812119c2178465f82ef054e00bc8d581e31a390486045806900221a34179869d090a034c36a87d30e0e0484132821104360a9c65f412185e600442ce861f094233742d18ccc823f004408f8121195e09dc6c641218242047c961869102aa08b41b9817f04ee09c41688e43071a18dc0bc84010d2218dc0ef864f0cae48f42dc8e5326222e02200c68d1c6a118471c862317090e361b9868b0d1a3884725851f142a0aac6eb417f845a0dcc0aa811f258600441c6840102fe09bc663417f8022330c34586910d1a32dc168817e82b307740ac4401802205e489c438d8022330c668869119c218cc28e422d823e4b0c0088cbf04ee38320aac11f04ea055210ec1dd01e1079e01983ec82ab00441398cc6824304841ce811f25861a4434681551c5636ec70a839306e62d5c4d5817903ce39ea0aac121073a047c96186910d1a055410e838d04e20b44200822d1b9237a4155927a871b07441ce92c3117e47e43488e0b1c3a36a42488103072618c470d862511d64b9a1b8c10301ee33fa10ec11f02420e740aa8bc1094609dc2274155a5860044661815502f20872090c11f00220dc4090811f04ea00446708011258608b465f4121823e0bc409084a30c3618840be92c323f21a2c0e8838d1c2a1f1c7318e7905ca01ac243841701a64c04368438d83a2047c17881210946187c2ce817d258647e413a8011197e1a746668cdd05ca121403583a90717105c915437184ea3342090c11f258609d4090417d89424b82090c011197e0dcc350411f8d22047c0908d951b124cbc045817d0716121408383710c6636346cf8d8300d2004465786570c9e09f46c085bb1b3a084c2d0838d23810e2e0be81211b2a022c08f8d9907161a5c6cf438b9b32482c7308d8300d24cbc6c48011195e1a44083899b0da21f8c3b4838b1b1a09f46c086371b3a084c31491c1088a181e2ce80eb0c2d0e2e7308d8900d236644cd86d10fc61c7c083839107160c320bec1211b0601a46ca808b023e4cbc6c4819d0d1a0e746bf81cb0726040c303817d267a367c048849101a61b443f1871f23764be415485fd269e0a920becd83033a05f432cc44916f105f6045817d0206072c03492e68c0f047c090839d1b064cbc6c48d7f0206365404581cb00d2366490580d30da21f8c3b483931b3235fc0818d95033a1a2c2b3855b1756111c8a4838b8c5236721b8c1df0c0d0a5617b861e82fb128c34586210c3603ac2aa4121810e047c00881d1265e04840be838b03be0a546688dfb1c5639ec034848b020e189c06986d10fc61c7c3b48371088b043c0368205041a1d442ab865886e349bc7154295823e04840be838b03be1114372837109221a44319932f03a2021c008868d052a1b5c65d810700da043c3138205041a1d442ab8081081612e43b987430db626841c288cc8daf047c090817d07161a44319844503be1b941b882950cae193c2dd923d24921b5a14ac6570c9e16ec14a437186e23882232c38508c908b6346822c8dcb4cbc0e880871c72381c0348485020e034c36887e30ed2041c0088ce1021e01b4102820d1d261d442ab86290cb3020420584b8888b1a44319932f03a2021c32b864f073211141b885bb0c4e327c5a4458581a6189c8db43718d2218cc00886470cae193c6618def193209f46e985bb0b2a38d42d08623170231f468283710b0a1486290912c8a3b00443468cbf06e6178494f44df893e170a222c3910d16077c0088ce11c72381c087827d090a041c6f4851d0e1e345c15482ab246a387410084450aa10e2e09084df0cb2048408f838b24021a5c6ff86570c9e1a4431885bb1d1218942d08bbf0daf0e145c0438b87163a3232cc12109be047c1cc81210cb24c3c32c92010cae193c34886310b761a5c74486250b422d2232cc0110c8e1a2c32b864f0d223384746827d0a3e18c42dd85951d262cbc59985c5165914766f480f905621c3a0bfc2ab142905f6090811f265e0744043868d073a05fc06f80eb02fa37ec7158e7b1b7601a41c9810325262b441b9860b0bfe385498a91fe82fb05fc07580df023e0e7409086910d1a05f40f2851d05461b5c6488dc90cb222ac1c286310bfe2b8a36bc2a9191e4cbc0e880870dae0e4c081929308921c3c3728c950cb11c3e70386e580d246ea36bc68d193238e432c88ab070a17fc93a8ae28cb3323c290868d0e1e4a4a28ec39d265e1a34200851d1b5208b46e4451d991e14840e880870d1a0e4c08192930892129403380d30dae1efc39f851d0bc2177c64b86e48a3b07449868e1c88031a3423092c515c105f608f812102fa1004900417d823e0e74090817d06e6147432c8dc9243e) (q (ReplayFast.packedGroup 6 0x8ec38087108f6703e402182b10f651f063a786e48f7f102c28b47b9a44a0fda3d9c08524111ec60428c9a8f5f01a48e047ad811646ca354c06b0d511ea604492ba8f43122496f479f811639723ccc66f229d1e5e24391fa8f1f02148a0478d885a458a344c66f0d1101e603280788b1b19a42c64181810e060212fc06904bd028e04280a2852702241494183810e060a0c3c087030d0fde03583f6813f021404f426380d2098a226c08b0899028604280a0814b021405243518cda0d421a7c66d069d0d4e336835289a719ac26944d78cd6135a26ac66b09a9134633584d0852f022414b44cf8cd6133a2c4c6690b11162e334858a8f071f6c3e7477d8fb61ea23b9c7db0f3d1c5e3f587168ecb1f4c3d647018fa61c023adc7e325c51a6e3f1869a8e931f8c3ad47478e921d1a39dc7490e751cce3a487328e3b1d2438e46f58e921bd2370c7490dc11d8e3cc87968ebf1e643c6475d8f321e0a3aac7990ef91d3e3cc87648de71e6437947438f921ee23a0c7c90ec51cfe3e487a08d571fdc355473d8fee1eca38fc7430f851c663a187b08e1f1d0c3b947098e861d3a383c78f0f811c0e3c787ae8df31efc37c469f8fca1a7a37fc7e50dfd1a3e3f9868e8dcb1fc434746e38fde1a3a321c7d10c851aae3e58642802b1aac00a46a78d4e0052352c6a500291a7e34f80148d371a6c00a46db86e60744172838e8db301a45ba428d8cda0a3236bc09122f91b56048917888bb024c22e40bf811a02fa05dc08d01751656338859486bf19cc1af46d380e2447222fc09308bd118e049846284d701c413542a781220a9a14fc091053d0a8604882a08547024415142a581220a921bec68d06f914ce34585328a6b1a2c29a45378d1614da298c68b0a61100e0398402810301b404040b9811a02e205bc08d016d02f604680bc82b701bc0ad45938ce2164a2cdc6710b35165e33885968b3319c42cc435d8ce60d721b0c67306c10d6e339835a8d0f19bc343437f8d1a0dfa1bdc68d06f51b4604791168337023c0cd4199811e06620cfc08f033d14e63458538880b01cc202440780e6101a1c6c09107191b1e33a91848d4319cc8ae469d876a4552342c053228d1a0e03891108cb300446704647802233522f1c01119a114760088ccc894b004465f446580223372230c5f30d29113e0ee844980de4742222c12302bb01bc0ae44098f921c62200c6950be60d8c12e415980de05621b8c371034e06947a143719ed206a47e4436f85be040c1c9830682bf01bc0ee815e84cb44bc887426182e240da116c1df0ac2081a0d0c56104110676039840882ff15840bcc1df0aa505568b2855282431e3c3a0411f8e861d7a069c7e30dc5029e0538e43023e05dc053819d02420e6406981db23de1a4423f817e81a7047c09080a703d6022c0bb819d0732323c22480d3258609c445f8155117e38846d881d500ce040c1c991f52375055604591bd1aae3594200839306dd034e08f8177237a029c0ce81210732323c22481eb0116023c3468155265e05fc069817901d607140d08e21045a36c48f3868d02060e4c8dd8ad1051e0584696422d823e1a44947847e834346f46ab8d6502064a420bcc177033a05fc132806d011e191c345865b0cae1a4434691d7034200bc09281c306ba042405a825d0b260f7404040a78242047c8de8011014e33447158d7104ee09f499780671bf6377c109825f0e121e3c366817903b647bc8eb8d0b0346061604280f90562010c04f4179823e0484053801119a209dc6fd827d1bbe084c99791bd1ae2019c12f87030fc61c7c7158177033a1a341ce8dbb02060e4c5688307051e0aa439a8e14814f05dc0ce91bd011e191c345865b0d221a34045822d00da09dc13e815501a6076c8f7810f23ae068416b81a30366006c39a835f010247240bc80a71b9e06141c8808b0d16075408391bb0892281a0c2c6470c9e08341b5850d0d05029e8e4869105ae0554045868b1bde34c467f8dd31c16011c157821304be281c38484470f1e1b34053417982aa357c6b28d791ab633ac68d8dcf042603e4020809f0d921b1c3e987e50e021c1c390823d04c2171418440d3873a46f40aa808b02ee06749978c8f0892112c223840103aa113c07581851b5a369c6d1931725e21c243c786d90d4e034c07c91fd023205e20c2c1d5265e46f40aa8185251e11120c2c371030a11841c98dcf2375118667f8dd31c160abc0218c9a889f46f40aa932f0802023c345868d0342045c092844f1b4e368c6908213008e097c00a92990e11113e345868d011e068409281d5265e46f40aa8445888a040c1c991bb05521cd40b08d25055634b2222c1611a6110068de8d571aca356c0e58103072646ec15482ab0e6a3582116c08b02ee06748de8011198632ac20082df00ce07541ce9259196608b41c98735055219648dd44018116076c8eb81b3034647bc8de8011198632ac9348ca3194e0b7c03381d50082100404f86c70fca1b4c4d0440180220aa41568735197d0dbe961806b11ce35bc0be84a4845b46f40088cc3195632cc1c9822d02c2329a116c011197e330c646868b0d221a34947812519460b4c8d582ad142e28740f18a0f0bc60dbc66c4121802204841398275198d087e01883ec82f3011c00a4121823e04840ed91ef02ee06740bc822d0c8e05dc0ce81db23de) (ReplayFast.packedGroup 6 0x17d411a886f12c225c4488857106c621e43c287310e7e16341e4892890df08d41b191190fae1e74396878510ea410443751d38e7e1cc28e8c24f059d45760468091064645728dbc13d069d46d6046808f0381100620088849f6f023404791b49f6345f41a7440188020d8c695c019011a00a4047884d829e0702200c363236e00a400c81491f6e20342008373102a3ec2200c397005200640a482a9011a0244015884d027a34ac79c8fdd013a0ac444784011fa13ede4068363005200640a491be9f6302340478f31055a0abc7db82791f6137be6f7868ea39f1cbc3c251c98126023423f51c18ae2162a8dfcfb51f830a3c4564fb581223ed48df81a703523f028dfcfb5011a024479c81a51ec946de04980a6a36b08040df51b38cce46c627f87e6a35f14048d3c4c109a145f609b81c0902b205409f813d10c520564058141102945ee25f84f109a145e633681c1026e455a8bac4470bd545a61a791678e661dfa8b1c08d011e06fa6c2c4c3223d283e048808f06ee3614507515d8be20b4a81fc6e30e7e16227dac08d0122023c7ad903f03563ed28aac7430bcd453e01c8ca7891a329a8a6c6b70bcd41062b885d10b153ee689785249ebb023404790411eba06ac7dc51498ce61a528a3c33322ad450601480df02b544e635986e2a26713046f151298d62133a88ec6670fd1445e02c80baa22319b48c8422f845e08c433150398a7a1e1c3c9855ea06f022416d910ca04315842a9500785d207649174ffb821a0af405d447388e61a527fbc1131fc3077c0784fc98942101a7d6c2ef0576088c14f4fa780a202027d1c5d50ba22fca5f6c5cb0b9e171c5f64e938ae21632746c46b08d23cfa744c62b0d661f72130c2611d12058c0b890390bc24082744ce8902d63e8c2f08fac9d133f842f08ffa9d033d140b58f2e9cf744dc2924e798c4e1f962f087e49ceb00e423580a09cdb0ab47364e7180b6053a736c09f25524ad2734c6e90d960282731c1cf023a0602730d1cb0969046608c811d1e6139761d6805908f202ec2fa83ec9cb3085415792b485270b6c10a82ab0525395e24a859f07ed392e313830c9c87078471fc12b02b537e624c8df89c73179c71ac28b06f538c63af87ff1c5717fc34c4e278596043405d4e21816a070a70ec7751c37446c34c4e138ade162a706c4bf09d61342705c3692289381e125835a82a704940cc414d82a6006c0a64e038f2607cc2af4dff8e8636326fdc74319d937e61da84029bdf1bd40d74deb8cd61b8a6f4c66b1bc71ac42684ddf8b121dcc3db4ddd8cd61ac48ba4dd78d62135a1f7c5ed0c6d0f961f2801f07dd374e32b86949b9f016423a8dcb875e0f9a2ccc65f0b3134b635787d71a5937268978cbe8f831f042384dc5867a0e026e0c70d0f3a162431e84ce9a7f02140448d3e9b77095c1af4db9a33a1cf42f44db1865218c26d6c4ff222536a612983609b4f1b8c3a185ea9b47091401a4d9d8e7a1c526ccc4e90ac5363e2778d7909a136362ff85e89b1308041cd4d81832614ca6bfc57b006935f629f85269af31d543ef91129ae3021c0458cbf1adf13046b2c7891abf463c2684d5b86520e826abc57b0af200d26a9d133099d353e0ff81f901e1351e3ec91189a7f0c1415a4d3d828606ba698c71d056d34b627791129a4b13bc3f34d2184a60d6a68ec4c30a51346e1bb8d17a4be1bba68ac6710d29344637a868e9a134674199925f06ed1fa63f4867a9a0b0ccc1bb4cff85ee33de11182a099eb19a43724cf1811602246614ced8cd21b8a675c67b19c31f643db4cdd89ea336633387e699ab0c6c1cc4cd183e206b2666c1e90735331e3ec9112998715c42f54cbf898214a265dc0690eae48a48e3922f00160a42248c08b09221d6a65bc08d021603c2659c3ad08664582657c45126920ebc2404cab83aa07440ec9006994f0ea420f8ca387ee484c03c4c9f807e03fc2148078993b0b7c1c9910d02420e3a64dcf9d0b4a3e5a64cc04d01711b460f0812b033114b629686d0992f037406d861a992b188c2cf860e992704c419e8198844f198c11380350af20972648c12503b606cc0cc47e5855608543f242c782260b1c90c4c8f8c8a1a52646c03d00f1307e0188127025206742d5c5ab0b62198a388c21b05c60dcc14b871124d61b62163c39723ee06e402a82c716ad098660f816304c1307e7d3816b1fed0ee61dc83b70cc52f0604482e523b52efe8e7829097570ecc1f34b858f061e242914b83a29a158a5c0c43701012de6244875a843b01bc10e4b7581d608125b9c56f0b192d8e2f7869496b30dcc0e8818096af052c0a9812706b52d562ae84b2962f0a4400983f695c3127c0ce4ad9893e101a568c49f22c1285e23780a0942b168c7cd4a1387d617cc23f4a1182da4172507d25f233926f61d6916093770eb41f349ab8cde1a524d4c75b23e5269e017825c93430514121803493371cbc1a648eb875a0672473d2a9013d23362b09184919716740ce48c7844e0972461c6bd00f122fe25083ad080522ae339866f06d521062c38f9a8fef168c3dc923e8fe7168c3f8c3a507ed1fbe2b791288fd7128407847e585b6481414947e38ed212ca3edd1590b191f4e017812d06ba09723e8c3dd0be61f3e8bd85928f970eb41f547c9a4fe01e21d9c3b30762198a3e3c1d30eb50b3616686948f87))) (q (ReplayFast.packedGroup 6 0x138c81846ad8f7e102c0138023002e1ab487a83eb029e0d642ca865720591ab60368e1b002201bc2718ea9083e3eaa25bc6ad096d386e039806d249e01cc036851d081640b23dfc7bf0832386a3dfc06d00e61efc782523f81d2009c916d351014d00469168419002148d610d87ae8023004491a922ca4730b8c91f523580e64942916c01100e601b48b68f1f00e601b48b684151e51465e37f8720910f17c434a4465804e005c33883ea80230044443841708161034232502da1ea48e2232c06d08ca43d478b446580da119481650f78046005c339814ea05b01b466d8694910f0044443840b00e601b401380170a3a43dc211902d1e1d43de008806d00e63c7a008c42500211efe21790ce802300443df50e3885e438a87ac027002e0fac2f983e6a05b0fac1f385f324710046008840b004e005c81683eb07ce41a63388460a05b01cc037841921c240b42b090688f7f465c3df90f5083e48b287ac0e901ca154c91a50df9e36437c21490f68f7f1efc3c089510816245c28190f4a4a310b421790f6910f01cc0368887249f3ac42178ff4910f106444347bf8aae1efa925c5770b2948e601180172292053a916c41d2472441a87ac51701d20394039855321e9410e39683528b83170432885bca07b072481e4f67a45a410c0d48f66a45b06ac0d28f5e8f7f48b4217842d0f7e102c3c080730a2e43da834c16720d148b627980730f7e01b48cb8f1aa44b17dc05a8480a447084c90c519788161e0428747bf8f0201b420b8419082a1efc7944edf81d2009c76f506b87521132807c1610abd3c9e07280d7041a416a76fc5ef08bd386e039806d1e0a105c785488780e601b475b84171d611e063c0888702c6059c79384e900e601b4288843d077e227444884bf232e134a3c0c88720d6039470d80d7041a3c9c274807300da3b7c912816d087a488c1df84bf0f02134a76fc0e901ca01bc76f4ca38026001c6514edf8aa6403a443c0e51c36035c10680e900da221c2a98ede910f386c443506b81ca386c06b820d20d6221c916506b80e601bc21784192066059c835522d80e601b477084171db543362f68592a0b701bc036905a9c370da48cc86752472433470d922d1149490e2fa86949e4f490c924923900e601b4793841921e9492691e888ca48f12fc267524391f248f6039806d087d48ee985830891f313dc27c88f8a47303a40728552a46b01cc037806d1e4e3b1c26e8f1ca467186c2e0522d8b46436a915cf0702d23af282dd01b20b63ab4037806d244f058475e505b80de406c0368ed6a037406c0b3816d1f49406e7e2816320153f6e0b390629de70da41064e1b81ca035c038806f00da008c00b8ef32036058c0b390951fb6416c0a7836504191e4670d8790a19b01cc8664887913a07cc443522591f207cc46b5167a2ce0a32911c91703e623722ccc5f504ae16641ad522180e601c490fc5770b7d48760a08e0ca4330b743d746a98d520a4290bc213242b0bac14852118966230e461876ca41f01340848080a41b1284201520b81da03741064e6d81ba036c30f46eb875e1172007c373055a1bac0c08005001e39b2375c6eb0dd21c4c36587a9000e027a904c51f030d39b616d8e6ca40b042c0da80b6a40714bc89d520180ba0fb28ffc2f1057a08a415051fd825e056a8fdc2030acd47e665b8caea3eb353c2b351f38e861e2a8f7c73d0e55204e409813d02822722409c98b027e2a72404d1ef1012050440951ef827e04f442f51e980de48428e7c68d0d2946fe1e3919b8ae21622824c53f209218f42f291c30d31412629f8e311eb940860df81bd00aa02ea802c5770b253f062ca859300be372a7dbc5ff1bbf15c46ef85e49ebb14fc2914f558bfe3a4c2b8879b0e7a17927a6c5f7016a0b4a1ecc3d907c200d210fc01b043d365e33691ce942700e43d8491b9236025a507c08d012217d412b82d492370234048831b1143092c167489b84960d8244acbbf00f1223e33385090fcd025e04b88848f031dd43c084e690df024c046802d0032284c23e4839827e45ea401c3290731180e23584691ea9026633a9198812f1004049808f012e228404c889b112a180c29d85348c0719ac3728755011a023c27584bf089607a42688137037620340d28f5c8a9b19b4225d19b0abd026604c880d06772284046808f112a19ac0e0813706731ac4706409982f6228428d80e301be023c2a692b90a7a1d7c6cb86e4812f025c45b882b080202647db880d02f63f0441540999f6e203420080e301be024c0148019011e226c29a85370ca61a1c810814b237d025e8a08093011e199c41c8cdd1236203444a8097113614d429b853b097a194c32e84ef10de46748c8875d22361f5c27286990cf60fc42cf85fb0b7222a204bc8950cce0234047817b09821a3c8ce86f523121cf465f8525012e223c04e8f4d035e05840d64097891e05ec401808d010602440478929116222b4147844b1eb6401450780970132075c31f833b0672179c34f860325913f06048808f1f8241228f3c5d123e1190e32191e58eaa133a48dcfb71a5a246a8edc5ed0d29475e223910ea2bb0ca431b5111a33a462495c504189ea444a4b0d11322221f5a437c6670dc920e6696883888030da445b8401110a21bc41549298bde472243cc7e1222521be18d915d011a024416982cf0bee) (q (ReplayFast.packedGroup 6 0x1b5415082ef08ce02ec026805705051d8642b86930d22022c04280890bea17c416682c512be41cc67887bb0e9e11c42c390b28adb20a447185bd0e36215c23380870112210c06e810908a2117c019801f075e0ed4474883d017e20b42b6882910ae119c05f85ed04ba1d82421c71b10ae119c043808910ce445c05e80bb003a007c026805708c6117c0778499054220b43b0856d908617e4467856d06661cdc1bb482d83261d9e299866107011d8642b8087011217b43b08767208a41d40da856720ae156c4a183c912311d9e21e876711f60f0c4904767846e4a123b0c08701160214044847120961d843b3819324be1c7441f882c90cf23a438dc85701160214044871a907f021c0448d04907b036c06e82a10066117a2dec8e31052215c0458085011216f438dc96f107e17b44ac8237056e1c6c3a78d3e8b7b20a4471866d010a02244938ecb0b7a219c11a868f1a6220f2433c0870116022482781e3010a3df42f6866d10ae219c233808320e63e1c0868e272166445c00b804d215e3bf4212858711f610f418b849f01e13e1e044808b0cda18d42fd8db88b7b3b2c41488e3124e19b443386d50b7a036c150822306562efe2f6808b010a2efc7b78f69905e043c1414bbf82120a0a2dec8290cda238c43386d51d96249c2f6800b0192022c042904d02ae16f47c38f69044609741508f9b00a2017c17b8ea51f263e7464f85a1177d16f6043808501163d840f186d502ae18b41778f9b1f3a0a842d080250462229c229849f0b793da6042808b010e3d840f18083050601b431a88c589460bdc078482f811602147c38f69073a0e4c462882ea09b1b5442b846701760074026805705420bbc1414ecb9052238c336885710ce119c060800d0006032c043808b010a022424d845f08a200cc00f83af077a0ed4297927f1eb6412c82680bb02123b2c20680790d72478c1fb92878aea369a93fc087010a1b5415282a101b60bdc05d837d1ec63d7c7ac865524fb16942e188a6924f19b442b886708ce243e42185f90dc615b60458085011210243a08743056e11c42f58235077e15b42cb48ff893e32ca433c5f50be2219c4af483d90ae022c04288e9108617b441e8cf10f761d3c94348e990ae022c04285f50be2257c67887bb0e9e11c41e48926907f25bc2f8883e91c720a4487808711d2215c3368085095e253447f856b03d20804471882291d3243c42b866d01160214474927d0dc61d0469fc47107922492474c8e9121e215c336808b010a49dc69f927f0dc61d04943c471250b0f2441b48e9921e23a2471cd110359231611b88e2905b021404488c5105a4a0e11b82b691ff243c42b8925095a23fc28689732503218435a91189af335e4430527f907e49f62fa8958a24b08042b3490f81160224486cd8d0d6f19b435b48578cda022c04488570bda17cc486890f1bf71adc6c64907a24a0ad242bc8570cda241c2f7895f12b21adc6fd527b99e208dc69887bc90b70adc6ce8cf090af19b493d885b0bee215a93dc089010a08dc15b92778e3a33b6336868e90b719b442d4861828245ea42dc867107d215e433890c905320a442d85f319d920a6414885710c212b443b4829905233b6676886c90cf1adc678482990c221dc41485f310e6216c93b87b70e861f643fe84af10ce18a4313927b0ac613a4286867b10f949ee29d8698a4ef218443b8dfb811602246c6486190e617b44368cf10f761d3c04580850bde216c430847099db21cc6fd8cf0905302140448ced10ee17c42f6882910e621b467887bd0e3a0ad2676c08b011221cc6c687bd0e3a1d0c0428089056a20a42fa8ced10d949d633a91a490c30f244304ce199c2444a939c65f0b7d49c619e837ca4df127417b86188d53328c354526d87923a4a934c5d30b9a175c63f526788323b6a932c6050bfe2fc2928c5770b7145b6928916c8f1b49443c68f28a4a310649284bed8b8a174c2e88bf497d32fbc5f68be8a4c7084c930c2e904bd32660848c98841f013c107525d8afe00d292dc4ff223949661d3846908991b5611486d4a4af012c211858707a1493e24d852f0aa1185e110826a8c2b18540778616a42b0b7c0838629258d476602c80b6a1c7021c08e81cf23b140ce27884f709f630ea818c4ef09ea245a356c5a524291196364870104790046008841908ca1ab2816c4c1099d119620584649eeb14cc9a44465a47e119487a86948f7f14bc0cd4157810a022c7ba401180221efc0ab4f1b88f21a523dfc16300e601bc3df4ef3860a0e5276dc42521c53b0613c859491f310a472a47bf885e40ca28ec1ab01ee02820abc06d00e6055c3c68f1a82af01b403987bf002201bc7608f05199614742058027002e05840ab8edb0ac23c7434a88f90bee17d41f486ac91f31224038807300da3bbc47c82e9205a01c4039806d1dde039c0318025245e49ac36c8ef2a05b039c039806d004a0224779c2a11df523e607380d700e601b400b80fb020e3a8c78080bb0bde0e5c19747bf80da01cc0088f0500da01cc0378ec10816039406b88f91e36145c0b08ef31db51ab6039806d205a01b420684171e2d00463df86ad00e601b4008902d9e1e108c78f401180221ab43df84e300de01b475f84111d911efe21287be9d530ac405147bf8f7e1ab403990e29c3717b480247bf883e104c00886ad00de) (ReplayFast.packedGroup 6 0x1a2c2338093077e05dc14584430d2a257c0a986ef0da30c7c31b415382a60bbc1538025005e03c40a881db02821bc20a9c3eb08161b4416b863704462efc15380eb05b2054c0a08d4519ca35346978d19091203ec0ec862700ce26a24afc0930d2a110c15489a105de0b5c31b895f046a2a745508f551545268636882a7004a00bc11480f102a207140ed86f1041601044d081ab130926866df8d551b4a03ec244806705d21ec24afc28b088618dc5df89a080c706b422b84590d16024c154819705361a540318819006a120402f8809863a0b5a378cd450ab6347a105cd0f0ab633ba031c01702a201cc038806f00da018c233820b101235146938ca5091203ec0ec82e91425082e6838d0f09c633a20d6c45708b2025415e8475016602b40d6820a894f2acc69f8ab68417024c0bb868b0516110c15486950cca19c437888191366082c6848b68841705dc37886650516257c10581431a1226b2105ca1101d60b6417b82f502a6082c6a68d271a8a34bc68f849700d2076408384a694230a9c078802f045207140ed81511a4e347c6a28d2f00d20ba40828489094d26ce5598c95156d206614c819501e11bc643288191782245a0d6c2bd058202543458a11183e166c1458443035a360a377cd9106ef19b48ce8d090e7a36345b741ad8cda05dc1458443035a0ddc31b868f1936342437a8cd116a50dde5b689cd174e0ccc68d8cd0835b19b40bb828b073a07a40ed8199005e0a9c17b86331b2226cc0d686f10dde1d0c92f85eb0c7e15c41bb8b6a9b2319b46c3cd0916d9360e54e8aa11a7f19a464a4c1f8516024c2218197053600d4491885f0cda32542cd891e94230b042cd8095183e2842698c4d10c820d3a4d9c6951a1226cc2ff85411d15326e684919d13661cf46c649b19a1226c260fc66b02ee0a2c2218c1f178234244d88c95135d307e33581770516024c2218299032a03c460f8bc1103632562b88da6983f20845e0c66b028637ba5dfc2f70c35257e4af839c94231a2c5084a158bd618fc2b8837714cd268633586950c6619bc4d04a11857a284450a4a17870a29a250ac6950c6619bc335828b0886268650a87e71341285633584ff1341284615e932893432b3c6fd8acc92bf076c103494382024842007c2df001d249e12889a0921f07445e047d382461f4a47dc1071c95238e034900690cf125464a485b8942307a42bc65f06f921060218ea8907b17fc824483783a64822419c5c71f4520be07d8a16902717bc31b47a985ca1ea23d0c1050f411e7e246879e8f1f121492c451d8082147238dc5c51c251ade1b18da88b7b03d43c7456d810e1a2c0458d9522e236440448d872586360c8f08d9f0cae193c93e419f8d161a340cf803123aa03b49a480a68a5b0cf41bd42c383c614b20abc157010a0224492883710b624820abc837046e248205fc5f10bde032405f80dd017a02ec416801f08c502fe2f885ef0192114422f882d003e02fa064c83d11d202ea063c05704b90306471882910ae119c336871b0ada1adc060890f010a02240458f7d10ae17d4161895f1ede33c43dd874f108211c2060c56d010a022c35b80891efa16f47cc85f10daa055c06080c70116021430884a11f36229c2d18f96818315b435b85bd018202142b6808901161adc7be85f10daa17b441480db0542088c7b7832b1ed1030604580851f32021404580c11f2e17c40448f7d105203247b7822305420bdc1778634819301cc042808b105e031e34b8f9c81830214044808b1efa17c436a81570bda20a4060800d0196031c06483f110263dbc11182a104ba0bdc0288c9b1d4a32ec3cb481387e2055c045808510263a94036882f19361704453482f8bda17c4043808501163d840448f7d010618b417b80f103b620ba409c0c10196032404580850832285435446b79052238c38d885708ce19b4433890f1052238c433856d10ae119c04280890bda1adc06e883d08be00cc00f83af076a09747bc8f7b1ed610348d188328d6f20a447185bd10ce15b442b8467010a022435b881311f6127424c8f7b010a02247c189270182003400180850112106403c86b923c6395c7c048fb8ada022404280871052215c23385bd11c6219c35b88131eb63b7c38d808308a2063407883171f0d204e04380850daa204c077849d09320a8415180330462118c0c985331eb23d8c7af865324f9204e228845f00660eec6c082a48d6f1adc414856d11c616f404280891efe215c2338813003e23ec22f48138ada0214044882911c616f44338f7f10ae119c40988fb893a12647bd88fb124f3a747bb891984fe18d247dc0c10006106448c80789027021404485ed08be00cc01883af04ba3de47b58f810292161c4098f38906723ec11b883292330304065808501121b0c38784b90f42155c8b28f6491d3007400f8843854203bc22f46b79052238c43386d50e36215c233884301de0bdc22f83b50d6d210e36a885708ce0a84019845f093a126435bc08b0112170445386b7107715d42f547618b4a1aa22b6c82911c616f438d885708ce19b42b68761121e210c0858567021a1c6c3b0808b010a02242f688e9216241742ad883b24f6250a474c0db0daa0a841118bbe919f18f429448438e361d8442b84670176015402680bd010e022c0448843209e3bf47ef81b51421210e23380bb003a)))) (q (q (ReplayFast.packedGroup 6 0x4dc0bb84d1231632fa33fc73b0d1a3de433f8f9d1a2a30fa7cecb7b189119fe3468d150e763de433f873b1ef219b462d91e718c926be05a89ae93ab009c4ea4f798d1a26ac5a74f5b898219b42218f969eab19b41324d9185fa0e5233fc1410cfd360e0318b7f0e7134160bb8cbe96ff2dfc7ad4cef863e0b5a4f0cac713b2278240dc5eb0ae2206a4b2c4c1016a110c3db87bb231e1d7c4b24c5d919e3eda5bfc49d26920ebc9124b6d8062007c0a7473b8d1a345439d49e1898202d4543850322261f5c386878709a232fc09b81770381275607493488e770a2c2218d8308860a2c335873b098202d43f6919d231e46244b2ccbf02ee070409b84d5119f0efc912473b955a3254554473980c6259414584430e76233c39c89d514d219b464a8dfb188227846778b7e93ab19b4145844314d221c664a8dfb18b91ce64b2873b0886275439c89cd098219b47cb47398516110c39c866d10e22db239cc17b1a0a1ce43af8cbf1b21275603189650e762ddc4ea8c2d02863a2e336914699df05ec65f918d1a09233e3178639893a0bdc7254529919e18e431d85eb23e614a2467d19d1b4e4624467473b80c6259439d8a6984620a9c077934912db0ef44b64a679bf62aba4d0c231054e262e17789a0846308c4677473b8516110c6c1866b233a46245348c950e76299c554817b131529a65348aad131e05ec65f4e4b854e00cc9a44e1395323de45504d6f89fe392a6afc3311f3533ae27f850317c9279e2e5867a92cb275c4b249d987ba4012396c72d0e1a34c24ebc68d1a29274e29e844a92db0ebc2c949659eee1b44031828b088625b4486c965121a31b4378496593a619b44b28b6e93a731b47ce496d93ae2764336896d13a62dec74589e696f719b48f349e78cfe316a4e9c66d13a527666368acd23ce2afa4ebcacb189231944f3867f1915274e633887189823e5a377cfdf0cda1bbc5b7866d16f6276443889d709fe20f44e98d8d0ba233aa4ebc83d13ad21c6336814310e2369c3f684ff0c7a357a4eccfa30cda050c4388c9509fe35bc62e46ef8cda1bbc624896d92da312a377c66d13b23d5437789d513d2384c4ef46ef8cda050c80384ff22661bbc62d50079f06319a7aacc6513ce322c7aa84c109fe35927efcc6d0de22b3455f8acb155a2adc5508e1389fe17447094fa38cda32544f04f9d992a2b027cdc17706f93e662bb8f6a9f2f46748c48f938a8a148a6b7cd6f1ea93e1e35884d49f0744bc7aa49af863626ba7b4c5451ed13dfe55b8acb15422ab4562853f1eaa44dc7bec6050d313de6551883d15353dde33791ce9edf14448a24f6b8cea16e27b4c3f321f53d963138fee93cf279c0a18c4897e717fc3048bf29ec310f42884f5f8bfe18246224f5b863e18ca7acd0430fad384e33d84c11c253d562608f5c89cb133c20684e49dbf1274765c31f0c691e368b6878c9d53130465f918b099d3a2e0a189de9c9713048898e13a30e3d726ffc68d1b7e1a526f7c1071351343e25f8d0e9b7f19341be4da9893a18ca031c0631a8b024c22c80b51b3e36a40e08533098e36fc16b822300b635126dfc2ef054e00740a74da99b3e115c22c8191031a36a250bca1714e936a605a8da91b7e0b5a6d4c0931b5136fe6df831d08a536fe01280e7054d36a6111824d1a89367e0c985331b2b19841be4d8f81d60832378cc950de236e2031c063224614ca6c3d26517ed354e33586e50eaa21826a2c2a701ce00d268dc50d0ac5343e0a18d8e867319ac19c4cef844616525a9c66b0dca1d546a949b38a66192c4d8c68b0d2925b68f38c3e92cb19b46928871992a37ec64248218cda050c6f1481b8bd21bc62ff8ac080c70c9403146ef8ba21fa2332c3dd08790c9633283250de206b43458443051605dc22b86ef177e1a54338866d10e23254410881b02860dda438c66d1362206c0a18d869037351434b8d4c864b199422b84590d160a2c04984430d2a0c945df881b0536065c438481b8ce2005c4d981ad10350c964b2829b032e1164049856712da035c0568325006925b60ca820492cb1a2c34a866508ae0a2c049844323f6206400b81ad19de2efc33889b3103701c4324864500e6170c338866d16a6206c4b68965028618146a64cef8646204a670cdfb18db199c3358aa48ddf1bbc2b381db033200bc01182a708a62682435c1db01e11996221828b0d161a5443586710cca05dc39d8a5e90d7115c22c868b0516024c221819705361a544358871903200d405685670902044c636486b8ce219bc435887110f6217c2b885eb09de338263ac3e309010c96192848118db017c16b4b7b992a1b8c6ff8c6c93b331ac63b91e718e9054e3368c950fda369c61989d9065a18fc677406382a61a2c0318d1516f533be0a1834e96f7110c1458177094e2dec3368d0916f92dee3368c951a122dea50ac66b0286326a39dc68f0dc61cec3a18a1499a3004442a4c9b8e5e0d4a60fc24f0b352dbe64a86e31bfe31025b5c4fd09fe2fe25a9cc950dc637fc4ae4a13878e3a4a4d7c24f05ad208668489ae9037206c64a88209423004447a49b390be248c48f866d192926b62e991be82a7018c37786f102a5268617b863092bf08a417a82a68de3007400d82a701d60662377c0db01b20a9c017819882a71a2c68a8152835b04940a8415388ae06b4240806308b2) (q (ReplayFast.packedGroup 6 0x19b44218237238a3a4c2fd83bf1a6218d2421c9f917491f0e5188a350f86286a3aec4430da2054c332815708ae024c42f8aa1153a29bc6368c0e82af055c3ae4303a3a60d4a0abc84302ae206462541578cda210c51784e90346055c371873f0606310c11b820b1d260efc213898317b10c0e33687ed0fb219f418184f50a8730cc2ea8bd0860719b43f687d90cfa1b8c3a1884d233a446c34787470c42102c0f68395070e0e2417e83030c6a17ec8e28699123a30cc2ec85430eca48ba517ca3909ea28ba69fcd910c69210e42189611895210e33686e50ec625846218c3b238a07c434b855e8ebb2a8454e8a9b154a31b40f891c509ea1a5c22544e589fa1b943ae8755097e150427242278d1a0f7411385930326215a39dc66b0e7519964eb8842844f0f74240859324f2197c3328073044d27a61f18da29307120493c8440844f19c41ee84810b26166c32e865100ae089a421c84302a61b443468d2d06ee34fc6a28983046e360c4d589e89b07110c4c5c57113151ef62b887bc9ad719ac8944c0fa39e192c8e285330bf6303a4c1c68d1356260a6a2c68d1356264a69fc3771eee278a698c48105fa025415c4d17846e3456335868f0e6605041a94d0983e60e524fcc3291025262e4fc8ce08fc3444c3f0874713160e523dec1e90c5e18dc2fd82fd0f7933862b88e93077e12043178637012a17ec17e85e51b3a0ae24fcc79b0e7a24342f2484393f2210c6878f7898e308dc50a4319a39e47ec32681fb063203c462e8632908727e4335844318e2210c0a1866b08861fb4371832d231e1d0c5a2884d10e62cfa490c7ed065a1f648c7892098e3343c4fcc9f914bd317617b837a982f110c4214c0f832a0c6431949f9888627e452d4bd3865635aa5bfc56309d21f9a5bec5c723e12dee28691848f7b1ef42f247c38f8647123a7c6670dca1d3c347871d161a02742388b7b046e2dbc8e24b7b877e199c8c887d712c219f4274842708762f4a5b7c2b90bf60bf431a49e594f618d42e082750879163611b83c916de27a433586e50fda1d543b9858d0c7a15bc26789e516ef13a43634b6f8cd61b943f687550ee6163431e84ef099d2d4e32a91a494530f2433586e50fda32543a7877308e20abc936480f8cd628a44078a4494d308dc64d4a678dc61d0c4264a17983a21cc60b49f98cd6210a4f0c4ef09a12686335868f0e6625bc4d049b3846e0d4a4d0c14323660d4c11b8c0e92df36644b049218cfa0d4c1a78587124121362ba86090bc9210e48691c4813719ac04d8c9482a725bc0a947c38bf636c204dc3c90cd61b943f691c50e9e1dcc173847124da027404d82150f863962064c84311d203240c9884c93170bf431b496f8da221b422f803313160a823e0c66b0f81210e017803110851f064fc8abf15260f2404e87c092b3474c1a8494d8a061f9a492c6e50e5e0d3c3aa89218c821352486c5fb0c5d23263aa84d690ef18248e248738d8e13a4698486d893a18ba3decdb50f79208e7de8fcf034e3d2a40ec4c7032e14ca40cc4e909ea158c61b47958a821e52407c3c9100f12fc7c348058cda1cee25f8de28ddf13ac637467f8792491a31cc5410895129e1da849908bd0dde0c989b2864715c4896406380c6054a105c5712489054e8e7864d06f502ce191863680c7054c03189d714d1018e0a980b300c60a2c221820b06ee18e44908d3f12490dde105815301660a2c221873b0cfe3ec45b7420b82a62dfc05941539a8a02ce059820b14d2054a105c1530d16018c05984430416021c14589a113561bbc253832506ed1bbe6708876894f19b40438d09101d0c9604380851781054e03180b30416021c042828b0886054c3368c9512422f0440e420b810e02144398823124a232469e8d17107d054e69f886c8167275c6ff868d1356018c145844301662434439896f12b22dec4b940b38166054c4ea82990ace3b7c0ed91f882a70c944d940b393ae1b447bb80b30516110c37740b38d1a34544d9819708ae116414d868d00c60a2c0498443100a00d440c80b30902017c16b81130d2a0214105894d02a6129a402c8051a7e201a4d7cf592225259624e8634920317442e98bf891fb199c3348ac291af32cc2e048718022240239cc01111ad1bc600888fc80c7018c39c80b51b06206c41d91a912ca070231cc6f10c720a2c2218a690cd602d47d1887092cb39c40a782d7003a0bbc153483b805e00c415380ef269118e69408638903703ac0768e4a8c7318e47ad8b77070a2eba31cd1250c72257c8b8828b088626bc33580b5103619ac41d8f7f200e31da41dc4c10cd620ec5be8c6b18e20ccc2b7912c9077130405a84eb16a5206e5bb87ed1a120cb40bb81c1026e0a32378c66b0516110c3788c5d142e299c4b2881b1b1a20ec4f04a17955a3e7450b4c5d8c721bc44af917105163da45348c5c9f3b08042b284e91f3931768b88443103625945588c5d1eff26ac33a86570b853da65658aad159a26ac68d864f0cae2a142e18ac50c0a3da2378ca690cd618e44af91710516110c3788f7e98bb2abc5558aa90b8a31727bfc5c11efd360e39c80630516110c346873b1b0619fc7d88d1516df19b45b74fa39f46369a7d8c68d1a2a19fc39d80b50516110c43889650cda17ac7d1c63f0a521fb40bb832d1f6121c633688709f3b130405a8e21037e) (ReplayFast.packedGroup 6 0x46fc11cd1e50f4503262f680c882a717bc4d5415187923aa205fc66b2321018e04d917100c617c42f685ef08a2118c076849d006600c400f83bd075e09743d281511a363dac0a7815b017e08e40a9834b06ee08dc51f81410a8a3fca1bbd07f20fa138c80b415398b6306463d8beb0786054a11ccaad157e2b14542834b02a715141f990e0817f026c031815106ee17bc231801f006211441de849d22e23dac2f880ef00660a842f6825d01da02fc221814f02a607040bb82390cd61b948ce875f0e7a32fc4268c5886ef17bc228846322e20ef424e8f6b0be203bc01982a1088617bc2f885ed06ed0546031809b0bde1e942f884630066007c2f6825d006202fc8b88443105a20d42b184e911ce21dc0a892a10f861b444c048778cd621dc0a781c102ee3722473c961190520d63358b7f159920b6416809b00c617c405f85ed0bde1144077846300660a8400f825d006203b48b88443106a08e61b681530346053c0e08177047205043e142398cd6372411c4835905a026c03185f1017e17b42f787a508a2158c27480ef08c600cc150801f006203b433584430dca1d7c0a9814f038205dc65f896118bd20b6221809b00c617c42f7845108c603bc01982a1017e17b40768a5b0ae2007c018866b02a620d4260814f03820dec0bb8331230232fa3d2c09b00c617bc2318451093a17c407780330542007c01880ed01ba02fc3328153041a053c0e143778cd61e94416837713ed08e611c8a2490db19542dc40639eee018a1a5c3c9078e2f22031c34b0136018c4364877947e2ab462d8c67046e158c2748141135d0d2e1a5809b088621dc260866b1f2d2326486869890ef19ac63391b118a521ce1e48d6a905b13043358575109a1edc416878286973ddc031834b013621b62b3886d269232bc00f91cf240a36fa42fc05f07d50d2e04d80c90695210e3ff8772901f299c55a47a594ce2aaa3b9c6090d311d761e184cb89fa11c62608d6a8697026c221884306961304335928108e21e921a5cb350cd6203c2b8875d0fda258426587730f0613341a58e92901f203c6274843908619ac42f8f831575217e260866b1ade2acc238c5711b4e4674896828b23120cc423848438cd62a9c8d88ab0906b2aa45458a2913e120b6198837a901f13fc4b040638136018c76f84508f8719ac11b87ed1faa3f5c196918f06a2190426c84d08f830a841bd47a58cd631bc7c18c5e8ecf042c05b475d8cd624823a7c4e9087d163632286490b7111c66828380835f0cc41c0415383360dfa064c96d10da4d2204dc09b02a617bc2f685f1019211c42c68c01139a28d404e8c3f046e19b437186e508121bcc15b828b0ece05dc95081ae8b1b054c2f885ef0192026c2c6899c8e83138c7a3458d8b1a11c43368153013617b42218b210e8208dc3a785ef16191d0633685ef094e17b42f88443147232548e2875d051617ec7b5865f06f51636238809b02a617bc2f687410b191d3e04e86e3238a10245b74741894e110c3a7458d8be22812238c1530be217bc064809b13de2a244c4809d0bda2a743348aa10bde2a2425384430dc647143a085fb0c1211c454f83bf078a2792113c28b1985026e0a985ef0bda17c422180c90136089c4ef898f130216344e342278bde17b42f8866b044e1f040a18a690da3050c40742278cd6306455f8a45013a050c37286f30eaa06c40f48e0d044d026e22186d10f4a28a40a985ed0be217bc064899f0f4a026c36881530be217bc06480bf01821f0a40ec7030ead1f0e04e81430cd6207422186e30dca2f0420486f302ee06c42998767038e04141dd828b0daa23a422f9287056a0adc0a8848324463cda3d2c6d10136054c2f885ef01921e942f685ef1a2e27123d2c09b0da2054c2f785ed18e2050c33584430dc61b943f687430eaa0cb442689a1142d1b4604d86d10f4a1f0c1b684430471206646487a284730f2433591c50dc63254306873f0e8249b423882391cb203ec47347c38da21e943e1809a900f0f243f0c66b12491e960a985f10bde280a368c1530be217bc064809b0da217b44bf866b0fda0cb437287550286343c4398a468da317c422186d10f4a25ec3e1c3c90f7b050c33588068f4b19ac2f785f110ee289a368c66b0bda17c45338a428ccb0ca431a409b8136054c2f785ed0886294c5148a5a8137054c2f885ef0192054c2f8844306da17b42f7897913ea026c4f644598a821a62064c0c910590dde5488a291579089e2b38c6a82af0cac31b415393ae055c33281530da2110c1bb897d139a26244e482371315055e0ab866501261b440a9881d044e11645088747034618dc95289e909011d1e2cd859507c635fa18cc66d0d1e1ccc1a6863f066238d46d341578cca054c22b86d10d1a055c4d5856309d2159c04984430e8e1e943de87c3046e360c4918319174d1f0e2b3891f06322e923dec567106a0c6450d47a58ace217c18c8a6e8e8f07a43e187470fc2312a3a3c1e90f7a1f8462182370ae233843cd87a50e7a1d1c2f285fb1b2218ca3dec7bd14611f0e55087bd1539055e34689ab02ad1d7651888771465055e22186d102a619940ab875d0cda115c04984430f86260c40c891d1895206622188190cda1a3c371871d0e7e210a517c4f51865260e4c189f9174d260e33684570126110c4b0891d988624ac6078ba89087))) (q (ReplayFast.packedGroup 6 0x111c58649798b86142c4bc866d0dca1d7c33a8b25168e05dc59887e98cda1fb48c784c10a7e461427484d10fd2112a635c50b0cea15dc2f98c750b26472463549799b0a19b48c887f912f127a62f989e907b6341276fcc091c9712bc6324da78a821e026c2c66d0dca36143af8177168f2c9469f8b3090871d7c421497996622d344bc8b4698270f842cb4b5382821cea537cb1f14de13045954a459ce2165a31ecb5306f9170e2e18a450cda2ce46c291910dca46743fc875f0e7a18f46cf853b1c562cea31ecd851b4e304c588863d1655304e6c2866d18aa304c2608db58a8a44c26d3cbff187218f461348019b6a20026c2c8570cda17b41be8595066208d44cd4d258c0a18aa112c5f313d20f8c8e4822498a7050448e4a45832605dc33685c30dca1d7c5228d53184e36145ff4a458cda1b943af8c3718a613046d3494794360c145228577128e343a522c5f308fe165404a82350571170e285868d0be626aa285c98b04ca392c2e1850b152e2aec2578ace8a17170c636850b14892ace06e8552948b170c54d8c6d1a49170e4c582651c96367c29d8ab31dbe19b40c9885723221fe45228e890ee6322434c837f06fa17ec36a86610caa170c25385369dbf19b463b8e8918f12ace1328d9f0a76262c7258ab3236619b476f8c4923221fe4715911512c131262578c489dbf30046018e2b0ff61f648204ab3a5020994336898b1c9630dc61c8ab31b3d392e0c98d9f06fa198429b809b1b93126c22f4ab38bfe14ec3fa426584ca31b45598ab11a4a2a62559c2651b922a944c58a97157631b42608ab3159937ee1df84709b93262c1328c6d1b9237ec6ff84ff1c96197c29f8471077e433460c8e898bfe1fd2725c98b04ca31b46ff8d998dca1d7c6cc4e3982ee38368978d3e9bff28c45444dfba3622a826e4cd2515352fae55b8865151a21a4372919d0ebe1cf45f5863d02ee1e8c55c4db1828246ba3d1c5ed06fa27a41a1834507b109964c587a3166a36c413284eb167936fe13385be84cb36c433686e508e20efc8ce873d0ebe308c13291d71635099660a84470c7a099470d8c78984711c463b8c2308d2401a6d8c66d0dca1d7c61d8c4b23ae30123d1d2810f451e1e3c38d3e835f0a2c0d74da78a8a14926d1c5ed0b351e8e3d18b1e9b3b1ba43524d999f3634fa6c1c3c308e135fe0de81c1021602ea6bec4c1223d351e00e803307cd351602982828a53111c2944d3f89824ada698c2550b3534462c98d0f8af615e45b74c6b87b631aa112c8570be6164c2ca83db044a2dba635d22118d6165263ac5f3016231d25d1cb3d09fa2c2a5c5cb8b174534161be837f18f60d0c6074b8b8a122e2a670cb1f0a062c02661c0df1399325622b847a990312fc6b54c7b811e00845d2429d804a08cc14e80f0846308c4607cc0f16dd31ce047837c98d709145b74c59a04a3c1c0b18fe893ab275423d4c3f8cce28c261ac49b0aa530ce2df85b904d2186a4d0c4471341306654a8aaf14622b2a60bc4fb2239303e07382a097ef0e6c13c839c97d72a9c546911f156d2f26036807308792f0629f8609088e440a5d3c0bb03852e961be837f01222b125bfc08f01220dfa5bec0d501be08348b14b6f958a00d40c7837c958b0d0c1a28034956b06f40e0810b04192ace29e913095530bbc15046d786f61b5c3314a6f96562c448ce9189223d29a633891da948b322c2578c2294670ebc22f4a31888e17aa514c4471079289e1379198944b12bc2558be0943715d43048e38942f17fc2a087f58fea1a624fbc1fd073927d67cd852493e30cc41a649ef8bda26aa4f6d19d2236263a31ec5ff088e44ac2f2828b0c7a0dfc0bb911e93d3215c2c949e5888e38d46fd467d9d1219f24ebc5ed13ad277e2df85bb13b312848b049cd81d645fa4e3c5f313b127162ff84588bd746748c486e30e8635f47ae81770c7a17ac4d7c28b06fd268626185451c62148a4c7c5450d310d462618f92856f19b43f686e3065a10241a882b7012a45f23f4c13703d206f22ebc5090bae1fa24c5c6710be6473a48fc91f0361260e11a85968f2b13ac3ca49818aee165a4bfd193072925f62a091a092f70ac41a949798a7e3df24b7d19d0c0a446c22c496d92da17442eb8bea92db32042ea8bf6924b17cc2c949218be2473a48fc66d1a2124763369156921b171c88e48e981020a22436c86d06f9239e2748cd890ef05dc1bf48358bde473a416c48124f210f23e1c57b048a16523d2c57b048e1652368c3031d25150e3338d470fd909964268c72813717b44b6406380c62c9404d85ef1eee099204dc09b0a86026c22880ef04ca118c1de849d22e23dac1d7803300c6024c2218edf054245fc1bd81770caa1b443d2856703d219b4372875f0f8619b48c887451a7d1f0e68e8ba08f4b46648c289191ec11b4654c8a9f0a8a0dda2a1c451093a1992132c09b0192099218cc4f51869099604d80630da2099418c866d0bde305a18cc44308a2127418c426584ca018c368896f1885099603186d101361e9433684430a8630c41328c3a8a8720b422191710f8619b48e287ed0bf61f647aa89610cfa13a42a186350b8209d421f482d8f46309a3e1c66d16fa1e8c61a47a580c61b446218c330f4713d44b043198c5e0c642f8823714091b460318a5486ef21348e18772847308e48cd434b878e) (q (ReplayFast.packedGroup 6 0x6e406e801f07be4d2423e47d989d632023d1c0730fd51e1e11b899a8ebb0f1c53c4227888e0f248168ea90ef605dc3a1822707011bc61e48c808daf1b943aa921c8c7b19ac8ac926c8baf0bdc15044d1826e13a426845c3828245a2285c1bd037e13ce02a814e89cb1a3436b40c98192132e6cf81931986154c07180ef22fd09960c99270844b0c148c887451a1103264c584cb019219e4132833d044a13cc272837d122e2414498894b02ee35f43c49031198d13ce2658b2b099603242798d2d186d13ce26580c90cf2099419e866709e62ffc4f28c3889e734b406444cb9316032433c8265044a13cc28584e51246132c49c450b9dbe132c6248c0089e7032433c8265067a29fc639822509e613940128027181e14b2279c0c909e6142c8d984af17f9142e8d98c2e89e7032433c8265099614fc3338e8910ae300a064c0c91672262c06484f3189619ac63384eb184513ce112850b09e62ab449c8c0909ca392a279c2250a1613cc2f68da709ca2a8443a87a302ee1e1c25844f38a1613cc54984af1595032628580c90b862a9c2798c568b87262c06482250b860994606893d095e139463445c38a1613cc54c8a8b0cd612bc55785ed232212c63fc88c88193262c06482250962099460a895109ca0cf461d866b13ca31e2258c2250a1613cc54d866b09822faa064c98b019212c4132833d235912c6064850b0462170c52a4231867a0d941ae837d03660e6a064c98b044a03241328231180a24ac223883d09ca3132118c0c904ca14fc112866b098212c411884e52262244a258c66b019214fc41e844709d612c2118c4c10cd644c461240c98a7e142c27985c3151208c46ff84470192152c73945c38cd6170c32a865f0bae30648c290cd09d237ea2ebc53f1d11170e3358d9889e70cf427944e5867a31cc53f8d0f0bda1e8c86684e50b2913ce1b38d2089cb063c96044cf84a6165a112c98b0449132e27f8cc70f1234fc255c17724e108961128265067a12ac2658c3b186e309c5ff8667088e46748c4837d02ee3472265c4ab044a133c2658c7718222f946758d82899f19ac5ed894d18ad132e1128265067a12ac265866b06fa05dc267894d1829133e22383c320663aa2265c66b178e46741be918902ee35f2258ca87173d12ae11284b1099e132c60084ab17a9133e2e18bfc8997132c255888f1809132e5e18c3f17b112c61128265067a0df40bb84b10bda132c5b584cf181212ac5ef44cf8982133c4f48774899f0cf453f8c73099e0efc2c986f11a1d132e26582250cd6139427e84f30fce3032279c225099612ac272c66b23622f8a265c22504ca0cf41be84b102ee13042f6853f1a7e1e243af87d9231e1ffc3b984cb09fa1d7426783bf0846386c33d8c208997132c6d68bcc899714fc22384cb0aee3f04275854b0a1e43fa265cd6f17e912c619e837d02ee2a0c33584b1099630342eb8c0a89970cf41be8177150612ac258ca25178908c65448a991542111c70942258a161a3431e84e518ea17cc4f791c913aa0f6c11884b1156e29cc54d89f310ca2a9c55c866b044a2b148ce868f02ee462439e871d197e110c4a344b189ca31d42f9868d13de47244ea83db0462142c2658a7b09622a8a265c4e518ea17cc34689ef239227541ed8231077e142c2658aaf096229f2265c4cb0cd6142c42a8e39044908c62f982310a591396407850b09ca2a345ff8c07067a19ac260837d233a05dc2a291890a491396407863d09ca2ff45e18b930a7e13cc2a5851103e639f422544e5901e19ac4bc84e5178925e6407850b14a618f44078979067a0df42a5851102ee2a12543c1f308952a1627e853f1a7e441c3c4918f084640b24bcc66b171214fc8c884eb1c05203e2a58511101e25e461b8c2717a2151426184f91cfa44c24bcc97917b60f0c6ee49798cd613044bc83c309da35aa4bccdb517c9203e3468979101e12ac5ea8447107a27bc5eb480f8a16203c19e837d02ee25e4541c66b1c1925e62e1863d095625e253fc14704b60d7a4bcc66b171a1404421c1f30c71203e4218a7f156e2a6c55383c3088e19ac2388b77101d210e4218979095629ea4bcc4ab168e2a12421ca9914fa19ac272463d8a16262c5e7884314fe2a3454d8aa7078613b455b84471d5205dc31e4843950629e4545884309622a52421c53f15262a2431e897902ee2a444218d3e950731ac2558a850a7e111c41e8377150e25e45414c6b895629f25e7c3651edd2d1e223866b0bd52c5600e802f029d291622f801f029e35fa4f4d1891a7d23262a088c88a170d2428549798bda19d470d8897a4963d548cc4857946230ba3f4c1931b29170e2558bce8a17142c2e181931b3e215c29d8781044a0df433083450a6e126c22f801f075e29146bf45c38b86142c4bc8f59112e19d463587e9166612bc58747e98cda1b943af91910ff22d1c2f5853f02ee111c3f48e2b1805225e4bc85c3112e19b48ce873d23221fe44f48b2f0c1215d42f3828b06fe05dc6c249e98bd614fc22387731629225e4bc85c318ea27a40bb808f13aa34441ed8f5b112e2b127adc5f318ea08c41bd4d118cda464437287f90ebe14fc69f87731645275663a85f313aa34427acc50b0d1a27ba7aac05f0aee0f9c1d6826f0b7d361633686e50ebe46443fc8b47165e15043b94d058caa46625a3c5eb1a7e) (ReplayFast.packedGroup 6 0x20d419e8655066223345028b1d14aa244c8c2850d15fa174c5934913846e15c433491c10f36130c35548cd819211de34689ab0caa19840c98d810a6e11dc46681be920b292c11b8ace919335ac1e38b068417082c1be819302ee169c3d3c669098615147dc45a7963a12fc6b583c9161d082e10585a68eef062c66144e789ce1a622d3c669101e1ddc59a44d186ca0e6a265c4cb0c1217fc1a58c628997346c11281df0aaa127c251849b0906143420584670aae132c88090f9020e0ea4259844d07ea1daa265c50d1a3608940ef81ff0aaa03bc251832f217d0d2e33a8b7a84170d2c1054239878e174c11c434b8cd21dda159c545098639ec34c420b8d1a03240a984cb0402203c8d28675044a082c5ef8c2d18ca31841e385d307e615bc3028dc10f4e169a105c4d10416318c5f084bf0565082e1058a3d144612fc2e2834a844b14342b5420b8bfe089410585d306d21a245ee44d189a228b2432c0dd0aa91346617822524ea30aa265c80f099619d459886690dc61d0c50d8b2e8997203c59880c90d1a054c40788c910ca132c5038b33046e17fc26844cb8cd2295c37284bf0eaa132a464cbb1175e28742ff820b0ba646142868b8c90cb203c58e45eb878e2f32159c3c70b9208e2112c5c50bfa082a064c2b30bd60324432822509f631ba436d1f3223d219615985eb0192089466c8c6e900308dc4ac8e928f0f0cc433487868eef15143bb47fb8afa49723bbc4c30dca1d7c4fa47738afe36fa159c77309f60aca3b9c6870565139e3bb84e68e3b1c34258463d8486094401a460b86fa06cc1ae45eb99ba0aca15bc3fd0b7d0ace11280c9056631bc6218c830cd60adc33083310c9a197c8c887f90c16317c26085eb25fe2322305cc830326360429b853b0ee638ac34c8c7f190a17ec41a84a710d90ade1598225019231bc621866b1906203c62f85eb056e2322159c225167a08941598a0c879b1e248c78db08567241448982b30c9a0cc433086690f0e08943348acd0ae2219455884c10a7e1e0c3c487fb0a4620042238acf106a2a5a159c90512260894334880f0566366463342b3844a068c498863d1c6a08dc33486e30e7e3a4c1e683c7233a1cf4347871d0ae2179c94182b30bfe182c07c893981421b3c38784b49263089453143238cd21304191463d8cd228c431e82371561244e11289131679245e2f78480922708941328669169e24e459a4905844a2ca243bd2ab0965149629287eb8ebe33d2105c6692322467410587c50e7a18ac15588748fcf041c31382e123711c5e19586348d0f19a43f3460d8bf21a52290c9f701e112ae1e483c71795089611280c9166e12ac1128b388a0b141423844d18cd21fac8e244cb86ce0d7426886868957132c11284ab165619a443b44ab844a132c38b84ab0d1a054c595836d03460e442b88669233a462488d84c30a8a44b429086990a4a0cdc30692cc8e2f089433484cb0e2e2cac43bd19d23122c443cec44706a11c5e11284ab09961a340a98aef14122cec1828b2b0bfe296411b898f0ae21fe43ce87170f6a3a4c15c89310bc912ae11284cb10ee19a42558a6e90ef089434681530a5a0a2c33486e30e8621d42ff8b3a8bbf127c2e045219c562ae2118c47722f1089606482251682032411282310996296c3368541165a17ac8c887f90d320ade2ef8520844b089448984cb120a2cc4334919d23124ae4887887702ee1484145863f056e282a482c6690ae2241433491910ff2150471584631665244e11282310996150452f866923221fe4489877324ea2aaa489c6691271241629085ea846308c4112446386d2200a1bbc05b134d089e275867e844b132c0648225044e152c59683770a822c4c231866d157e111c5148e7300c62b02231ca3116810dde06484cb044a089c2a58b2d067a15045898905168219bc346844706ee39cc23183bb077a198c33a8b3e920b03242658225044e152c4828913165924165de8b99175a111c2a08a311ce60ddc228913b08c612741de8f6b1775089e1128227120a245c49e4521a33a462495c8d5f0a4124f6334893d128e28c450f49478cd228c4347919d14ea1ccc8c48237257205dc4f8837c927b19a45ce89398ae2130c8888d5f2259248e198837c920b089c11284cb120a19a45388b95175e287411b86e30e7e49b45d049178cd2244e29e8912844f089c482c669122d089e57a8905044a0cf4574822715d524162658aec90ef21dc95c42278a02089a464c53f0cd61fd2400c53f1c551fae22183050cd21a3c38e82b9012a1b8c39f8e93077e11f231dd1910e8a3bca112c68d02a603244828b43120a032426587eb02ee150446488011246089431d85250ebe1ffc34c85ff168120062a08a3b18b60c140f985ff10021a62464c54111922eb2498c095077e110c23e49238a82248c95c875f0ffe1a642ff8a0a9247150451f81f309ee17fc3c8c7910abd241633487eb02ee132c48289178a82244e0f984f708952416346815315ee150433491910ff223247158bae91934ae43af87ff0d3217fc57a42b7846e0ada447c66923211fae06484cb06fa0cf41a287eb16fa0d0c1bf917f0daa0bbc06d80eb041a06fc063920f05051fae5be89cd0fd521d62b885e690cb064c6c08537198630d242bc369073520f6371857122a9203e0c9837c8fd7142c55a820d029e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc863358dd686270c8418980f08b1f218419985c28a1304fc6f144ff80ba45cc0a544fd849e492a1f1c543169d064613485ba83130a641bf412b85e63fda04dc0eb01da186a013c6710bda009c1298a8c804f17b4013809b016a093c677409b8bda19c48e78a9301361ce400883851175026e2f68027013624a431b832b0a2a2a1a04dc02715260f8c28c809b004601b403780d701ca053c1068a1110e213bc512409b8a32009c5488a9307c617b43e1809b1c36164c32e8579054a04ac0c49033091e00d44648191192a154c075861f06d6431c86b90ad21961044828837309fa2d8430490d8891f023c0498536831317b4013809b152214645498481241e40cc2a5836b218e435c78390d50852269a095cdf908f5026e0138a9307c617b43e1809b0aee163c1b5812b01b60c5c474412b86d609ac466832b0501026e2f687c31522026c15280270bda1f0c1f18a9307b62a6426381910a6e373c08b81a30d3a14641b5850920a242b47c790cb090e021c0e88b5905ca03ec03591dc81372a445498189152217b43e182a50256165401383e315260f6c54c81170a32068c27f859d0a960dac82890ad21aa2d64373926b2472424c1368271013642dc78390d300ca03fc24744ff8bda1f0c01383e315260f6c54c85190ce213fc01383db080a152c549851906d61a1a27fc12f025a2a8227ec36b04d641448568711212504ae5488a930256062627e899b070a13fa095ca910bda1f0c01383e315260f6c54c8133026204ac0c480290a32152c2f687c3054a19c4553859d06d642b481290d51c8e287404482e503aa198c4ec86130b661844865909301e2124c10d80f30f5d2a9e3388aa186d619dc7238662953300d45398931811e023406a80df12612a5618b86130c69123e247890e87c717b41f18d30952717b48ae4a91804e19c441a40278bda19c4013824f151b374c2ca4a8b821202ea542c2011ab5003e07c800e919b0dac04082848f9f13ec46640278bda009c3e74a8381be154a013c5ed004e18da51ec5b30cc5275e10081c2804f0cac54289d70bda2a0c12a858f04f609b413c83e71f8200b401383ad147a13a4543c56b03f22e0a51ed117147a145486b90cb215a3e3c78390d32126123420f85a301ea0b8c3544a8587de45cc2f689d70ce20cac88b8a8304aa163c122827b04f214241f38fc1068e07ac1d683b30cee16742878f8f21ae434c8658f0701f6453a541c329062e17b4338924b0b2a195c32f86510af62eac135805306d60a12284c509133529f606d8d8e94eb076c8d44a7380ba053a12dc4a30c3d092612d824893eb070c0df814513e929c680d8ed7244e3ab2537d1ef0bcd281e50380a693eb023c01a4965812627d204dc09b12ca4d22522c38513f928fe873869721d523260c888c8947b0bbc1514a3b8aa614d2417c045105d28c611182a4945b0cf41ae49f5875e00d227fc4ff16be140c5b444ff89fe27d2512ca251f963acc0b38fa8944b2894762816d201928960b081631db9288e019802f0d1646a4076922c93ef15142a08c568a13338428489f690cb03644324a1f8cda31b250ed0d50d2e4362505cdc90a6d06360c68532940f36a422849f795fa2c0427f8b0a849309244f289f6929b253457c49f7828a0d724eac38515a5269e4ea8385134d27d62848b5a93e704bc33149f1882e10bc78249ef8b2a197c2bc857b06be27a60a2803493cb0cfc1a0803493ab15045c749cd85f209aa49ec93d156925662a08958935b02d423f49a78a8a2d724cdcba3165113f64cd8b91175213f45dc499b9716140c27f8b8e92970e144a54979a16e0e4c83049598a8a309a4a6c38515c9252e2a28b66928f049c09486628f2b05043ca493d83be06f2498c20d0375244e05481be9193131c29948018a76158a3cdc49f087d14962788912846313c46264225841613a406482250bde20d42b585630c9a203c1be81b508fe32bc22a9152844b089427d820a844b082c464822509d203242b1853b0eee08c42aa880101c603bc261917f02ee1492118c68d03260df433083310c9a1e1c53182310d290896112820b09e22812112c8c9041613c411284f915f9089659280c916f6089468d86550cea07e41be880f036a155424d847d06f60efc1458a55046e3a4c3cd873d1ebe21d2466c4f11199244e27c8bd4919b13e45ec48c9841613a4064856b067a03240fc875d06fa0d7c0c988c901de15542b148c999ee14b242bc4f1147120062788c308f4f171c2e88ac68f0f064c29b475d83660df2343d02521aa138c8654643875a10122f5c2871f4e0a022d3c5c91911132e554837a84171a1c1054323879217aa105c20b06460cf45318d5316510c8e19180c90d1a26ac2fc84cb0c86200432a8b7b0f0e169a321c64302ee0cf41a2847710ad190e40087a71639132e19e832309962a4c3788aa089970324191865516f6200419e83310cd215c426585a70982190c1e4875c90af45fc18b863505ee0dfa400c33d068a198406481931b0214dc2a38a4489970cf452a44778032053c8da43238646032432a8b7b164a12fc464432381920c8c1008856864719340648835067a0cc446684770646132a3c3c7871261132e48984cb1002281a489c4cb122524c623883c71401200657f83c702822002489c5710cd22abc53e84bf239a26b2466c64d0192) (q (ReplayFast.packedGroup 6 0x354040840b0c42038c07080df00561a048cc86890cea09ac30f866516fa2cac247468180521a0459791b48d030da413b838b00320354040840b0c42037c102848f902a00640148149101a02340478fb517122e2c2d192390bb61c64385446d85563cea200cf350b0e3cfa1c5c093011e0e2c32984010a6e3082200c38b011e024432a838101aa0064236914508020d9c0408d1b011e037c33a8615011a00a45958b2f0376205445488b1011a023c0dd85c50c0a208c40f446d8126194c047853901c200ac33a826b0caa035400c868116d211b4344808088db038406a8029003200ac23691c90bee0cbc140825d06ba2df40a5446d8c2a11b21c5d199230a469407180e101be035404680290032023c1b3827701020e2c30d8b7b08722cac59781bb102a22a4049808d08fa2e3c746890888db11b4247890992121714488448f8126123c4a78971178224ea247c5c5128a256c514893488db25ac4a48967126e28a44854083810611b424748f381c2038c30f80e1005609ac0498ef1012223cc77a859f12cd11b645680e1005609ac07180910c3e11b447985a3115123ce77585e11de911b6070802b04d6024c5c688a88717038c0709232810716742478093011a020c048808f116e45042368cab11e63a5c75d8ec71d860b9424983a900d603ec1c5446d81c6037c6118a830aa602440498efd011a3a74016801906960fac2368ef89507024c046802d0032023c1b98e991da22a0c1a583eb1d9a11b623e841708d9308e61080e301be154c0498091011e0d2c29b8661082e0e0445e48f38132167404680290122023c2718ea71da63bfc1b982e511e61d4c92091eb1cb2398c77481a30352454475a48f381263c8c1d4848d082e0fda236c46d11e52a0e0718a8296d32dfc66a809692830244047837f080120ae048808f1b891ea674e8ee305623bda247cb690f522504415848f1843038c06f8554905719840478ecf01223bec1c0882a9283023c7678093128120ae1b988d48f5319d48cc8367105616740478ecf01223bec00c802b1dde086c91c870524823084773825d05521ea2610c0911df6086c0478ecf011a3a8c15787a89057024477d808d04e609bc78082cf1dce0aac4154b69984222a24a0c53516d22502610c0e301c200ac30f826b183f3c842d08eee8e8f17cc3a34c19806600c41a34c11866e04ec1a74abd957a336a607c2bd24f130066008aa4981b19bc3398acf02823132605c10f1f4d2b0620c842515813026337851497eb1a4c31b4ac197ea39aa55ec4191cd51e9e3d38abd0b962b02603c673112205044244c0187922a5a5ffd2fd0b75148631f834c86270c4c2904bfd840215925face5f00be2f725f5c2dd05212f968f1874a97c711d41f64be18ade40fa5efc46b12852f7633887ca97b719c43378bce97ab27440a0899297a304dc33991b510292f3e6218c4d0b8a311a5e5c6711796172c2e88c3c979719c462085c718892f1e095862e881f01242074585820e16122c5c2fd0b150eee1dd852b26912f164a38034978719a48ac4bbd85360e025dcc24f0bea1652095c4a302552ec60f1837c975f19c434a84790bea445a19ac335069d2eb607f862916652eae2ad81f48f670e4c16f87b2951701345454ba9a45a0ebc05345738bfe179a27ec5f509f90f06158801300121c1492686ff01f208f42b983c1207d2e8e2f9859a974304940948532973b13c46234b9985ba2bfe2d18afe8ec312543b04b9581ea01e25c9c2f7054d2e461e28588971f2e3485090f10b4a44125c6cb8d213e167c8514b8d8b4616848794b8b97163d025c4cb891e6d2e2e7e381a71f752e267d981a71f7d119602182b108ca03e2392c1f50df21c925c1d22b02e6059c8124b77823a060a5b5c22f053d2da678e851f1e312d9e24d86ea96c33eac7fe84e31fe92d7e28d819a96bb4c2c1834b5b82ce3eaa5aac36522892d1e1d4848d07ed2d060f2921a967b3e840b38eaa8b0b0b842c243b3806600c41a383b29673022416d82ab23752cce16d830c96631c243674b2f809e053a595c10f04192c4690d815d01b2006c0404b0f89320ed40ce4b018b42485c38587190bb12bfe65d83f7001a004c3d74af98e6633b2576c41516a92b361d78dc8959703fc91d807883cf017c0f3825c958f121425a4abf80be097255cc36704a634141ad4ab786c6200a22ec49b08b9215e27d8856956b043c10348e9820e12248dd458b8ae21cfc3a188e90b152ac63459148955f017c4b24aad8ff2188c34c483d8cd220f2555c5a50b42433a554c37d0c9a0dfc04891cf0bee45fa553c1071a511a961d3804b0d492a860328e4e8c5b18b434a4a99820e0c2425a870f0e512a462349256881f0e9420784cd079d2a1e038806d0509288e07f8078934f337447740e5934e039250ec74d07a122ee11a828481cb227445d889d1b4e03924d3ccdd113924ae8138fdb1e11170e24a82130b8522ee6d3887a81cb22742a080e901ca154c45d892b0046005c0a7851302823fe24cdc7810a8222724bdc14312392546271909491fb058c0b08ee091f7181481a48e990ea08d414582d0919b01cc03885c0917740c449584eb12a1210617088fa8f7317d460f40f981f221023d2c5f50f491c4633688fc8d5b1a345114687839632722e1c5a50f721ab21cad1910fda1d14196897b0729) (ReplayFast.packedGroup 6 0x24ec8dc42e78b6a3d047a480f3007a107c03c86b90d820b9c3938f3b05b60aac314830885cf0b9c243848b1e8216d47a542e782263ccc07980d90112339c672872505ce3d2c2d685b312ce25ae0b38f2e92cf056c09689f28e4b01940b3875b1e5e071c392495b89c61c1a4aac489264d253e79e826f1e692526036811101e125160e582df0eb5154e04482e5245d031606280cf090e1214244848b1e823d0c7a38f4b01262c3c09585531e751fde036810f0d0a077c2b08f3f165625147a083a5090e10347a48021103a128c07882d905ee0be479c87f71e6d251621b8ad924ea145a49dc1c50392071c7978e3f1e6124de2d18f48926b00f4485c10100f117662ec83f6903b23dc7a286851e7e0e947a583a30c463cec13d881c91ef008408788f700da121c035890b001a004c1d48f43126a127449b85a31e6e0be407881c503be3d1c2ac9215125d24de087806d090e137426c8f2f1e8e077472191e902563cc417c8f3b03a23cdc08392189217242c49acf4b074624ba485c10f11ee121c48583f70b46137426c8f371e5e3d1c17c81dd094647a2485c021021e23dc03684870eae48a48e3876d126a246c79d890b122124d6914876d11ee121c2518f470ab22444497cf3b123709fc79e4911820e18a425c490b8ab23d1c0ef80f105b20bdc17c8f391e6e086c2d1829092130e8c7a448f7883210542068e951e8a1a1479f48f385560c2240ec59f1e7e10042088e570bb320742ec43bb89360eea478c0892469237e2979170912b09f479e48418b3a0b743858ce719ca4da4243848b09123d047a58f470aa63ccc0b38f2f03ca2102385c003001622522a9c59d03be127c03985b51e6e3d2416e80210aa603c40878e95085e219c7a1870b0d39219e045848526d11c2e087849f02fe219c22045539e9216d479b82dd0b3a0bdc79c8089043648e43d7870b0e1e154c460c4850d3a3d0a2a9c1df093e102c2a985570c52121425d8f4308ce129a433c8ff075e077c24d8ce719ca21047408e95086a4582420c15b23fa04b42d5470782b63cba1d1c3a31082167c20b82e10c4e041c243806b19c623041fb875724521c0c38385d910ce467439e8cf111bd230600682e1020e121c03588c111bf0e2491748c18026002431382e1020e0e8c18482a90b3e105c35e926b00f20a4474a8f3704e23cd415586d51e710e8e20b8627020e121c391872924521c3c72b8aa709720e8c1d4854108ce3d0c6e48f468ec33cec170810708321d8479b88c1118709bc79e48c19e763d242cf84190c4e121c0838f35007a01e436086c30e061c3c2ed8cdd09711c967218f3086df0dbc1c981cb0e4922f620684191e2522e62838a2e916f2bc41c28adc91632bcc456c38515bd22a652289fe8c2f185c144488ba0c23b5c0b5900a910b221415782ab1ea522167a782ad202921be23784691e8521a608088c31045218e1d28e5690b3121c2ae84150971214e7488e6b0b4a3802427c05f07d9209e02c8671075e2f8a411c469158d143e2ab850e902b20542d085a31cdd2056702859f1bed202e02c8bdc8d5f2af420b842f199506560ca92708a47272c0a0898c898313046b285228aa3223c3c940e38aa2038c0784665826206622a6c1ef0a9911de029808086eb10642068f168673007401983ea81bf0ce41434083897e2782016c0930122023c1c086610a6d008601687d722320082016c6af0043037c06a80290cca020c4aa8513102a0084103861f08ed00864978501011a023c01081bb06ea07bc4134021804202340168029003200ac405481592aa24bc28080df00420354046802d0052006401588f1041a07cc1ba880b829627d40a74375811a023c0dd8fcb027e209a0f8c82b012d038e07180df0126023c51d40838106038c01681f103390ce6125832e83e349d41308b7f0cca208c06f80d5041a0064014814f011a023c0dd88150672213c1998869101607c47da83751f5d213e4278d531181208e42988df0b1e22e219cc0df01aa0834046808f003200a40a781bb102a2474434833910c5203615782ad1fa5199604180e3005a22dc8b0834b033903d633491c48107020c07a861f9056246a07ac82b01e909861b3809881eb187c4454083810622dc1c580f504c2037c014815b01aa00640478149040a01d4332816302da4002332cb3d1f5d187e1c2888481eb03d4130d1630716037c014815b0cca461433a80190052053c07080e30c3e024c048826111591996016801901be03541068c7b0a1a21bc1f38371117a21642c788f686e3107c76d40f58716037c06a8205102a0064014814901260234047880d11e60dc4332888b01c2023401581ed1e6603d401c8ca70b3a168c1358fbe8ccb037c014836902b6406a2cac5f32391020e0418595116222da2cac0830cca165441188a88b2b16545dc827f1211165613d827f01c203545b4832f0bda1654484c651233222da479cf6717151ea63d488f31d360aac74f48f3855a0abc77246658cca020a411c0e101c6187c015826b1046307a458c0e301c23e6440f85ed0c35208e2d188f2903f15dc33a85bf144e492a332c665070a2dfc44246658cca222a340c2770b7d1996046809116fe474404b438b92822da2041c083071622da247c65524e50e2e1c580e301c2123c1b391990caa19d430f863504f60d6a247c38b0032))) (q (ReplayFast.packedGroup 6 0x1a1c1c781811e660e440d181a08db725547a083f71e5e021c0e7811701a213747a284e31e8e019c8868121259247ac5ac83730db6068c343839103423cca4b5c9551e82121c171859d07ee3cbc0e7808712aa3d040688f3d04ee1a8c74a446d88da3cda4aac3f71e5e019c068803112aa120c24f849909423d1c7a18f4b03ae022c1718d390e1e136c7a2896b080a102c2198f3f1e92188c411496b92aa127c7a383f71e5e120c0eb82e301a212647a1808b00ce34e438784a11e96037400d83fd01023a547a4842f0c464d524aac03112aa45823f9c60f0fe5001e511800704bd255620583f71e5e0344018802303aa06742ce896b1d2a3a040b38cb31e663cfc7a480c5007e0b8c4aa8a911e763cdc31485b5154222be31a88ae95231c2c499496b8c1e10dc4b58f3292ab0fdc797806701a200c454882f105de3cdc79c81d501122554171922e95230fdc7978023005207943d74a83885e3d2251ec9e11e6d27ce077826a92ab49ac4659238929f1b9c935821b04bd1d4e7a1859d161d18662d08f4887ef079490d43a986fa0a9a195c5af0b6e198a173c36d054d04be79981671d29034658080d11e960b844f940d196020b64017826b025e12847a0849d1e860ea42518f471602034408b80310036008c0148ce719ca16747a4841707ee1d4c8f582e706da2b1441b891b02663cc2173c2d9005e0a9c1728f38825f2c0416c8023005200bc0f280f1025e0a9c79c82db1e760cac173894e86570cac30c412f80520b640118b010062006c0178ce719ca2b14097893b84d6246e2d68a3c825f2c0416c802f03ca04bc2638f2f04d616d47a084e30aaa3d1a108c1cd12a9009601781e50e0e167401282671e6d00960ea802b004a0794108808901163ce47a182ef09321ebe4a480f11d2a181e08989f484230bac24582e304221eba200c59d0b6a1e5c7a042bb89ba3cbc26c8b411e8d079615d8e9503ca102c30384011e810aee0f286071e8203b421684251235079615d84891e8e079449d8e9483cb0aec2428f430c0e3d040f28f45147710dc34e41e5857612247a381e51e5e077c3f9c1691e65100607680d914750aee17182bb08021fcc74a4a3ba2c228be00f80808fe728bc79b82e30fe60714174893292d705a47a247f38c0e3d04076808b010e3d0c79883b503c2078c7978f4709b6458421b8f448803100479987f3010e3cc40f0896a8fe70b8c15d8a2f1e6e07143f9440185c60aec5178f37038a10040ed8e951e62021c3f9c2e926d10b8e080810515050aee2ce86071e821fcc74a860f1e6628ec21a84371e923cfc7a2855d15ba181c7a08b0f145e3cdc03481c501d63d0c43783a709661db43b4874d0eb62a4417182dd1e6a3ce479d822305760a8251dc6071e8203b420347f38b3a181c7a081c501da2c4451d84031bf20eb47a18f3f01161fca588ca2f16030ba479b4a3b8b3a28ec3038f41038a10cc79f803f15422b760458adc8fe700fc5504607945e3cdc5808f2f05d2077479981050fe63a5420c84870d5216947a58b011e5e0774799810503c23cc404381c5145e3cdc03482e903ca3d1c3f98e950832255431086068fe72c047978b11090e2c0479781e11e62021c0e28a2f1e6e01a40ee8f33020a0ba4917922903ca3d1c3f984d91e892c062438a2f1e6e01a40e284dd1e8a2cf4799810509c63d1c0f18f3105d2021c917922924d6059c74a8b010fe7102c21c8f490fe63cfa580ca2f1e6e03647d38b00967b077c3a04b01a4c63cd256fc22f054d24ee0f281df12752b765878f42945f07145178f330c1e076c0ef8e951e623d1c0438f3d04e609bc7a48f3b1e6a03fc16f803d148b10bc5224a2f945e07140b38f2f1e7a07840f282731e623d1c7a48f3b010e2b74032842f0912485256ec1671e5e07942ad8f46958f040c07f8a839e66183c74a498d85c22632522c489154128ee7a28e8102e607747994a2f88da3a524fac1671e6527ce79d89e184e63cf24c6c625061924ee4b58f3292373d146598f3e91ef0404550421d8226087240ec2f9094218623fbc27512123cea307c40108db09dc79e44019e92043c79b881d11ee3d1434287f71e8210dc307915f1f4e3ce400f80371e6a100410d846c8fef23dc7a287f71e8e1a1479f881d1e6e3d24010810f0b4610441d2849307ee1d5c91491c70eda48e479c82f712763cbc10e849d1e86246c79d810712e318a4411493b91ee3d143fb874091ef24ec40e8f490042043c03688f71e8212843078f3912e203c410e81df1e5e136c7a34971903a3cdc7a482f31e76041c314889504360b8c79f8f350802012c15588f3232e08f2236d20d0b3a48e438286ff1e7a08f413f846c903b207449dc6851e8a014c7a4810f010210d447b8f40903b3d2479b8f4b1e7e25c440e8f45084e225449d481d9e9625c479f8f491e6e2074211893a903b3d240878fa7086e20747a049719e921894497493b9e6a1004580471f881610a420183ad1e7d183e250810f00da024417b80f1043a077c7978f4709b63d1421b915f003e276208cc2f51e7202241788f3b05f23d2c03382d901de03ac083848b0c4e34e4964871f23d6183c2f086971e863d1c2aa851b0a5e3cc408c8373030d1c963138dee85cf02242da8f4100d63d2407980dd01b2036c06a82e71d2a043c4a48f331e76121c31482db0556) (q (ReplayFast.packedGroup 6 0x1d4a090c21b1e72024406781191e8201cc01280e11e6e0b740658e95158e01940f283ad024248bc0458f43093203c417b8f4b030e1674385840b0d39061e0708f370c32229a090c1191e8204848b0812102323d0424c8f43011610142ce81868437033c08c8f41004a038479b82dd01963a5456380650112086c4789037245e167438986bd03423cfc1d681211bf248347a18f4b0bc216141c282968243032c74a86bd03423cfc08c8f41086604820d0c03f084a242a0c3c0cf004a038479b82dd158e24ca067c0cb1d2a0fdc74080cf09123d1a067c1191e8223fc79f80cb1d2a033c08c8f41004a038479b8485084a3d0c1318b0e823300940708f3705ba032c74a8ac70832121c49b86a881c3009417e80cb1d2a061c17c8f4b01c21d847a040e181c2061c17c8f4b004a0bd479c82d9158e032c74a8f49085e08a41348f351bf20682070c18705f23d2c012862709160bd479c808905b203840388ac701963a5406881e5081608a479a822112123d047a483071e8e0bc42ce815b1e5e075408c430781963a5403280d103b229143ad80370ed211b2114c08900ca00f4155821500f21ae436092550e4e0a4c95a8453060e0e0c300875a8343088401280cb1d2a061c17a8f3905f23d2c16c80ef01c201c40688f430bc2068464f8f3f00be00d41d68f41083e167c1348bf0830f01c401282fd03ca3d2401080f106e608a47a083a3030d0dce0658e951e92009456380d103ca12447a085b5093e12647a58f471e86099c0ad840306e512462ce848301963a5421780250c522b1c0f283a31e96128c24e8f471e86477c3ab92290e4e1db448887a10aae3ccc1068391175a0c3c79c82a90da9114e16d88f28807075c79742eb807e10944344025804a3cea171c419121500967a48a3d004a00840f285a10b463d2c7a082f30f45009601280cb1d2a01c479b80731e820b8c1748487092500962488f4b01963a540f28403004a3cdc2e082eb0c1e114c79c82e3011248e4935851707ee3cbc0ea848b1521145e0658e95085210c479f8f4511fe122c4718f46804b100c2488f4b0042079497e80251e8209b479a82e30d45009624180d1093e0ffc1fe8f470a2e00dc012915a8a2f032c74a842f0c460b8c48586c10d861c0c38785db097219e42ab85590a2e3d12201c40314791a8e0658e95007a03440f28ca71e86126c4ad8f46880712447a580cb1d2a0794175860f08a63ce4171923923da1ae42018f41092a124a201c0cb1d2a1c7c0658e9500f200fc1fb8f3f1d020eb421984028c1f0bac0658e9509060b8c2498f41093e12647a38f43085e07644334493883e1aa2248c02101963a540f282f301e20b8c24184a1093a128c7a08f431e8e477c0459229194e00f479a826d11c63cda236c035075a0ed479f8f430846208a065c92f08da03440f280cb0e0d0a4616e8487082e168c488876d245249ac58b40cb85ba2b1c7a4860f1e6607240658f41090e105c57f40cb8922183c79981c905ba01a47a48629158e032c3f98f45086e230497340cb85ba3d2404580cb00163d0c1da849909263d1421589110eda49ac46582908927022c51d8f428923183c79981e50aae156c7a384910116021c7a1924f1e6112463078f33039222543078f330aba3d142ab8ac71e923cd410984911e8210dc2884491890e168c90c4389890e10343f841879e96128c0c38f4684533cec3148ac7094212647a58f4304d608841148f350fca3ce21b9c42f00ca022c17084830e4a2a847468037075a456a178c9e1093e3cec0ce83ad1e7e00fc1da8f4305e23d1421688690c523d22178c8ff15063cfc587803f1e863d244f08f3b0c5221a2131cac7108106860f280710d821c9c35c8065004203c497e82f91e763d2c563849107122632090c0d103ca056c74040d1806225547a081211e6203442418493091a1b6c7a340d185c60fdc79781d512aa3d041788f3704c606847a58373126e034417889331e6d06861788f3712aa3d0406885a5126606847a381211e6200c40458f4309361a8a131c1a11e8e0484798803101de098c04586db9e861a8e297934884c70bc479b83f71e5e019c068922f24d6098c7a582f70db23ce2131c9551e8203442d2826285e306847a386a305ea3ce417c8f4b011203441788f3b158e0fdc797806703aa34e408f86db01de07942aa46db82423cc44aa8f410a3614bc3cf8f428d4704847988133026200bc6738ce50db61a8c74a89551e8227843b046db92763d2a351c9550fee3d021c7c4a302fd0dce0908f31006200bc044808b1e723d0c24e82a7032e4d22173c51b10c9048617381211e750b9e1c78f4b07ee3cbc011802903ca0bcc3d7838f1e960fdc79789551e82128c3a041a192aa3d040c3c3f709c63cba090c187158e00bc0d086db02420b9c79c41a192aa121c7a04187958e0e3c7a581a11e6e0fdc79781cf12aa3d040688117006203bc17b8f3906e6253c36d8187091a146c9a48f42871f0b8c4aa8f41092a0fdc79781cf01a2021c0d08f370b4a24ca0d0c02f03420e3c5638f3b0d0f0bc4135438f83420e3c1fb8f2f039e021c4aa8f4101a21a1c7a58f3d04ee3d2474a859f0d451a1e0d0802f13990e3e4aa8f41005e12544e68f4a834325ac7a4412192aa3d041fb8f2f010e073c08b80d109ba3d142718f4700ce443409092c923d6) (ReplayFast.packedGroup 6 0x23bc1a587d711ca187426c84db11f522be27788dc90a317ec46688e48faf19fc39c834b11ca3df43fc870d06ce237443088508cff23b4269c781115e23bc27d88af11de444c3eb870d0e7201cc03688dd097e19fc4288141087a0efc269467fa47e19cc5b18a6911b619fc47048af8e7201b428688ae8f0322742a08781134d244e0fe891293eb198c1bc8b6a86eb499c1ba8f1e93c30f7449249cfa1b6433c271902892db188c31490be920325b46418901191521ae047886a8923124454e83c3151d27361f583e7137317cc92549ad875a10d406e916087a34194314905e871311bc022840d074a0e245f283d0932b418c7c881a720a526462238150931b19a43358c4292e3121423584b32556028a301c5f10c6d131e3458663098e131401a45858c0616142378f5692d717dc240495b8916189c25c49558ad6077c2b1494fa22a31e42758c4c927724ec0e381cf201124ee81e9002832f127422f4135832e131c09a4937820e108c4b848c5812223123e3c0870f8d24d623485e49267019c034901c925f01b40278bc4923713c427d8b288e4b122c392480d901a000a484c4dd211d238e5248a4b0b8a291a45ec63708fe043447147a58bea22f43d283d891e70d8c54248f183c6126c8d5803126a123ae32a865f0b75238e23f91d908f5232e06e80ed0409230e2e4856f1721230607c9207246d1bf634d86fd047922f62c98d5704b2166a457c073087e1ce2453c8a713290936120824d00690e0e1d28382914f0e144cb422b84560d1c1954895a2ce469a445cbd5027e04f45524885870a2932436cfcd11fa4042172c2e905ca4222117c65f0caa196c330822f12be2e4c2dd486996fe45fa42cc10510b10dd620b8374844b122c553420b8b0608920e8c5830415003e0e8800e891b12348354867885e24d240ec5b51039218e2f7847a90832f2c5ed483380722e523fbc49d177d02e60dc80b886e706cc1b9429d86860a723f3c48b0fcd1fce03390e28c170cf430547d380361f4a30bc69d08fd0fa630b828680b301641d7847507d11fc62088862885b10b420a88bc885b437c210842d1e1d1f962f983dd08f51ebe3a980c88f5b0c9c0fe83a08f4719d4925826f243d1e7e22088eb087d05560ef815482f705ec7dc47918946186a3b0c6750aee492c51389de8eaf02fc3e247538bee473a3a0c67124851c1625f85098cd61422358c13f0d6245ea15dc24505751a7e341837a87830f941f5805908fd0cde19b8c890c12322a19bc5ff0c0a321a0c2d0672056059c786413b842601a41588043010a1c141e0924d0dfe1a7c0c2823b066e04ec48e471f978e18da385c05d07d5148e29188851ea11c1e089820c877330641dc46db80ba45cc0a746d786061c6a369d0592032059c77646a9888e21b42f246a3890e12d233cc045079e2cc405046198cda1b5a16cc06b05b1183e2d9891b04560d1a255c4ab17ae0f146014607864e0e82300c13d028226e22e7c3dd1745169e2358f108b0b180c817452780ba2db41f54523812a221480982b1203d145e1dc916089330074017814a892b036c5ba4493805e00cc6a3874707d51246540846d94f20f2453d4453828e05143fd444d86b239c2201c34b0cea483c929919906ce10060a683f7965e04940df43a38a4604fc09e8a9e871f042c05e4383810e08546ce8b5880af016c02b81c0852b0a541bd419b824a066a1b9c12503b6066a05cc10b00aa02e218ccd0506b90c1e1a0815c85eb19cc8cc83550cc50bc629f87908017002c93482f10baa173c63e42f1a4d20bc4642418d8a920632178c58324d2169a16cc863092a48c207bc04501ee069c73481828577355c2cb4297828e001a059c5f10165098e2cb865f06bd097e2bb8c12845317dc16b4221844204fc0a089908443273c09e8aa28437141c18c41e58126126c7f04025804a3e247b882ab1f01061e2a08c50825f150462a412183b62ad208fcc59023e3e940b88ebc823f05ac0b28eac8233111c718852681c32e0c44540d1868205146dd40cf81ae467c557847e819717dc4d640c5891207643ad4077829a29c201fc04f170100de24480fb08d6147c0c186ed0dd2047c365844d00120282012c02521560abc83d402585620ab483b400d820a2de2005cbe910662fb45fd400387ee3cbc0658e9513ea000c01281131e760b847a583f71e5e002c7a082bb09c63d141c78f468017000c16d8f3905c23d2c16e86d31e6d000e01280d7000603141fb8f2f019604ba003c33d06bd000e1fb8f2f004a032c74a80030c0e3cea001c02501e6032c74a806507ee3cbc0ea8003245e49ac3ad86b901ba003479f800b1e6e24cc003859d00ee0b8c4758f4080170fdc79781d501963a54032802501e6000c3ad86b9001a3cfc0058037007a3cd4110802501b6035c06a80cb1d2a0344135859d006a25941d68f431e821eb47a4400b87ee3cbc0ea80cb1d2a019401280f300061d6c35c803e8007009406b80d10112022c0058f391e86000c79a8223155e3cfc00686b923da097c4618f36801b032c0d08e9480070bf40658235050600940658e9501123ce4006800305fa03cc3418f490c5210bc03c86b923c61004457403f81963a5401280f3150601e2012c02507ee07547974025819e04647a0802501c23cdc16e80cb1d2a2b1c0908f3f007e1094550870b0116)))) (q (q (ReplayFast.packedGroup 6 0x2b642b3498d937e07cc4ed402d805a2a0a4adc10712b5124e0158492928b102c5504929820a24a246dc10511b51d1e3a386678af2279a1cac66713190e3634882d7071a0b52067c66d072902ae05580ce8e4b0b84392429d80560a72249c01d092507360818944801b0734006436f82060dba01bc1d3006d2a862178ac0953f13ec5ce4a9b82162eba494c48715d9236e0e68baa8d4b022c352424984922a02450d0c9081a433a404c3630aee094c26786b7068301745ab425f888a05741a0835c845f236c18d83631c0e092c339825f045d02b62fb80ad10111c7e5c985c0845f0a241178c99114117be2f789290e3d02c605880609523094402e836091cb13a42b590328d03239435044f58d0210f2119c2670465097e2fb825e89df486c0ee839a84bf0d8c339824b0636236c703822f05a108ce14d823284ab095412f43d389ea13bc54d4015802a1c241e945c79686171c5a44a878d060b42031c0630a69061e2a28186950b39b438b421b8436171c45c4135868a04d253dca8104a2090c53d4a838f02203a540c35b06c2051c3ea4a7b80da1f541ae4a7987ae29d61fd843c94cf40cc5124a4d867a1a84524ccf706f5291602d803490e30cfc438437186e2105c2118f0e947b094c4dc4a3b829a000a513c3c31835284610080c893df1fec2dd49e981ba0cba4f3c3db124927964a3814a934f15dc90f83ad13bd2136221884c933739c4539859692d31a342d349658d1a10b2416cb0f1059258642a828292bb1514627495794e62cbc22048bd81b22aca431c5ef11790f062f783c110c51c7e2b1871f0ad5249e02f8d4491f715542b34603863e180a47ac28f215923be2238a6682f7130c2a2817a91db0b7c06242038406181a473c33d22de0d8c472c25111c30df451688dd824a052a46dc33d06c6381a466c5431615231605a81be81d32c0c0748c169167275457348758cd240fa18ec28f10e90c46188831d01e122be8a183e8914b040465348a3914611ac2348f8a914743142378f8c802f005c234846f1d49227616d908891230a14140888d82220202440cc190a2d21ee8328f0b02ce40a2438c49906bd1fbe19387ee80230044462486b802221aa263c011098d0936008824c8f4b00443d2471f80221c7a42ac01117a5079600881e4892700442494851802247d23fdc0110ff5114e008845290930044557431380220c4a408c0111aad038e00880e28fdf00446ba412b802204aa3f4c01116dd1f7600889ee8faf00444b24249802209223eac01113c918f6008863c8f030044562477980222e923a3c0110e8d0f6600883d88e7300447fb46b5802232da359c0111a9d19f6008892681e300440784035802200d22d3c88703a1162e22380f48a332fec5e684af17cd134e3a9820a885b19cc5b143238ce6448215dc5f7016a0b520a4c6b30b1618aa074cb090ba22c2a073d0ed21ca147c82a40e58fd21e1a06bcbd906462fba041c345067a0522039c011057501c60ed81b3040901be0dc814c80db00440a389e8804700bc14d8a74802f169c75040118106005c1b4801101d2005a008c0230106005c073806d002223d425f84d111ea020c1008509102101b64cd80168047020c00b84e91c15005e037801717ee020a00bc0170106008c036814f06c62a1a036c08300e219f418d80d7002e01bc5d3806f00da10b4038923f1e36070a037c073010601c41008513247901b603880830ce601b410080e480db01b4037822d180e347a037c06f00da355468c816d195110b65e4807390e248fc039806f00da1ce4269889d0a32047c87b869521ea10b48d988f489a701c443887390106080435a4071916601c442484fb12c101c6459867d01060d8c3bc836100e201cc1ae848f046a1adc26988a30fde22923bcc023002e052a2e1c3a50b85134e129808306521e043bc84d30f03171c2e889688ef3020c194825312b919f63bc8849116619f4039806d087e13a46bc88908ef3020c038806d06c60a1a33ec8710cfa1ce6041801114220d8c94088548cfb01c40368286845b059c0b08ca481cf284404180d700e601bc0368023002e053c66880e520b6047c0a08201045a1c6a041c73911ce22cc07387390cfa020a3a7c4e91bd11ac633586b08cfb0d9c33e473980224922269c5cb12ad08a605a82288107134c039806f00da008c00b80831122053c08f8a711e4e1584696887b02821c6e7d28fe709c63faa06fc77922f5020e26988b301be04dc26988911236020c88940df81be28b41c288808d6b01bc036851501c1020e35a80828cfb143407244d381ce03a6344899a81cf004444640df8e7219f426980e901ce035c038806d01be1e0233ec0e90cfa23bc34480e48cfb134c476867d11ca03a407380d700e601c40368781050e08d4197824f11c21c6c39f87dd0e9e279a33ec4d311da03a407380d700e601c403685c10f0217ec14382fd065e13f412588e10faa19f447747d58696039233ec5d10cf91e060748a868cff17c48a440e98f021f5c33f88af11de444c3ea911b10a21f5c33f88af11de236c472867f0c4203a4073861b1199236e31080e901ce01bc2ce86050b96187446d84e32075236e03990fc90a33df44288698915f188439c80e901ce01cc038834b0a1a239430e860521f242942d1910a8faf19fc310873901d2039c039806f115e) (q (ReplayFast.packedGroup 6 0x196c32a865f05ea14521fcc94b15d50d8e28a8261088a2ae40aa836311650cfe45b88b1067e2f0c2b7858911860f1c586438b87160e5619e8680871714440aa8543228a25321b1c33f10f50d0607789e8867f22c42e488b684bf19a492242398fa60572101c8b1116e172445041f181d60364197417b9c860df20aac36310060d8c0aa8203004e19cc0bd86b711360d841ae861f04a2196c3ea8d89016e18341eb847d08aa080c1cc8bf7062a07ec078417b86c605546c481f106c605ec13d839882f7239c1b1839903e2055430f802702f6158c18a8bf70f361ce20bdc1f104a20554129836302f6009c3448677029619cc2a185810c2a0cdc32c894682f707c412881550296009c274861f04a60d8c3448395062a04dc1018bf703f615840788ba107fa10f41df854306422744618817b16e107c60aa802706c619cc8b7865b0caa197c6c489e500fa07c41b1828883e30d8c0aa838b004e19cc8b7865f0caa196c6c489e500fa0c544808203073607ec07881f107fa14620f8c43d004d05561b1880306c6055412f802706ba19548cc833f049607c412887d504a6144c1fc851306821854819851304722d245a1890d16a10fe61fd848f04e210fa1a0c27b023d0bc632a91990a2505561b1880302a907de2a189f682ab05541a04187879231320aac33f04960554064861f067e055433e8027064e0c5413d825304960d8c339825f030e382c819864701c207dc1fc41878c3e0cfc0aa867d064e0c541b185132332194c0c382f109a203c4648845b0a6d0bc60fb84d0830f0d8c19f802702aa144c8cc864f0496094c18a825f0c3e19f4193827b0ce60bc40c383f981e21a541fc842c830f0d8c19f85130a96094c04c827b03ee061c29c42f186c60cfc01381550a264664327825f0c3e19f4193831504f6094c125867305e203c434a83f9004e10b695185f885e30d8c0fb887a82ab0cfc30f877b0c7a04949388154830f061c495415582aa1dec1b182f1013210b40ce42f1867e3eb40aa861f0ef618f41b1824b04a61f4c193831504f619cc28990330c8e216c1788125025214dc5d081e501c10bc6819851322e2152c2a18b4f13ee2b7a0aac33f04f6009c21f833f05e205545fb41878a82061c2e2895c8a7304bc49542f186c60cfc30f877b0a26009c04c84e90c7a0494094824b04a61f4c13d8137085a44f421e83bf1eea14e44e7878d03d221b4311886f166e0c841788c2890df19a4190919112b22ab2436c12f168619a4225832118711e36136827b12562b040c3477b867e09444f8433f956e0cfa1a0c36307310cfe1b18399004e0d8c1ad83410ce60d8432d86550cbe0cfc30f892f0ef6466428990330a86283a3bdc3fb158d0d061b18289004e0d8c1ad861f062a0d0454085190caa46641fd8513087d0d06013836306b619548cc83410a261102303cfa70102013c1b0442b88560e822caca27188115ee52385d3149515e63458691014e2ea4509451986b60a1419f826a885b4594268442b8f1a0faa1f3c51f1e490f6e436816d16b50e864e1842b08590d963458a06849321bc7468ff0845f00c41f5414798162aca013c14706c6009c1d08360828f0d8c013822f028e494c3038080804f08bc013824906ca362428842498a2a009e5aa822f0ef6009c1b183e707b6165412443e78ef60d8c54883eb0f1a2332013c77b045e1f3c013836323062a441f38cd90a31098e2cb82630af615e4036477b8f9e2334216c9eb084625b2013c22f11e62d5411780270ef61f3c1f2864708591dee3bd822f11e723cc288477b96aa0d8c3bd88cc95bf43fc88485e1216923f647e8ec895bb2fcc6c349c389f2270a563c275091d0e8613d8c0b07412b16849816b20312b0656085a10b464342560d08f0b3e426255ac18515561b4a559d25306c127ae874842f1e25240602e89e4845f2adc117452580664582117c22f1566149455a8515120227aa55ac36323323dbc32a82031f4e0d6a559c22f06c6149455a851515652ad611783632332026455c865506b60d74128814b00620fac2028371160d2ace86b89018a862402509c48108a108be2a1822e93d70d8c86b49c3a1d225b62128f2887cf0f9c3c6c3ad0f1923d6018801f029520e65ab836086eb036c075820686e30dc41ba480984de277a3bdc77b085e108c781477b9e161094864473f842604ec5f5423992da442c31390bc845f08bc2748b550f9d08be11c89c306c608bc11c8515141e202439f85d316891cfe59489a50ef62d12117c2390a2a0d8c5078c4d13d604fc7f48499045e239c5258b87054a23d211cc3650e7e08e404c861524ca43741b280991572206658285c5160508e639f836524ea2ae440c84bf04721c144cf48198c2a2c842e985ff21b91dee09f877a8e7f1cfc584477b878e20648df473f93462c9c41c877b0e7e0d9455c91990caa0d6c11a8a131685270e4e1870517b104be2a2812e955f434484c85a321b9283e19b8a0e92032fe464589010b9a20246434aa780ba1c2c4f8c031029516664f888a084af166412b834186820d82551d02b0c4e408a2efc7770aaa18442ef42d584520aec1778ade811b024404682d4954303743cf4a8383da263253fd2250fae032a507c61521b1279e4aa820493b7125435a47dd8bda29fc3ee47a5a4362d040ee856681a3283c06887a4937f) (ReplayFast.packedGroup 6 0x21c447a839522c101b60aa854300f60d9c4a6807b06ce01b412980b7026a173c056854316962d3c58d826516522cd433588ee815b01b412982971056001c0a28811099e034419e8155053a04ec056413580f60d9c0368253105602dc13183bf0a8609945858b290a0a2cd205bc0b702a201b41298007067a095c34f83e1026905460368253000e0cf427e813b046102de0368253000e0cf405b805d04ad02de05b833d0d3e04d6036825310e2001c19e854f0bea0df446e804f030902de0368253000e28f427f8980815b10e42198363050501b60aa807b06ce150c4a6807b06ce01b4296828b0a860cdc5a28543107a2d3a04dc95f0e3d01b60aa807b06ce0c8c05b824b015a01ec1b3882b067a001c09b8195026a099403683fb06f609443ae809b09d2090c2a18b4516362cd45a7837d0986111c2b881770d52054417a4243816a0f5c4b5409b8486026c64b80110ad109462a185132066152c4fb9085220e2d445a285871652135c3868aac826b02dc1258007067a02b409a837d11ba01f402e843c8487170413b843e832b15fc1194135816e092c003813700f60cf4346854306ce19cc121813504e620742db85af065624044f284bd00aa0b5c2fb8b2906fa0b0c0ca874f0ac50656289903316360f2451f413580f60d9c2a18243015a0ff405b824b067a20ac1bd813509d210dc219828306220af44b58b2916362d3c1be819502ee264459a4135815a02dc125833d026a001a121cc430d62278a09ac37d11ba01f402e8440816f05542a1807b06ce253403d82d506aa09bc13e825104860d64056836702aa20ac1be83951c8629240758c5d0b820fec31e81350aaa063c2e0917101b6150c24a80b706be10cc23e801716350d7e2b4820914cd0b560aa807b06ce150c16a894c86bb01f414142d580f60d9c1ab80ad05aa0a7427481d086af150c5a2429d867a001c064875d02760d5c03f829d0b8231743c88568853b20ac0038453067a0fec1fe806d0ad22ec414e435782aa0cf4003875d050607c421f856904ca0ff42aa42d5867a04ec00380ad046312641be88dd00fa0616265828282771b541bd40178492005c0b1858481d313ec11840ad80f60d9c0aa80ad0016150c30a8323066e0cf409d80071ffe09f41be80e91e5904ee0aa80ad00f60d9c191833d0276150c19b86150346002c1ac875d02f6421c836903b02ce3cb4907827f1f3e1ecc860413b80f60d9c056800b0a86185419b8e8f030a3cb4907827f04fa09dc7cf90c1210e429c109813b24c106160aa80ad00f60d9c191833d0a862c2c19b8615001610948778aa71ffe0df4074ce4302c640ea056c15500f60d9c074827d0a8602b4003894c815b055403d836701d209f413b85431616013c1ab808101b6037464b82d5015a061458d42d58b82150c4a6837b0a4a0a820c2c4ad16a103a633980e906ba061412583a1000e0d7c330865b0caa0b541f243a1830a092c1ae80e90ce61c2c1f280330bee02d41c68694830b03a40aa807b06ce0c8c2a1807b06ce1f3c0c2435d86ba01ea1cac0ef0f810e2e13382828317148c0b187a881d30e2c0aa807b06ce062c074438b80f60d9c1c5800704a203a428a842a871701ec553835d86ce03a419fc51507410c5e1ed88fd1d6d09867e4862e82af014c0ab8080840710e411c418b914e0bc409f820281c32b541c28ae880f719cc03d835d01c20c5c19e892106fa2934305818b032603bc47d40e180f60c5c19e8e070d42094c1ae80e10d12150c48d818583a22d12070c0e1062e0cf4516807b02f61d74703837d149a203c0c580db01de181c2aa892b0c2a1a5c0c240e180f6098419f882b067a1a845168a7b1c0e11143ae8a4d01b609a462e85c107f614547d380e086c717041b0cc9706310d7603d8317067a381c064435b8956165218bc1550a8625348a2919909d2195418b835c867f05542a18261129905262e28148865f00f44524317826e0c5a18cc2f3065d0c5e39d82f0860f007c0198093098e114217ac5ff1899080e45b894d05e20bd42ea83c709ae1d543ef867a828f051c1018c4285eb253428182f195d6096e1c28ad684730a24343828484070f0c1e38c1c828f0f141e38c04823f211c14788d480f70e5403d811f0d120554191412993ce15aa08fc11f04a20bd411c8203023e0c64125815504a2052c47a844511ba04a40a38a85016e082445882f10a962b8412d88131415096e13d826d062e096c55a42f18a66229c8a284e904122654453870507f1051e1298155046a051c17884f1164d0bc645b88b10ade171412f4147914e22dc458856f04be17140a3423984c2080e08f824b02aa094c104851304720384819827b12f22bac3828996823f01ec1b0835b023e20e20a3c705164d047e03e81550412111417880e080f70e2c08f81470ad6047c303815500f60bd441c825301ba145413091990caa0d7447a870b080e080c45942f5867a238208fc395023d095e0a5812506f903a60748b0a823f0bd41ae8257060e047a17ac15505ea2ae4191c54312990bd647a82570e16451446683a104af0bd4703865b04ae055428a826106460cfc45942f585ea0d8c28a8ab9154e055424a8261119647dc2bc8673085a2d8c457442d82aa0e2c13088cb080e47dc64885610b324664329853315f61144451436386c60bd61b0835d0cc2))) (q (ReplayFast.packedGroup 6 0x14ac2d5451795b2145c58485b10c69165630380f3212e20cc3148e60843b087484a855b20b2043c0898286843b425410e908f04463dcc2ca9059021e169c30790908b4f043c77680390912181c4a180dd08ce11bc519908c8b2b021403586070b4e08442ca8eed0222095c84545a78b2a3bb408882df2115165603a81e901b2169a23ac1d70bf9095e3149096844704340848286826b3bb409a906e843b4254244821d0b2a42441da82231ee604240868eed21160b8412b90990eda065c35e84750c5d088e84a848904461b3c38782572116044c08882dba0b219647764223a12a08742ca9091076a03543238eed0222043c845905905c20b6c84c9089032e119c8b880f90a3a41bc7ec8ba104462912323c4890c8e422c08990590cb3184c0b68fd88c8f181c12b876d0c7b1af4419461380ea036431e459589120364309876b249a0b7c845810d022604447b9905908d614742ca463d88921b4a317c1a12119184e30380f3096611ac7b9810d0c26422a10ed0950912181c10e8f7302120434085908b0c263bb4032848901e61da43e386d30c3f390c82342578c0e184a10ed0950912181c07980dd010a087480c806703ae1d6c3b484b308de423426d8cb32125087684a84890c0e03cc06e80db01aa095c82c810f043a3bb4845803900f21b0c38786139222425a307ceed007212243038bde84af021484a84890c0e036c307800d00ca000477681112116184c848825705520ac4156906f19ee4222309c0651dda01fc34e460f8c0e03cc06e8769096611bc235908d212232cc34e9093086a05cc776460781ba102c30390930842105484689bd211d183603390188c173f642ef90908c0f03743039097084632cc8464607a11e105c84b45fda08e390c80c45df8346069c82381250f7d172e67f90888b671b4c0b692d71fb116562ca86d28b5b14747ec45a9a0b23bb42d3c6d302da16562248fd88b13352c6a48694868702d41a1896a8197079406545858c2a4372230c7451b210bd60038a9c857716ec2df84a1177d091e33a85148047008c462808f1c42049412787468047008c0198031003e29fa011c007049e008c01780b50ce20e342304023816a17d423f8c752392161422b824722b60bd415d8023038116162fa8671136232ba2c0c68d103646aa2bfc66d229a18fc48e43db89ee0f6a2bcc5ff131d15be2a1888a88bb14bc22e442b832a158a1d0c66908550d8e1b18ac28317062c068c3a101a115a62a185da8acb150c38185da8aab188c25a454f8a862d422a5c4c30a8a2e12147c1f30f290a362bb8675101109661478a6f0519051e00c8146848f0964123803487ef0fdc0e14539931a07bc5418bb68a5b0324151436b800e0daa292c0c91461148e111800704b9139e3a08657177105262fe814888b313ac2a084bf08b2139c3fc87ff0e1a1d8c807917a89ff08dc27f4519846e2dca282c88122c1140e3368c9a89ff001c53144df881a1a8a268c107237226a415484671515114e0e18453038108be00d822e899f101c20280dd145d131e7b28fe28957128c26f4499805e006c12e445b844218141d1411f823e25d222ac49f0acd114e0ed870688832c3c321847a87bb271c3f285f307ba20b2216c2af215110ae335866d15390fe63eb847e87b740e495c43d7999a18e21d0c003101a0ac47ee4395987607bc4e84367878e2a221b1cacf0b8a2b221afc81307ca0dc21aecabb0a022a921aac05b04b90d0e05a8e21037e0cae0928a7285eb29cc24042e38c9e323a16cc1230a150b5617e881285871d243f1429d86662b8a12fc56f046e097a039c57f00e500ae00e802a8457001c1154297800e183a132c007118d098e39a89f48467104416c4211820a0842039c343046500ae015807281ef071c07b425781f625c2129c201204109463388a8c849713dc4be4243813a28e2118c0571afd055e0ab8282832b1e6c3cf414781aa020206bc14701ad061e33487da830b061c612417b89e2310a0aaca39180a02744e841518dde310a09dc1611d7d04d601e82e281a320347e840b78946159a056c56f0b5101ee5a185cb167d001e0aa807b000e0d9c191406d84fe18da003c00700da1a3433f4007867a20ac03680ad000e094c3ee400780da02b40648673000e0cf4346807b06ce0d5c2d384e9016e0a542518562816f01b405686730d1a032403d836706ae169c274882b0f9e18d448c843f0ac6255424f8854815b001c056833d052a03bc1ca8a4910e102b603d806d028a01ec0368919000e0cf441588710d3e0e5405b8960805b19a45f040078d1a01b43398887015a01b419e882b0276032400386130c220dec4288cf705420a5c019802d0bbd001e03680ad067a04ec41585c1000e1c5c1fe8a950eee03c2003c06d067a04ec056807b06ce051406489650b82129c19e882b000e114c3ae85bb0a2a194c2b287870bbd02b60368603015a01b419e813b026a184c308837b19ee034209ac06d00f604d40a2c2790c6904d6056806d067a04ec2e083fd01a3001c19e882b10e20df405b88dd10aa0d72056c06d0d1a19cc05680d104960c7c2f882d7000e483c02a82830b6616b44f240d1867a01b4056861306f633dc43882a0815b01b4339892102aa0cf409d85c100f605ec1b380ad0a2a1f3c1ac827d1492125451240b781d61f02056c33d000e) (q (ReplayFast.packedGroup 6 0x425c0038f7308de011407d908b050218a40079047002a12d43b5924d105e028c0d182a9055a422429181ad07de08847ec4015890e1214244908f2122237c84a400f8c5211bc07d800520b2000400a8937044a12ec25a90912132155c244909503ca0dd417b81a3001e422200ac76b249a20bc0d181a9029a3f62002c001000a3bb406a901902d205848498fd9007e0294027908f211a0e942068487000e041484b80f3208e047400a8f73034e11bc0c1882f01ba03dc05d855b0d9e1304845870f126d005606a901902c23f640028eed009e00040b49093014a423401f908f074a103400380f3208e047404384870392019c00a81090177035480c81611fb20014776804f000205a484980a5211a00fc84783a5000e03cc823811d010e425c0338df104f641bc02592570e961a6c10b821909c244b200ad0970002119c05d82a9021609ec7fd801520de42241e483cb042a1bf2085d09721160a0431484d10582227200ac27b1ff641bc844804b0b0e085400a4109810e425c845862905be1342079c125029d0376237867881ab390c0028eed088a3f640b79093168200040ae801b010210dc847806b090e041484b840b006200a401780a5211a411c7ec811b034a071c84a855b03063dcc0439215121e422c84482ef057a303c3f4829e814b10e4029889104f617aa041c0070299010e003814e801b1b0c419400580ea07a40b68fd9088a1b4a000c0d9000a00047b981090b51000608b9095000a41642ad84890c0e03cc04280d509661dac3b4876f249a1be404188db014200040218039001a41bc776827b21160bfc052408381ba3f640029059010603640d181a70229037608b9095000a41642ad84890c0e03cc02081ab0306423406e88770141037604180dd08ce11ac3759090800b042c7ec810f1dda00140b181bb2031042e0418117212a0dcc82381d301b2036c06e86b51ee602140878eed0072044c8458117212a122430382df11ed020e08b80050cc2146c29980d901063dcc084810b0b51020e0028127034604c406c819906f2422404482e5022e42540ec81711dda043c82c81ab01063f620b8c117212a1224303803911ed049e08b9095000a181c07981711ee602140bf9059021e044c776908b00ca00e40cd81bb2032072c5bb9047024e027c47686c4839718f437341bb825a05620cdc117212a074c23a418388de21dc417417f822e42540f4800501b205fc46d839321160444369812d02b505fe08b90950c0e1bec38787a10d2e188464b909882e3045c84a848901e60424086810b1dda422c82c806502e20e4c16f88db0dee1f1c30f417182160424369411782fe045c0b89059000a03640848f730306069c0d590471fb21994041c04f0105060e088908b022e05c482c839f0726265a08bc171022e05fc08481be822f05fc0d18117211a00140b890590396197c32a80f301b237cc6fa81110212422c7b9804508de20bc09386cb0d9a1be4393839305be07d418584a912ce18343d84117800a05c482c860701e6060c77681110212014c8458f730336424c47f8439211e01ac243820f043a045c7ec81bb0082049c04f81cd0d8908760b8905903063bb402981091ee6066c849820f08720444303908b20b20e7c4db420f800a03640d181a70356411c7ec8c930359066e0b89059000a197c32a80d91be637d40b489672031060e03a817f85b605c6002865f0caa037406c8df31bea043c776896702fe2b12093c0050cbe195433080db1be60aa415682632111045e003812714e5035610e84670a55001606a8eed000a424c56281711fb2036422440d5800a424c10e860701e60364084810f1ee641642ae80d5211a11bc08b81a30356069c7ec90470bbe066c848851b090a0b0c3c7411782123dcc06a908d08de0014849810f20b21574088908b0c0e03cc41786cf0e1e095c25d40d581aa26b484740d582123dcc042810f20b2044484580052126087407980d5211a083c233846b21220ebc5b3845d0a36411c0d381c70446060c08b811d25aa4062111c48700d6157437686e901a61c3c48186f710b20c040fa420f821e41640848f73000a424c06c89290ed6493428e8fd909ba112480c41158336411a06ac10f20b204247b980f308de0114494876d0ed61d3492684dd081e028480c8fd90346083a002c21d01e6045484782eb1ee60354088810f21164164002908d08de011484b862909be1dac1fa924d05ce0eea002c0d505d63dcc0298439000a119c2358dcb2121001606a82eb1ee60454847821d021e4164243860701e6036445e88650aae146c259876b23d60fd492683bb091a147400290911fb214bc2ef92d7208e24ec0c140d585d63dcc08a908f090e087406e80db01aa3bb411190590e72422c2ca8467043a0bac7b9852b88d642442378acd2119088e0f48222877703cc06c851d0142123430542eb843a04240858222839b0e4c0e6839f11b1088e82c85b31dd9045608a82231ee5045606e821d212e23fc846860701e611bc08a908b0226044477682eb0a2e42641dd8b0f2122208c310913c8a2f122c2aa43bba11a11bc10e860701e637cc6fa85ab0776424424284b30aae22f2175d0590ed6493430985ac822b087447f908d08de02546fa8df301ba425c30382fd0c52145c21b8eed022a16542b0914b05d6122c8489099161e) (ReplayFast.packedGroup 6 0x6962e285c91611066e003804d0282066a03dc07b0ba2171a0cdc543179d06662e88b4a801f049464881b3001d04ee217842302763aba0c3c6690d1e061c3998520830705043f0417f8a86283205fc0bf0f26092a07cc0f9036a232a08bc577022d05c6181851881f3076c07c41658d1616020adc3b107d505660e78b7680e70904039402b805e00aa0a8c543159d052e2db822a829322e40a8413580fe2a82095c141100d049e34684d320d22c0a090cb0302422c2409385ed0a863ddc5854127952622ca090cafd160e17fc629866d0c7e0cc4199914d1c6a2b4a08fc66d0fda1f8419683bf13060d4a08dc1490dc5045e33a89a70b2d0456261878281eb03d42348874821749dc11b8305057219b43978353035618ea084ccdb1cd6104c72f40fb81f6060a07fc9fb028228e207cc1b513b503de2a18b4a819f033c0d840bb81762832079c50d1c1503762ff8a5e81b317b431b80d904f209ec0f58a6881b70e5c1b540d98bda094206ac543023d033607680d901d6077c4358f74818728641c28a20817713fc5a240b9911628ea052c2f30c5a186a041cff51f923ffa038c13f027a2952035ca8b07ed016e90783f680a315dc2c98cb30f45013e019801f04b901363d38362808f03fc149803d0f91010e33a8897200901060008aab155d00fe06d82f317fd00de23c83e4802b022c2428469227d003e0a6814b00b61a82006c3d306b90016091804f0085000600a800d000a41646f98df5006e011c776804d000200540029059006e081401f80c3019a0e446fa8df3001a011c007908f05521a5416682cb21162d7409a4037801e423c002803720b100fe0208015001a001482c8df31bea07ec0238eed007e01368fb87671fb2006c0b1815b203100fe6fa8df3001a00540238eed02020e44007908f090e01ac166869520de0b14165803e808f326489092788083003c847800520b2000400a8207006f077480c81df12a10056006800520b206e47ec8037002900fe8458b39211100de006800520b206e47ec800f211e00fc80c8165212600dc2b08950806f003c847800d000a41640dc8037007e40640da893d12a100de006804d000a41640dc8fd9036a411c08d81a3001e423c0358df31bea0e6434a827b06360c54713906f155211e402382a3211a0e0c844400f801a001482c8037241e10dc003909300de3f640b2800e806f00340029059006e3f6405c91f70bee37cc6fa8694806f001482c80159dda058c007c15f20310036006908d007e003c07680151dda2b14659800520b2003c0ef9095211e00fc2719018802b001482c800f03be425401f9019001a423434284db2125003e01f9019001a42340029059001e424c56281651dda3f6400a9252801f0034846800f007e40640338f7301f6001482c80011be637d40528eed02c63f6402e8041040a1c1c03881a30ac2411c34a9095023a122401b890f212242241d782ef057e1de4151404180020034846803f2032029477681631fb201046c480828083003c0029059007e40646f98001001a42340528eed02c63f640ea80671ee603ec6fa8207034606cc34a9047023a010484a8489121e422417782bf0a59010607d8085000223fc8478487121e4224177801103ca426484882ed259639d201fc00502be4162007c001050e17ac0079019000a4164006908d0d0a424c00ac4351211003e006908d050e00042f5908b212e18a400290590d0a424c0078015228a0fbc4a740158d120fbc074400f800a41640ee800d211a0a1c00085eb086a423c243908b212e18a41408053001e3dcc07d8015040e08142ab839112221dc43938b33061e42241548522802b3dcc0029059001a423414380010bd6425c2278fd90082077421a908f090e422c314800f0346004c233821f02b5004e07d8938801f000420585ea801b00342119096801b3dcc2378045077e003c009800d002a024c848847d074e0f3c0038029003221740a781411fb1005617e8eed00ca11bc02280fb000a41646f880bb0342250c35d86bd0aae493441785bd03464d9c0e285531176449a006c00f1dda3dcc384800c8027003c776908b1ee618f423786c90eda16f407c822505520ab483785cb2131003e7b9846f008a003c00c801b00a2013c8378fd9212e161c01f8015211603e423286c90026287200ac46f008a001482c80bb002a0354847874d086e0f542669092807f425c2c3846f008a001482c80010bd602ec06a87010e9a495c01f83d481ab11bc07d800520b21b243b6882f0966068c0d485570242411a00ac00520b20fc41c48ac10256425427181592031003e00080811ee611bc02280fb212e003c13d906f0b0e005484c86230a2e1db4914874d0eca1fc41ea85dd211e141c21b9092802b001482c909700420004040800f01763dcc13d906f002a411c2c3800700ea11bc0228df31be237d4095909501aa1c043a6925707aa004c1d2823f211e050421b8fd910b6255a06ac46f01f61b243b6882f096606a48c885590dba05d205dc48b091242640959094802b425c010800520b200040ed80150906122c18888550fde0c6484c4015800a41640ed90970b0e11bc02280fb002a060c41785570d924d9c380874d0366495c1ea8fd9007f004c0a0823e802b001482c81db000e00040d182070aae12cc0d6876d1fb21d3409f83d4801f))))) (q (q (q (ReplayFast.packedGroup 6 0x185c00a803f083e124c046809180a60fe2046ccbd055e32d2007c0950002009c349800f011a185c00a8411007d023600086710cde072a01fcde5055e386200acddb055e3842007cdd9055e383a000c00f00020084726400f80020244349864d18e6008433782791c32023406a40018cde19cc007800104fe00540a6856f1a3e32940b38173025635042898b410acd0056007800104fe102c33786930ce6068c07e8cb1002a390c6548169045a334c09281b70a2629cc65084810aae332421e856701f6480c2428cce802b000413f827301fa32e4034800f196209e465a803f081619c432486450cde19cc32581bd195a06fc09b8b6d01a6071c0868ca902d2334c2898557020a159c29d81110b7e16ec255843305e633240788587031a0ba45908b2d002a1302088c66f15c2332c2d180f681fb003c000827904e6102c07e8da11b4a04041098c8d0d7247b493040fd801e059c0b680fd037a390c68c40fd801e00040b9816701fa068c13c840b0cde19cc0698d731ab2144c64685570d761afc92686f9022204940db8a7319d220bc6b4411181fa068c3378d51038e07d406dc39106d5034e3398e4305b100fe34986731b86336c0d2816d1aee162472180d28003003c01f8001198a36bc3498673023605b40f081ad01a7048c0a440019c9a1924322827504f600046ea80d31c7a168c2df86710cde2d2c27d8e45087238ec2c38b3e81a719bc21b88e51c8900fe3378e4d001e00fc069811104ea00042a18b4b0362048201fc00f01a600fc324864504ea0adc4a440d39b5e1a4c662811b02da11240d6400f8c92191408980db1c9a054c2a18121001e16741fe8e3d0b7e16341368275093a3754662832f1c81003e08980db0cde054c72685430242120c2058b4b0362000413682751baa33140078329041a155c4338101239607da007c6710cde1a4c339804d033621040d682c7001e113c0a68d011b16359c0d181cf023a20cc0b586b901a6060444a81588363168c2d08e3d09423942090c7ef024203c20a9c64b03be076c724853302a607e40d840db8cde036a0fbc66f0ce219cc25c8621009a354c42041b18cde07da08dc11b1acd06960b3827f19b5054e33786930ce605340d8403f8c921914077803e825719bc339856f1a310486326866f05de0dec4a6411b998a059c6d7410b99b6009c55e88bf084a397a056ccb91996169466f4027919a02b40139275160902b605688cd02163ddc56940ad86da22ca013cb07119a009c3018b09021602b45818bb90cae26aa056c6690235009e01388cd02163ddc4ea402795ce02b40138a50815b2b9c466846302422c24573812b106219b40d286050fda223c3fa877d0f8a0764056862b05d2086a095c8cd08c604840d2825e824f13a45a9410b800e2944090823f15ce04ac34888cd02162c240a98afa82170a4c500812b119a19bc085838515f62b4c093899881eb15c407a42938bee2bec095c12b15f908fe466829324ea0a7c584823f0be6206211fc29f119a0da466a80270bf2160c11f429385262c2414fc46311990a4e31088cd06d249d456e85848503126c0bc40c7818e0d540014263873a0e6c4a087ee84bb129c21d4257930e04fc54442518f0a2b52125ceb90d2e3ad211fc12114a108ce13b811680c7018c268422b80c645da111c0630465031603180c48423018c108421d80c61c9210dc06311d1086603187e6842f018c25b421580c626a2107c0631a71081e03186a683cb11b41e2836683bb354c58f41d58f7203220e9c1410e59070e244848b21f5067e15682b120e105960b282af056238220b2cdcd055a37420a4c50b02990396226835906ed038e4a7821b029217145a540c18c4618a485c4089920e11ac6dc4087952e264c04e89fa810b11e40df832b0385018e2a188b500c603040434063916a018c04480848117050458f4085810a03244448385110502260718085810e022c04280890d1a1a2c2b680e519f6059468540e58ada1ab4345868d016a039415380a701de1142072c56d237a022c0448d611c2a4bbc4788e1681c7022c0428089010e15b439a8cfb1c2a4a544788566810f001c072406380c6038c705850d004e021c100805b01160224072868d0d1615b425285e302cb20ec0b2408780c6038c705850d004e224c0608087105226aa043ce0b0a1a009c27480868183067c2b640878cde03044d88087010a05046b8917b102e1dfc37a8d3c81cb03044d540e381ca258c33880e3010e022c4d8893f03a61d7c68e41d381ca258c06c897712e6022c04487bb1b190396071897319e21eec49680e5104a021c04580850de61d7c69e8cbf10fa2ac449f40e580c644d418d884500c644d417e808b010a02241948977056a1c5439e8d8d12e5018e44f8063000e2264449884b0116021c1e68cbe80c7018c33789b101c7001c06040638d16022c044800710fa25cc03188d3107e1cdc3a18d8d19e225dc534896280c725cc00381d3104a254c043808b0192064c0c4891301ca25dc49080630c9a364c5d8849b01c503960c98087010a18842ff84af122a02d4072837f0fee3d8a0e9c1d3000e21f20e9c3251259073669786271a99072e2a180d6838b181422c41bb806a1e045de41b18ade06b66998d350d2906ae2a18a4a80e301c44ce8141130906a632f8a1a834f1014203803313e5) (q (ReplayFast.packedGroup 6 0x36c0488039020e0154650805f01fa002465c82dd06121c8492687290e1e04241698a9901460894242916b19be333c2ce926e821319bc339867103ce28dc5258467236612ea07ec67105520ab42918cbc81b7336c06d8827199e121402a8039001232e416e8107012219c43148a990612119c391884f24520eb466585a3168d036e02a86710ce60aa424c80390ce639c46528cdb0c5202862a18c0c813f0044168409180120004141840b0ce2024404f8cc910be0eb4665841719b5027e048842319b502464a280558012024201ec67107ca1a4c01e40478ce6053201cc001198200246f68101008e1aec92686b900ca000401c8d2f02c6358c17480c5168238ba01cc0010ce219cc5b6814d0346015467e8039105e0284711846724010156339814d000213cc0dc81231b56059c6b14047800219c433981a11c46011c646883300f2374467e803b1a5e387c0728b6d029a02d490040478002068471186710d26102c20c83e51c4a00f640586168013011c004809f007a1a0c15480d301aa036c338866f0ce6066c69191f700aa053c6d0812302ce356206dc0010a8619bc3388673009a08dc64286290c4638dc17c826b005e0004338866f0ce6066c2798d2e81ab00047198de50556386201ec0090d06027c00080470202002434982d101aa38cc6f28e19007a102c55e810b1bf23a4473c8e76807b00040048693013e0b4406a803d008d0356338866f018f150c471403d800238cc6f2803d0c2a3a4204fc26f00120004326866f0d3e0e641914047808e09bc66240478012336c2a1866f0ce200046608629190a19cc3498cb5150e2412004c00919b60004023809f0012167434980db1d2216d47358abd01aa393413780c681b7192432285fb01fa16e2023c09f0012036c02385b51d2203f607e8de504de393207ec62705c219c401e840b084a397c1f2880b08ce2304689403d807a19bc339862702a20b843388acb144608dc3618c8518821c3c92d895a808f000406d810104ce027c004859d0ce219cc735858d157a035424385fb077e2afc6518de5007a288c35c86bb23c61bfc5a38e77104e1b5470c8025008e377c11e40db8012336a06acabd087a009a063c2d71bca209c01e8a231cee484c8ef409f801200047194009813e0004004826f1c3d027e04f800100123304217859d1ba2219c2b286c0813f00040048cc1085e009c080859d0cde1a4c3118e370b6a389421e843f090e13a4063826f19463744433803d0d721aec65391e3249a1bfc7148797104e0eac67e82d70daa034c11e823b0146027c2e888210485031e0008e1f001318a406a859d020a102c06382e101b609bc2b481010b3a1eac38c91e30d8601e464680091bce1e5c2da8dda81b7031c170859d01aa041420580fd1ca21eac38c85b523c61b0c71e890b00121e5a063c59d01aa041420582670ce60004080867101b60a2407e87650e321c8c3618309121620cc154803b018d036e20581010cde15a43b2872301b60c32082c42f004d0356338862901aa009c21184171992332c1f2880b0f9616d42338ca100be337c65a82e111810356314859d020a150c669840b0c520004338866f0d2619cc2ed8c850f56478c662826f196a0354482843305ae332c4138b47199d041633780e881fb1674205856881f717140cc40d78b0e368206accb50b0e3322069c00102ca33f467982ab19f102b6337851281230004141404f902a214a01fc5a31695005669d85a31a4d003e0b68dc2800300043378015009e009c048803f001e12844de81091991013e0078001007e276400f888c807f013c0488015000219c432486450cde16fc005831f015a332c13d80fb007d02b6000808d0121013e00a804e8123005406a400f802a003c027c27504e63312007c04f000219c43378693012209fc007826100163932007c04f001e000401386710cde02b40058815063e2d2c2ea8a42815b034c048c543009e0054000866f0d262d2c04884410159013e32486450b76013c2c64091802a0004338866f0121013e3498001002a19c4337827504da337c66d8cb50a86013c30b809187ca035c664404f8a860054000869d199e19c4337880b23fe332465e85870bc2320a00ac01500021a4c34e804f01fa185a027c67100020f9408240158002009c33780151cd6107404840158002009c3378431083e1454732400f8002009c33886490c8a19cc154800f009e09ec42f826d13be101400a4109884e145466941058002009c33787cf0a2a396c2148e82802b042400a88f919950056208841f1991003e00780150552000401380fb0d5e0004013866f10160cfa07dc0010d262a2c07d869d01fb202c23d40fb84fe38f413f8001004e105c72640158002009c3388693002a340c1f2861708fe341c1d7841907d6014c65040158002009c2118d12801f003c04a82a90002009c3388693002a03ec01f861707ca03f4211842f199103f633880010d260254154800f002a03ec01f861707ca009c13f84231c7500fe01386710d26108c2178e55007e332a07dc015012a000401386710cde1a4c735861707ca397c21080918a2a3a0a00ac001004e024420f8413002a397a048c09101ab336c069c27f1c990246000808d882e009a01fc3e5045e124c048401585de000424982a0801f025400080270ce21a4c00783e5045e) (ReplayFast.packedGroup 6 0x9dc2e18e00802319bc28a8003001219c432486450cde004a007c003001219c432486450cde00e4008800f00273a0c00585bb04ee3912008c00300021a4c318803900063a14338866f1d060044732858d00a900460098039007636f40ef8009021e19bc741802100ea19c421a849f01e201140cd8e4502ea09f437088790021011600186490c8a064201dc00300723a140008e2d1d0618942058d7300ce0b8400481c9007610d472d848b043a11bc0318d0c80773a0c0018e850cde39942c6859f01ed00e600980030012000434980390c62163401d840b087202b42ab856100a601240328625008a011c6d94065800219c43378e2500ab01ec2cf8b4a808b012400480451ace35b413b82911ab901163378671033601ec0228b4b0b3e3952029c00300023a446bb8e331cd6370c03381c905c2256c08384870e1e083a00ac01502e901260018009000238dc6bd8e511b8e39bc0838487039209dc5cc8e04808f00246db8daf090e0e942cf827d01ae1762022c0670c4a0b840048673020607241118d3b0916018c200403b8006163400086930c620024338866f004e002c7488d771c6639ac170848b00ce189c083840d1cbe0f9434284671b86072428782168073002433784370a29004e00980390076302201fc03d004e000c00086930c6619c4337800b1bf23a447198e5f08f6189c1ad403b80060004004840b087210dc72a8e6b1c4a39bc6b68e6703861894170806703ae041c10a846f00c6341a01cc0130006000434986330012192c7428e2d1ae6158c73f8e6505c2125c03381d70c4e041c09785310d3a102c21a821508ce0972009c013007635ca009c66f0a26002460484390ace004c1f880030b1a00243378277009e2d2c88987df0dbe01546bb84e31d0d004e00180011ca2359c7248e4d1c76387c17081d7020e088a001c009002609f40238009007200043498637087210dc00980030a8619c432486450cde19cc27a819b1c66379401f80ff01aa49bc158847b1516344a01fc047001200e400086930c6e000c338866f0026192421c8645086e13d40cd82771c0239ac72f83a50092150c6f286731116102c168922524de03f42348e768073000c023854300120004338866f0d2619cc01f8045007210d46f28e5f099a2a946218237206628e403f856312aa027a01cc003008a00fc023854300120004338866f0d2619cc445903302de13c45528c4300fe379401c8dc3046e07e404f80fe808b3a0c01fc003007e004c00086710c92191433786930c6e01142df819a808b09dc004403f8006011c2a18009086a004402280010d2618dc33784cd007e31343148dd0808b000434986370a86388c3148c0c807f19c433784cd0b0e310a008c0010d2618dc338866f1c5a01146f04003808e150c0098009000219c43378693000609dc0088e2d1bc23a0c01f84350c6e011672d86290b0e321201fcdfd1d061924322866f1cca16fc01f40118006004c008867300122cbc0928047000a09dc00084370872011472f8e331bca38046bb8d9b1cd6012c08382dd04260e9424387f2808b192400980030c8a00240238439086e13d4349806d0ce619c4337804d1082011402a801583a61b72008c009002609dc02385430c92191433786930b12350421b843909ea00545a5400389d2011c00480010cde1a4c339805305ae000c0a683f700fe40cc42b81f901a600442b140038d26000402982d70cde000c42b40538cde150c338805300ca01a40378d230b0e05ea037c67300de0112034c0090d2619cc2c4806f000a370c0b48d7680a719bc349867300a6162403788e480cb00243398d3700de00146d981691ad1014e004801304ee13a40238543000219c432486450cde1a4c33984350c6e16fc0718b4b0ad601bc00a40038002348c69782b10005011e02980270a86004c00480010ce219bc349867304fa483c02d82d71116011c05c8d231a5e0ac413b80650b12055c2bd40538a86004c00480010cde1a4c339810f04fa494c040920f003a014c16b806501fe175c06940658d26000416b86710cde16246918d2f1a6e000c2c382b1148d01560048685001207a403a80010ce21924322866f0d2610dc31b84f5033605d2022c0a1002500ee2718e7e80733a1c74184d91cd5004e72680011c3e18a4007806880130024007c00117e9002603480130072002401d8629001d00ee0048069002600e402a86930ce618a46e185891ce2048c0b38d76801300e403486270c52011400080130202024400482830d2619cc7008e9100ca1ae441980791a2600ec037858880cb0b7403280a3018a3a1a051d1ed0d26077c25180a30b12077c337867306d615bc0fe80110db23862051c0010ce219bc3498673029a03940dc8d2b05a60bdc189836a814322ac000839c80d319bc2a7404580020024143401381b619bc00980e919a5004e0488009197201a401c82dd0146332406d80a1194a19cc0a6801319ae068c66280010ce219bc141851301ca155c2b082a906de32c2009c1a30912084465881b9194211bc02280128143028406dc0db007103f610980690ce219bc33980fd151e04262a18c0081fb050409c822a814700e405180db8c52336a051c03900aa017c06d8ca101fa002465c82dd020e024433883090e521c3c08482410146119c235821f1092333a051c0010d26))) (q (ReplayFast.packedGroup 6 0xc6c19380c1016e01346c480bd010e02e2026c03b009a0ca4336853b233a446c0808698809b159c05b80c703f6001c01d805b0fde080405b84ef009a00fc1fe814d0e35031e01d8007007e14545fe80d6816f0ca4026831504e60e5c4a080b701da186c0268273072e250405b80c1064e0c6c01d8007007e23ac2b381e31762071c05e80b901b6354c04340b78fde02dc22a85c08183031c06081fb062a0c6c43481e30acd030601d803f0181035e0a685150f9e3fa2060c0070181031e003803b00b6035c2b1804d0fde031c1fe8514818f0c54003803b00b6035c18d9125009a1fbc01f80c1018e074c07286530cc20dec3b982a081af0134003803b00b61fbc18a831b007e128c24f81cf018e362413985c0818f03044348b5f005e0d1426540c182ca02b60cd891c80b700fc0c08b7f1d1604ba026c0ad009a00ec1948615030e016a056c03b000e013407b831b065200fc2f983e3030e15d405680c102ca096409c814b1bd6060c3a189348183056408e858f029102b601d80f7000e013450f80ad0182058c1f185750361030607b83e3007e056c6f5811f0e8606a2056c03b0652153a02dc04f0cae3b04729404d80760c6c19482fd000e0d5c07b803f00b6031c02680fb046e26cc05681850e620efc20487430572025423e884d07c5016e38880c12272016a060c35704be05640d586050eae18aa02dcd2502a100ee079927506d2001c01f805b234a1944086814d13361eb401d8125038d016e23180f306d2001c10f820101ae016c0f5804f018217e210fc0f324ea0da4003803f029a04367f6820b1fca190c0468fe6807f00fc003856f06d2200c01f80070ade49d41d18369021a116c11080210b0906f6003856e821b001c01f80f30add00fe1008567026e08040de80d713ae078c0038d89073a098c1b4827f021a460c24f8515043e10f401f9116843f23c4053421d8bfe05ba10dcf2b07ce3b5210bc2450715085628a8247233104260848356842706dc0b142118d62058a013c40d004d083e20c8026841b1094013420b8846009a0fec4f9004d07de1f9802683eb174c01341e78a3613220f0c51b2351004e299801283bf14d400941d78a6e004a0e9c4570025073e2a38012839b152400941938326004a0e5c4c5002507263458012838f035c12941c386be009a0dcc66b13d902861de80a0836f1ac408d41b1897e37ac0d6d12d0e86069619881a39c6a15ca0cfc16f138a0f8a0ccc199033e3dec1558f84833f067c21641a1878a009a04bc0d10492280a00cc019012e053c498419b866604ea0ccd0711eda0ab483c4191846e1b444d983bf0e62245c204809505aa0ae20bac173046e05d20c6c5f500a9036e2a180da808b150c02240878a86021a0aac54302a902ee2a180ba8173150c05c40c38a86030a0c4c543072906162a18184830f150c19b41818a8621fa0bdc543163505d62a18a2a82e7150c54b41718a862e7a0b7c543184905b62a18c1482d7150c4ee41698a8629da0b3c54314d505962a18a6282c7150c552415b8a862ca20acc5431471055e2a18a4082a7150c63c414b8a862d920a4c543143104ee2a18ae48273150c5b8412f8a862352095c54311a1048e2a189c08243150c4da411d8a8627ea08dc543132504462a189a48217150c4e841078a86082c4c58b448207172401340f1831203c2080c543169e17fc5a840ff81ba054207ec8c9002503a63c289fc81cb14c400940c1804e1a44100803f00b60302071c3c3004d036e5b88e8b1549035e18d913481ab13b401340cf83da04f406740c18ace102c0608371000e035456840c188164b5401880c081ab2db418b813b085e108c76c409f924e0a0c0ad809e81a73b3428f8f1080bf0f9402f822f0bee0fe2062c371004d03065688370815b08dc0b8400180020ee2052c0010149028e000850481430004183409f80020992048c00112d102160008886810300040a5407b80022d8a03cc001052d01be00083b280db000489040698002251a033c00109c90196000883480c7000449040558002473a029c00108e5013e000869480930004331404780021eba022c0bb16a22d1436b8a62807f000434a8201010900f62cc8026807741a432791a48027001c00940398e3a089a009c01314ad00862e680268027354c58e40118002134a007c237030d002e256802680130f1c013400580021d4a001c1d30f250006005800f000a13a4337867300020534695843b00060ff402288e50d6640ca001c00f000a13a40058001087619cc5b6866f20662b842b140018012002c00180010cde1a4c319800501d207345e884e92066158c4aa807f001e19c421d849f01e201140cd8e910c4e38ca007c0090016000c21a858d00021a4c31880050cde03a454f804f04ee0304726400b801e000c00486490c8a002c01f82770b75002e00180010d2618cc01380050ce219bc2c6800b082a39aa007c027000a003c71e841b1c99003e0138005007a38ec2138e4c800b000c00086930c62003c00180090ce21924322866f0022004c74180051c8a350413b85bb0335004e004802104fa004a010c003001210dc2c686710cde1a4c726819b000a06b2009c009086e10e420580030042004c74840218006002421b858d08720004338866f033609dc002804f039a348c3ac8d36802700247358e5f1bca) (q (ReplayFast.packedGroup 6 0x232c2b080b7015a02345b040bd80762bac7e681f5164213f45028b25060a17fc7e183611f9d02de01d800d0cea46144658561015a3fd40fa800b16422c342f9881e815b26f434e9161003e0edc8af80b701c9011601d8221015900ee0068369001a011470584e916a600ec58f80c7018602f4022866d019e25bc4e540cf800e02f401d8803163e031c0a680c3008a04f40f78fed1f8a45941ba861d0c463fba063c803164e003401d8463018e02fc59d40c7801a118c4d180bd99aa02f4508839a817b00341cd820103d201143368e0b09d202f431c8b1e817b01142c7800d07360804022866d1c1613a41eb8ada8057124c0154045800e02f40228a52817b033c05e80d9018d02f60038a61001a001c05e80f3095e2962067c00714aa003470584e90de1032e0f28490808b00347058045000e27e4530800d000e03cc52c87d10742285c52f40c7800e296a061d275001902f60068e0b00761442022c0450a21017602e89cc8117022c52c40998132003205cd081004e420a05bc69d22c202cc01880c680cf197403340b3816602dc082820b01a502de082820b1e2902ce10d820d01cd02be32180af0196041486740af81963c12056c007041214e40a68fc4802b050400a409d85e2229c454813f01a102560d98208811313dc2788b1e810f4514006406383920212007c1a1001d012e70e917a801b012c003803b01ae00343108a1f14b246442a087f901fe1a62006c04b0a9e02cc0318087013a025400681590272365c11b8a9306ad003604a8141000e287c2a7806301121b943aa8a5902c600348d784d7039229a403d81088113018c043809d0159021e003814d000e15bc043854f00c6144c8198d4300f5021e0318087037a144c8198fcb0e760622043c04b0a9e02cc1c781e9000e018c50f80bd000e012c2a780b300c615bc05c9033100a0552031c03b0095016e33584bf0d55012e031854f02b6022402d815b010e02541f180af0bfe19ac347873302860d4c37187430dea0e141c3812b12f61ef460883350afe18fc02585e5074e1a9410386e90e26396469e88370fe902be1c28120810f056c02d8007010e354c08d4087815e05ec0ad83e3010e0d5c33584bf0ae206b43714087800e016c0ad8063010e0f740b2803f828600fa057c15b07c617fc33587ed231e0cb40038165097e37ac3a1814109aa0d3c31f89348113016c358812280b7018c2a78323012a056c05783e3016e19b42ff805b060a05ec04489a1051602ee0c9837e80b70f8c2ff80af02e237ac4d08743032626bc02d4095800e0592031c0db017602540ac806301e1025605d800702c603641ab8095001d02ee06d8007019e030c06c80bb036d036e003816915d6033e0c18095800e02540b48d5315d5025606780db012a03c61c28138812b033c06d8007012a030e1c28166812b033c06d8095119e030c1e484e706ad030e1c2814a812b033c06d80c301e203641ab83c9077e05044d9873108121d0c07b82fd070a0ae40a58095122d03de31a881307c617ec18e814a81e302dc6cb81488187033c1df82351b460d5c05d82370185033e30180cf01ee0efc00380f10c32059207bc0cf01b20d5c1e48603000e15bc07b80d906ae201428184e90bde05d207bc0d906ae05cc08d8813111e07b423040f1800e29640b5815718e228541ab82351b45033e3018007143e056408581630d1e1bd406740db8d1a29a405d40d79aa6056a065c08d041e3c2a031c063010f001c0b280870cda1fb4196919d0e7a04441f1854f019646da009c1930025032e31f81a4805b068401640c783b62d7a060c0e31ad502f652c800d0c7102ee05780870176064c0548661067a004c0eb8dc9003e2db46bf40bb82f60f8c22383570ae219a42a5835106621e2c3a18e3522e902de043817e815f021c08340ab86fa0dec0bb8193051614a2054c19306f9027604380c880af17dc14d829916fe064c1be88c500ae0d1405580cb0139021e04381930986021c0c98177031a0d5c054837b066200141f186690ae21e0c3c4911f02f502a6043819302ee1a34042818d06ae0a2c1f18571000a02a43dd87430ebe1ff488f857902dd021e3468085031a0d5c334808706fe0df4145833107c615c403680a9022a1eda054c5e722ea0872043c08716fe02a40df837f06fa0a6433086b3039e004a054c08716fe02bc054809d039e0734078409d81fa004c0e581ba810f021c0c9805506fe0df41628661037e075c1408012810f018c1f18047016e021c0c683570ae219a4491809c816f011c043818d06ae0f8c2ff80b70b1605b205bc3e3031a0d5c2b8866914521884261819f0ff21ed43e681af0ae5021e0bb8063010e054c023816d07c6151408c409d82de111c2a54087831a0d5c3f580870f3a0f8a043c53f00c605dc023819f226e465202dc5e90886064c0eb81931b2901360c981de807f035439d403b807e00ec026805b010e02dc02280bd073a07a404e40458076021c05b8007042200ec1f1805b000e00fc02280f70a0608d44dc80ba808b05fc01f85750c12096409d868d00f641a402240bd810e00ec0038212813b247c0bf809d02f502de01d811080b7001c01d8165007e02dc33680b300b6467205bc03b000e2be40b2405b8e7a0d3c02d854f0c7e0cc40d183e2810f013489a405b83360d3a026c0070076) (ReplayFast.packedGroup 6 0x409a80070a4e010401b81c08083013c0e0803580b2029a006c00d0a22039a019c0f9241e010406240318ea202ca017c0070a7e0e8422540199aa62962006c00d003200bc2f88085063e0d92017c00d003200cc014c00701ed0066017806c801b003400c802f00f5006601380e7000e011c09c8179005200bc00083a102c613a409181e90296186c024844b006200640218c330b7610cc21b826f04ce020401a84bd016204dc6f4807e8087001c34787330ff60f7c03e843d0b5e0a0c11a804300a20a7468a807701d1014600380bc8087001c1a680bc806314f407e4029804e048c2be83fb005100be01381390246195c053922d076a00a62df827714f1003609c8123001a196c05380a1245900360068031003600a401780070002039c1d0813909d207a40bc87e901fa274c021400d800e000407383a1027213a40f4800d0cba15f4064845f02f2010c4e980e48087001c0228a590b1e2b6a006c0e709d2048c00683bf086616e42df80c900f212f46b580ce801b003403e80010246010a024c06b008900ce00380328087007c00e815f000e0e8409c80c908be0d1c024817903ce077c04a81b500a20182006c04f000e057c00083a10246053c6bf81db036a055c09d800d0c6a0324021843d02fa129c1418051846a001c00b8a530e5e0942021c00700de0fb2006c5f90003009c07381230aee001c27e8001025e278412a811102720144348833b001a266c6bf804303b604ea021c02704aa036406d821707b229d401a400d80d204c46bf400181b2039c2bb8123010e15840008151015a30ca000c02701ce048c043800d0be61a4406980d101b21e9427e857709d2000402189df02b21b544c0805d01760efc54d818b0986280c6b58a37134228d2021c5f309fa001c091801f16da35fc0bb8193008626044dd802b24a1010e0138577024609bc2dd802b8bf60aca006c0430cce0032000c027010e00ac27e82a5000e07fc06980d10f4a1a442f9800102ca031413786db15360262000c0270d2200ac27e82a5000e034c0688123000205644c0805d1cba02660c5813c810f009c27e80070aee03640738123022204e402886910192028c619407f964e281403bc11b060a25fc3368a5480d703c43358b3b0c762822022c129163d009e01380d9015d010634e8cb3007b02cc0ef4027804e05740968031005e486c07680eb1c8603cc091826b0c3a06741be8041027d009e013865101e5009e057803d004e01dc06c80990c2a021c274804503aa01ac09b873b019d01ae00380af01b2009c03b824f021a00f449280990c2a0114292823100d629c40b181db02ae0fa2035c07f04f609c403582fb027221aa022c007008a05340888a7104f62a8c263816107a100f605780770b2200f203bc077021b009c288808680ef02bc04c80d9004e021c00385cf021a17d407986510b2e0f8421c8289047205547138157162a056c03b410d815e026404387c30406166a05fcb2302822972057c027000e02bc59080fb166e0a3c52d40af804e001c05780bf01ef077452c40bf804e026405f80070742021c077c4e9108502fe07b810701e2071408d40af804e001c05780f1023603fc22c8d170bf63b2c08040af81e619540138007015e296452a81f3017e261405e837d015205dc1ed40af800e0e84013808709d2210c0ee403d85c603ca019c033095e294c30c8b0c8067298407b828f164d009e0b48007010e009c0a6812900e20432013c027015e05a40438129004e00cc01e8129137d00ce013808703fe07e42b08169025203cc06286530caa1a742028407034e04cc019803101de17ac14280b303c201541bd82c90541009e0438129241e001c013868507ed009e043812902d2133c907800707ee07fc013816682d3021c0948214804f009c10590ce82cf01d4043812902ce023486440af810e04a410a80ae82cf430c23b8f0482671a7456c80e4826304cc098804882cb048c90f402b848a00aa04ec1230ee500ee01d809c82c700ec53e415b8076114a006c761001903e601d80f880a301440064043808600320acc28d0019055e01d870682ab00ec0f840e1807603820a9c03b0c01054601d88ca829700ec8a14149880600320a1c03b092904fe01d88b0827b00ec454413b80762caa09cc03b241504d65bd800c825f0d2c006412b9a360032094c50d001904968c2800c824719d400641218076265a08fc03b1765047601d8af4823700ec575411980762e5a08bc03b1735045601d8204822300ec104410b80762ed2084c03b1775041e01d8af2820300ec4ff40ff8076293a07dc03b15e103de01d8af681e7466400640f180762bba073c6c70019036e006867504e609e427e921f1302035c21983fb0f31035e01d834081a7003413e823281a300341398279022d031e00681f50b8a031a067c03b05e1031e1a58b228047008c061400f801e2722061c00f1339008e58680231409025601d8094817b00ec4428a4e816f003c4c4408388f2013a010c03b14da0e14532400f801e020c58f854101121532007c00f001a00ec286834b026a04a2007c021010600ec575813d070a2b5c3468b25001e0214502400f81b22c840c8800f1619020e0038a548043001c52a803b164e2bac0f6813d000e053405b8b2303ee18140108082816f003401d8007029a19d48c280bd02be)))) (q (q (ReplayFast.packedGroup 5 0x165928b27000a030c02a8349005617cc58689a10156064c3308655068a004c09285610a1500ae0618b21002217e2002c68d000a1d045868b21164a031c2ff80f4804f18641c28b2709ee008e336919303e612bc6848ef305fa186456b8a0501862c3401182291e9a00bc02b402589e2201200ac1f30029008634b800383e61404001855e803b04a4095801d0329007e003860914be18246a98b24803b2464013401b84fe009a00bcb5300410036006808d020a3ac2006c01b1d6d0006073800d0286044409181350002005c34281510ac202b400e80270246039c0068111000204d400b83e502a21584056814304e6044c2e085bf022a186c32e857d019a0f0200ec0070386186c0a680710496041400dc20f1fe9005e013812301ce0034088813502a21584056809d000e05340a18033018a09dc13f827d021e1704247886b0c360ea41c0860300750036013800101ce048c2ce800d026a00d400e92250c06005c907814904ee09fc13e915f059e007c15d865d00361a740cb85c08037009c90781c122be09fc13e82cf02ee006c13b8603244a0aa42b08037000e0e840fc87a509d203940f082990d6600ac2508025017200c40208f950e7e42ea018c03d01c60684590402b804e09fc13b84e9006200f40d0802a807b2c4c0048b0c8063009487690ef217624cc0ec8218804b0094589802b80162d0a012c1f5169a2c9c4c88b18802f00740738123001a04d42b08035006e07e43d280c50d3a00f40bb81b3036a005c039818f004a0ffc8ad824d00c100960918135018a1a7400b804d10a20c44134829900560bea00ec0e70246003409a8561006a1e940188025003a00f40d981b5002f11f400b80e0803b009c012800d006200d40918135000e483c0a4827f04fa457c23e801d054a025c05e8141019d0096013800d006200d409181350d3a0274062809b241e09fc13e8043011a009409e4043833204f2020d09b011a4272018c027006a0034091813500621a7406282770b8216fc2478066806300d4073800d0ac2048c09a804d008200c48af80b28083009c006805501ce048c09a8561006a00dc00081b3036a063c23e85f9152a1acc30889190c6a0514139806113dd00de0478093028e00f201ac00d024604d4000803506720f9403680b500be0e3201ac123001a000409a83e5006e00d40414037806e048c0068135000208bc19c80e70d0a07e48d580410daa0a84177809e8083009c091800d000204d41f2822f03f246ac03d80e700a61a143d28561008209cc06b80a511ad0106117800707ca0ce455f8527077e13a4020804d013101060f0847100222c8201bc123001a) (q (ReplayFast.packedGroup 4 0x46c07384e9248e1dd43869189096204643ce810a804b009c008802b0236002c1e4811909621c344304017804e0044015811b004a0f2408c84eb0192005a016c11b001a1f6408f402b801a04bc08340278022046c00480258236008e0c1800a80230034084811b024600445a9800a803f016c395401189d20492006c01300160034590801f00360354008401b802603ec5908141051e2cdc094880100950046009800d00162d4c590400d801619b4006801f0036008c08180c3005a033c0088b0c8047046c33688430fea2c7c02288008037007c274808910021fd2006cd530017001406c802503fa009c05b800d0196006c005825680370c8405b400d804e05340118005004a204c431801b0d3a01c40064027800a009c03280bc804f00940fe800501b202f404882f500162a3a012c013004a03fc52c81f3011215042af855114b50096002812f025204d400e86550ac6128c14a80bc8047180c002401381b20012005c4bf01aa0302002c0070016004c0a0811b019e0e1459380050282046c04580890045002e0058a5514c2296406e84588017004c0388a6114aa02f427884bf004a009c52d898b0016294a013c0bd002221cc5294025825e04d405f8655003e06e405440138026001c06f8a548027004c012811a802700940138b1f019e) (ReplayFast.packedGroup 3 0x5e00c8b228007004c2a080070016000c0004011801204a400480e70855003e003800c8013001c009800b0012003c09380e6801f002400780050246049427480011642180c0e8825a801300240068b22801300340048b3e801f003c06180098012008a007c99f001e00fc0054001802200340008107001604742b8815302460494274811b003e19042848120800300940008016803f046c00f834e802f005c008811b00160d0c68b8100804b00340834017800a0044013802b023600340058017004a045c1e4802c804b046c07384e902a6201200bc027002200ac08d800d002e17c40318025005e045c01c811e805f))) (q (ReplayFast.packedGroup 2 0x1c005400d8692003459180e709d2046c3368842800701d40098019000e00040088669000603bc07340198012001c0058003025e039c2748b53163d0046003800300260024000800b00220064010801a80330024009812f166d0046004801300020e8409780e709d2210c58f40038022003c5918003000e) (q (ReplayFast.packedGroup 1 0x240018005025e00a2002c00f000e00240058129000a04d42b18655003a128c14a88ac8017005c001c0070026000c000800b001a140400a400d801a) (ReplayFast.packedGroup 0 0xe000c00980008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39008 : (runProg 6 (evenMask 217) (s39008,get4 s39008 0) p39008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h31 h40 h43 h46 h54 h61 h63 h64 h76 h84 h91 h94 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,Z7173,(R u1 Z3 1)⟩,⟨Z800,(R (R Z5210 u27 27) u91 91),Z800,Z800⟩,⟨(R Z1813 u107 107),(R (R Z5713 u106 106) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2828,(R Z6442 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4314 u27 27) u91 91),(R Z7544 u116 116),(R Z189 u76 76)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5357,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5857 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3107,Z6692,Z3107,Z3107⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4506,Z7839,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1191,(R (R Z5447 u27 27) u91 91),Z1191,Z1191⟩,⟨(R u12 Z2255 12),(R Z6062 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3491,Z6832,Z3491,Z3491⟩⟩,⟨⟨Z620,(R Z4933 u117 117),Z620,Z620⟩,⟨(R Z1498 u94 94),(R Z5577 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2556 u117 117),Z6240,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3716,(R Z6980 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4106 u117 117),Z7234,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1829 40),Z5745,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2878,(R Z6496 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z269,(R (R Z4344 u27 27) u91 91),(R Z7621 u116 116),Z269⟩,⟨(R Z1072 u117 117),(R (R Z5378 u106 106) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z5954,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z6723,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z405 1),(R Z4567 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1222,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1222,Z1222⟩,⟨Z2313,Z6112,Z2313,Z2313⟩,⟨Z3546,Z6868,Z3546,Z3546⟩⟩,⟨⟨Z651,(R (R Z4961 u27 27) u91 91),Z651,Z651⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5609 u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2620,Z6294,Z2620,Z2620⟩,⟨Z3780,Z7037,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4240 u117 117),(R Z7297 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5296,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5776 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2947 57),(R Z6546 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4384 u106 106),(R Z7732 u116 116),(R u7 Z302 7)⟩,⟨Z1108,Z5405,Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z5986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,Z6757,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z456 12),Z4644,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1271 121),(R (R (R Z5495 u27 27) u91 91) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6154,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3611,Z6894,Z3611,Z3611⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4989,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1718,(R Z5647 u117 117),Z1718,Z1718⟩,⟨(R Z2664 u116 116),Z6340,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3824,Z7070,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z87,(R Z4275 u106 106),(R Z7449 u28 28),Z87⟩,⟨(R Z940 u20 20),(R (R Z5324 u27 27) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1921 u117 117),(R Z5828 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),Z6628,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4446,Z7800,(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2204 43),Z6028,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3439,(R Z6791 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z547 12),Z4684,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1340 u94 94),Z5527,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2487,Z6188,Z2487,Z2487⟩,⟨Z3671,Z6926,Z3671,Z3671⟩⟩,⟨⟨(R u71 Z742 71),Z5044,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5684,Z1754,Z1754⟩,⟨Z2735,Z6386,Z2735,Z2735⟩,⟨Z3864,Z7114,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4058,Z7189,(R u1 Z7 1)⟩,⟨(R Z807 u76 76),(R (R Z5215 u27 27) u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1817 u107 107),(R Z5728 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2836 63),Z6450,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4319 u27 27) u91 91),(R Z7568 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5363 u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5866,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6704 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4532,Z7850,(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R (R Z5451 u27 27) u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2259,Z6076,Z2259,Z2259⟩,⟨Z3505,(R Z6845 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z626,(R Z4942 u106 106),Z626,Z626⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5587,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R Z2581 u54 54),Z6252,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3737,(R Z6990 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4191,(R (R Z7255 u28 28) u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z5264 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z5762 u106 106),Z1834,Z1834⟩,⟨(R u40 Z2897 40),Z6510,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z287,(R (R Z4352 u27 27) u91 91),Z7636,Z287⟩,⟨Z1076,Z5391,Z1076,Z1076⟩,⟨(R u40 Z2038 40),Z5962,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3326,Z6731,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R Z4580 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6120,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3551,(R Z6879 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z657,Z4968,Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5615 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u59 59),Z6304,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3787,Z7049,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4254 u27 27) u91 91),(R Z7333 u28 28),(R u1 Z44 1)⟩,⟨Z899,Z5305,Z899,Z899⟩,⟨Z1885,(R (R Z5783 u106 106) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2951 121),(R Z6558 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4407 u117 117),(R (R Z7746 u28 28) u116 116),(R u7 Z309 7)⟩,⟨Z1115,Z5410,Z1115,Z1115⟩,⟨(R (R Z2131 u106 106) u107 107),Z5998,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3375,(R Z6762 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z487 u76 76),Z4656,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1288,(R (R Z5500 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2431,(R Z6162 u116 116),Z2431,Z2431⟩,⟨Z3620,(R Z6899 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R Z5015 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z5659 u117 117),Z1729,Z1729⟩,⟨Z2669,Z6348,Z2669,Z2669⟩,⟨Z3830,Z7076,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4288,Z7461,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z5336 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1925 40),Z5835,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6644,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4455 u117 117),(R Z7813 u116 116),(R u71 Z329 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5432 u27 27) u91 91),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨Z3446,Z6803,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z553 12),Z4698,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u84 Z1438 84),(R Z5544 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6202,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3689,Z6940,Z3689,Z3689⟩⟩,⟨⟨Z758,(R Z5052 u117 117),Z758,Z758⟩,⟨Z1761,Z5693,Z1761,Z1761⟩,⟨(R (R Z2743 u54 54) u61 61),Z6400,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3874,(R Z7133 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4074,(R Z7200 u116 116),(R u1 Z16 1)⟩,⟨Z811,Z5223,Z811,Z811⟩,⟨Z1821,(R Z5734 u117 117),Z1821,Z1821⟩,⟨Z2857,Z6466,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4330 u27 27) u91 91) u106 106),(R Z7591 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5368,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5894,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),(R Z6710 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4544,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R (R Z5457 u27 27) u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6092,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3521,Z6857,Z3521,Z3521⟩⟩,⟨⟨Z632,Z4949,Z632,Z632⟩,⟨Z1606,Z5596,Z1606,Z1606⟩,⟨Z2605,Z6268,Z2605,Z2605⟩,⟨Z3758,(R Z6998 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4205,(R Z7270 u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z5271 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,(R Z5766 u106 106),Z1838,Z1838⟩,⟨(R (R Z2926 u116 116) u128 128),Z6524,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z291,(R (R Z4360 u27 27) u91 91),Z7675,Z291⟩,⟨Z1088,Z5395,Z1088,Z1088⟩,⟨(R u40 Z2047 40),Z5970,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3333,Z6741,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),Z4622,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R (R Z5484 u27 27) u91 91) u117 117),Z1235,Z1235⟩,⟨(R Z2342 u110 110),Z6128,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3568,Z6885,Z3568,Z3568⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4975 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5629,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R Z6312 u28 28),Z2656,Z2656⟩,⟨Z3800,Z7054,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4262,(R Z7358 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),(R (R Z5315 u27 27) u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1895,Z5818,Z1895,Z1895⟩,⟨(R u121 Z2955 121),(R Z6566 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4413,(R Z7753 u28 28),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R (R Z5418 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2159 u46 46),Z6008,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3382,Z6773,Z3382,Z3382⟩⟩,⟨⟨(R Z491 u106 106),Z4666,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1312 u28 28),(R (R Z5506 u27 27) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2451 u127 127),Z6170,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3642,Z6905,Z3642,Z3642⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5019 u106 106),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1735,(R Z5665 u106 106),Z1735,Z1735⟩,⟨Z2677,Z6358,Z2677,Z2677⟩,⟨Z3840,Z7083,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4298 u117 117),Z7505,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z5344,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5843 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6652,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4464,(R Z7821 u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R (R Z5437 u27 27) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6044,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3455,Z6812,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z561 12),(R Z4712 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u31 Z1459 31),(R Z5549 u106 106),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3694,(R Z6957 u116 116),Z3694,Z3694⟩⟩,⟨⟨Z774,Z5200,Z774,Z774⟩,⟨Z1765,(R Z5698 u117 117),Z1765,Z1765⟩,⟨(R u126 Z2813 126),(R Z6409 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3878,Z7146,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4094,(R Z7217 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),Z5233,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u40 Z1825 40),(R Z5739 u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2874 u117 117),(R Z6486 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z264,(R (R Z4339 u27 27) u91 91),(R Z7596 u28 28),Z264⟩,⟨Z1051,(R Z5374 u106 106),Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z5910,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6715,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4563 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R (R Z5461 u27 27) u91 91),Z1217,Z1217⟩,⟨(R (R Z2294 u76 76) u106 106),Z6102,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3531,Z6863,Z3531,Z3531⟩⟩,⟨⟨Z646,(R (R Z4954 u27 27) u91 91),Z646,Z646⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5602,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2611,Z6284,Z2611,Z2611⟩,⟨Z3763,Z7024,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4216 u106 106),Z7289,(R u1 Z36 1)⟩,⟨Z884,(R Z5275 u106 106),Z884,Z884⟩,⟨Z1859,(R Z5771 u106 106),Z1859,Z1859⟩,⟨(R u57 Z2935 57),Z6532,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z295,Z4372,(R Z7696 u28 28),Z295⟩,⟨(R (R Z1102 u30 30) u54 54),Z5400,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 Z2055 40),Z5978,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3351,Z6747,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z443 12),(R Z4634 u117 117),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u57 Z1253 57),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2347,Z6140,Z2347,Z2347⟩,⟨Z3595,Z6889,Z3595,Z3595⟩⟩,⟨⟨Z689,(R Z4981 u106 106),Z689,Z689⟩,⟨(R u65 Z1701 65),Z5636,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),Z6324,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3806,(R Z7058 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4268,(R Z7413 u28 28),(R u65 Z68 65)⟩,⟨Z909,(R (R Z5320 u27 27) u91 91),Z909,Z909⟩,⟨Z1902,Z5823,Z1902,Z1902⟩,⟨(R u121 Z2959 121),Z6608,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4423,(R Z7765 u28 28),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5423 u27 27) u91 91),Z1129,Z1129⟩,⟨(R u43 Z2194 43),Z6020,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3388,Z6785,Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4679 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1328,Z5518,Z1328,Z1328⟩,⟨(R u40 Z2459 40),Z6178,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3651,Z6919,Z3651,Z3651⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5036,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1741,(R Z5670 u106 106),Z1741,Z1741⟩,⟨(R Z2689 u20 20),Z6370,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3860,(R Z7097 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4304,Z7515,(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),Z5352,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1969,Z5850,Z1969,Z1969⟩,⟨Z3071,(R Z6668 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4486,Z7829,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z5441 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6054,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3472,Z6821,Z3472,Z3472⟩⟩,⟨⟨Z606,Z4921,Z606,Z606⟩,⟨Z1490,Z5563,Z1490,Z1490⟩,⟨(R u121 Z2541 121),(R Z6228 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z6974,Z3710,Z3710⟩⟩,⟨⟨Z788,(R Z5204 u117 117),Z788,Z788⟩,⟨Z1792,(R Z5703 u117 117),Z1792,Z1792⟩,⟨(R Z2821 u117 117),Z6424,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3882,Z7167,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3914 u27 27) u91 91),Z7175,(R u1 Z4 1)⟩,⟨Z804,(R (R Z5211 u27 27) u91 91),Z804,Z804⟩,⟨Z1814,(R Z5714 u106 106),Z1814,Z1814⟩,⟨Z2829,(R Z6444 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z194,(R (R Z4315 u27 27) u91 91),(R Z7550 u116 116),Z194⟩,⟨(R (R u84 Z1019 84) u116 116),Z5358,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R Z5858 u117 117),Z1977,Z1977⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6694 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4524,Z7841,(R u7 Z342 7)⟩,⟨Z1196,(R (R Z5448 u27 27) u91 91),Z1196,Z1196⟩,⟨Z2256,Z6070,Z2256,Z2256⟩,⟨Z3498,(R Z6840 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨(R u31 Z1556 31),Z5578,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2560,Z6244,Z2560,Z2560⟩,⟨Z3722,Z6981,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4107 u117 117),(R Z7238 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z5250,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1830 40),(R Z5748 u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u40 Z2884 40),Z6502,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z270,(R (R Z4346 u27 27) u91 91),Z7622,Z270⟩,⟨(R Z1073 u117 117),(R Z5379 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2023 71),Z5956,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,Z6724,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4574 u106 106) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1223,Z1223⟩,⟨(R (R Z2316 u46 46) u61 61),Z6114,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,Z6871,Z3547,Z3547⟩⟩,⟨⟨Z652,(R (R Z4963 u27 27) u91 91),Z652,Z652⟩,⟨Z1659,(R Z5610 u106 106),Z1659,Z1659⟩,⟨Z2623,Z6296,Z2623,Z2623⟩,⟨Z3782,Z7041,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4243,Z7300,(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5298,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R Z5777 u106 106),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z6548 u28 28),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4392,(R Z7741 u28 28),(R u7 Z304 7)⟩,⟨Z1109,Z5406,Z1109,Z1109⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5988,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3359,Z6758,Z3359,Z3359⟩⟩,⟨⟨Z459,Z4651,Z459,Z459⟩,⟨(R u121 Z1279 121),(R (R Z5496 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2409 63),Z6156,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3613,Z6895,Z3613,Z3613⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5000,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1723,(R Z5653 u106 106),Z1723,Z1723⟩,⟨Z2665,(R Z6342 u116 116),Z2665,Z2665⟩,⟨Z3825,Z7071,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R Z4276 u106 106),(R Z7450 u28 28),Z88⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5325 u27 27) u91 91),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1922 u117 117),Z5829,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),Z6632,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4447,(R Z7801 u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5428 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2207 43),Z6029,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3441,Z6794,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z548 12),Z4687,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u84 Z1431 84),Z5534,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6190,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3675,Z6931,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z746 71),Z5045,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z5685,Z1757,Z1757⟩,⟨Z2738,Z6392,Z2738,Z2738⟩,⟨Z3866,(R Z7118 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4060,(R Z7192 u28 28),(R u1 Z13 1)⟩,⟨Z808,(R (R (R Z5218 u27 27) u91 91) u117 117),Z808,Z808⟩,⟨Z1818,Z5729,Z1818,Z1818⟩,⟨(R u63 Z2839 63),Z6452,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4320 u27 27) u91 91),(R Z7578 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5365,Z1023,Z1023⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5869 u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6706,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4536,(R Z7851 u116 116),(R u71 Z362 71)⟩,⟨Z1206,(R (R Z5452 u27 27) u91 91),Z1206,Z1206⟩,⟨(R u12 Z2261 12),Z6080,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3506,(R (R Z6846 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z628,Z4946,Z628,Z628⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5588 u106 106),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R Z2582 u54 54),(R Z6254 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3738,(R Z6993 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4196 u27 27) u91 91),(R Z7256 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5266,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1835 40),(R Z5763 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6512,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z288,(R (R (R Z4355 u27 27) u91 91) u117 117),(R Z7641 u116 116),Z288⟩,⟨Z1077,Z5392,Z1077,Z1077⟩,⟨(R u40 Z2041 40),Z5964,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3327,Z6732,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),(R Z4582 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R (R Z5481 u27 27) u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2332,Z6122,Z2332,Z2332⟩,⟨Z3563,(R Z6881 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z663,Z4971,Z663,Z663⟩,⟨(R u1 Z1674 1),Z5625,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2651,Z6306,Z2651,Z2651⟩,⟨Z3793,(R Z7051 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4255 u27 27) u91 91),Z7335,(R u1 Z45 1)⟩,⟨(R u84 Z901 84),Z5310,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1888,(R (R Z5784 u106 106) u117 117),Z1888,Z1888⟩,⟨(R u121 Z2952 121),(R Z6560 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4408 u117 117),(R Z7750 u28 28),(R u7 Z310 7)⟩,⟨Z1118,(R Z5412 u117 117),Z1118,Z1118⟩,⟨Z2140,Z6002,Z2140,Z2140⟩,⟨Z3376,Z6767,Z3376,Z3376⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4658 u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1296,(R (R Z5501 u27 27) u91 91),Z1296,Z1296⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6164 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3632,Z6900,Z3632,Z3632⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5016 u106 106),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1730,Z5660,Z1730,Z1730⟩,⟨Z2671,Z6352,Z2671,Z2671⟩,⟨Z3833,Z7078,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4290,(R Z7472 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),Z5338,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 Z1928 40),(R Z5839 u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6646 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4457,Z7814,(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2243 43),Z6036,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3447,Z6806,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z555 12),Z4700,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5545 u106 106),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6204,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3690,Z6947,Z3690,Z3690⟩⟩,⟨⟨(R u12 Z765 12),Z5054,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1762 u106 106),(R Z5694 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6404,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,(R Z7134 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4082 u106 106),Z7203,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5224,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5735,Z1822,Z1822⟩,⟨Z2858,Z6468,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4331 u27 27) u91 91) u106 106),(R Z7593 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5369 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5898,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),(R Z6712 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4546,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z5458 u27 27) u91 91),Z1210,Z1210⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6094 u116 116),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3524,Z6859,Z3524,Z3524⟩⟩,⟨⟨Z635,Z4950,Z635,Z635⟩,⟨(R u31 Z1614 31),(R Z5598 u106 106),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2607 u116 116),Z6270,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3759,Z7010,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4207,(R Z7276 u116 116),(R u65 Z33 65)⟩,⟨Z859,(R Z5272 u106 106),Z859,Z859⟩,⟨Z1846,(R Z5768 u106 106),Z1846,Z1846⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6526 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z292,(R (R Z4362 u27 27) u91 91),(R Z7676 u116 116),Z292⟩,⟨(R (R Z1098 u30 30) u54 54),Z5397,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 Z2052 40),Z5972,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3335,Z6744,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),Z4624,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5485 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u110 110),(R Z6130 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3570,Z6886,Z3570,Z3570⟩⟩,⟨⟨Z679,Z4976,Z679,Z679⟩,⟨(R u65 Z1695 65),Z5633,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6318,Z2657,Z2657⟩,⟨Z3801,Z7055,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4264,(R Z7359 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R (R Z5316 u27 27) u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,(R Z5819 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2956 121),(R Z6568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4415,(R Z7755 u28 28),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R (R Z5419 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2160,Z6014,Z2160,Z2160⟩,⟨Z3384,Z6776,Z3384,Z3384⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4667,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5511 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6172,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3644,Z6906,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),Z5030,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,(R Z5666 u106 106),Z1736,Z1736⟩,⟨Z2678,Z6360,Z2678,Z2678⟩,⟨Z3854,Z7084,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4299 u117 117),Z7506,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),Z5345,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1956,Z5845,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6661,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z334,Z4472,Z7822,Z334⟩,⟨(R u71 Z1165 71),(R (R Z5438 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2247 43),Z6046,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3456,Z6815,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z564 12),(R Z4715 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u31 Z1461 31),Z5559,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u57 Z2515 57),Z6218,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3696,(R Z6961 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u12 Z777 12),Z5201,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u43 Z1773 43),Z5699,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2815 126),(R Z6410 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3879,Z7149,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4098,Z7224,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5237 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z5740,Z1826,Z1826⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6488 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z265,(R (R Z4340 u27 27) u91 91),Z7605,Z265⟩,⟨Z1054,(R Z5375 u106 106),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z5926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z6717,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4564 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R (R Z5462 u27 27) u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2295,Z6104,Z2295,Z2295⟩,⟨Z3533,Z6865,Z3533,Z3533⟩⟩,⟨⟨Z647,(R (R Z4955 u27 27) u91 91),Z647,Z647⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5603,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R Z2612 u116 116),(R Z6286 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3775,(R Z7025 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,(R Z7292 u116 116),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5286,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5772 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2936 57),(R Z6538 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z296,Z4374,(R Z7710 u116 116),Z296⟩,⟨Z1103,Z5401,Z1103,Z1103⟩,⟨(R u40 Z2056 40),Z5980,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z3352,Z6752,Z3352,Z3352⟩⟩,⟨⟨Z446,Z4640,Z446,Z446⟩,⟨(R u57 Z1254 57),(R (R Z5491 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2401,Z6142,Z2401,Z2401⟩,⟨Z3596,Z6890,Z3596,Z3596⟩⟩,⟨⟨(R Z700 u110 110),Z4983,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),Z5638,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6328,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3808,Z7061,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4271,Z7420,(R u65 Z69 65)⟩,⟨Z910,(R (R Z5321 u27 27) u91 91),Z910,Z910⟩,⟨Z1908,(R Z5824 u117 117),Z1908,Z1908⟩,⟨(R u121 Z2960 121),Z6614,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4426,(R (R Z7766 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R (R Z5424 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2196 43),(R Z6022 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3390,Z6786,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4680 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1336 u94 94),(R Z5522 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u40 Z2463 40),Z6180,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3661,Z6920,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z733 71),Z5039,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,Z5680,Z1744,Z1744⟩,⟨(R Z2691 u20 20),Z6374,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3861,Z7104,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4306,(R Z7520 u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),(R Z5353 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5853 u117 117),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z3092 u59 59) u64 64),Z6672,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4491,Z7831,(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1177 u95 95),(R (R Z5443 u27 27) u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6056,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3475,Z6822,Z3475,Z3475⟩⟩,⟨⟨Z609,(R (R Z4922 u27 27) u91 91),Z609,Z609⟩,⟨(R (R Z1495 u94 94) u95 95),Z5566,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u121 Z2542 121),Z6230,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z6975,Z3712,Z3712⟩⟩,⟨⟨Z794,Z5206,Z794,Z794⟩,⟨Z1794,Z5705,Z1794,Z1794⟩,⟨Z2825,Z6428,Z2825,Z2825⟩,⟨Z3883,Z7169,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3951,Z7176,(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R (R (R Z5212 u27 27) u91 91) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1815 u107 107),(R Z5715 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2830 63),Z6446,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4316 u27 27) u91 91),Z7561,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5359 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5860,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6698,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4526,(R Z7842 u116 116),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1197,(R (R Z5449 u27 27) u91 91),Z1197,Z1197⟩,⟨(R u12 Z2257 12),Z6072,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3500,(R Z6841 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z623,(R (R Z4937 u27 27) u91 91),Z623,Z623⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5581 u117 117),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2564,Z6245,Z2564,Z2564⟩,⟨Z3733,Z6985,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4115,(R Z7253 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z5260,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1831 40),Z5750,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2885,Z6506,Z2885,Z2885⟩⟩,⟨⟨Z271,(R (R Z4350 u27 27) u91 91),Z7629,Z271⟩,⟨(R Z1074 u117 117),(R Z5380 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2024 u104 104),Z5958,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3323,Z6725,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4575 u106 106) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z1224,Z1224⟩,⟨(R (R Z2318 u46 46) u61 61),Z6116,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3548,(R Z6872 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z653,(R (R Z4964 u27 27) u91 91),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z5611 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6298,Z2632,Z2632⟩,⟨Z3783,(R Z7043 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,Z7308,(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R Z5299 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1876,(R Z5780 u106 106),Z1876,Z1876⟩,⟨(R u121 Z2949 121),(R Z6554 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4399,(R Z7742 u28 28),(R u7 Z306 7)⟩,⟨Z1112,(R Z5408 u117 117),Z1112,Z1112⟩,⟨(R u121 Z2126 121),(R Z5990 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,Z6760,Z3372,Z3372⟩⟩,⟨⟨Z472,Z4652,Z472,Z472⟩,⟨(R u121 Z1280 121),(R (R Z5497 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6158,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3615,Z6897,Z3615,Z3615⟩⟩,⟨⟨Z705,Z5006,Z705,Z705⟩,⟨Z1724,Z5655,Z1724,Z1724⟩,⟨Z2667,(R Z6344 u116 116),Z2667,Z2667⟩,⟨Z3827,(R Z7072 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4286,(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u27 27),Z5329,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1923 u117 117),(R Z5832 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2965,Z6638,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z327 71),Z4450,(R Z7806 u116 116),(R u71 Z327 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5429 u27 27) u91 91),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6030,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3443,Z6795,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z550 12),(R Z4694 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1433,Z5540,Z1433,Z1433⟩,⟨(R (R Z2503 u110 110) u128 128),Z6192,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3677,Z6934,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z749 71),(R Z5047 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u106 106),(R Z5689 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6394 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3868,(R Z7129 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4064 u27 27) u91 91),Z7198,(R u1 Z14 1)⟩,⟨(R Z809 u76 76),(R (R Z5220 u27 27) u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u40 Z1819 40),Z5730,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u63 Z2840 63),(R Z6456 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4322 u27 27) u91 91),(R Z7589 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,Z5366,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z5874,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6708,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4539 u117 117),(R Z7852 u116 116),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5454 u27 27) u91 91) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2285,Z6086,Z2285,Z2285⟩,⟨Z3517,(R Z6847 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z629,Z4947,Z629,Z629⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5590,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2585 u54 54),(R Z6256 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3739,(R Z6995 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4199,Z7265,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R Z5269 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1836 40),(R (R Z5764 u106 106) u117 117),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2908,Z6518,Z2908,Z2908⟩⟩,⟨⟨Z289,(R (R (R Z4356 u27 27) u91 91) u117 117),(R Z7648 u28 28),Z289⟩,⟨Z1079,(R Z5393 u117 117),Z1079,Z1079⟩,⟨(R u40 Z2042 40),Z5966,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3328,(R Z6738 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R Z4583 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,(R (R Z5482 u27 27) u91 91),Z1228,Z1228⟩,⟨Z2334,Z6124,Z2334,Z2334⟩,⟨Z3564,(R Z6883 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4972,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5626,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z6308,Z2652,Z2652⟩,⟨Z3795,Z7052,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4256 u27 27) u91 91),Z7336,(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R (R Z5313 u27 27) u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,(R Z5786 u106 106),Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4409,(R Z7751 u28 28),(R u7 Z314 7)⟩,⟨Z1121,(R Z5413 u117 117),Z1121,Z1121⟩,⟨Z2151,Z6004,Z2151,Z2151⟩,⟨Z3378,Z6771,Z3378,Z3378⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4659 u117 117),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5503 u27 27) u91 91) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),Z6166,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3635,Z6901,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5017 u106 106) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,Z5661,Z1732,Z1732⟩,⟨Z2672,Z6354,Z2672,Z2672⟩,⟨Z3835,(R Z7080 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4291,(R Z7488 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z5341,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z5840,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6648 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4458,(R Z7815 u116 116),(R u71 Z331 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5435 u27 27) u91 91),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u43 Z2244 43),Z6040,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3449,(R Z6808 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z557 12),(R Z4710 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1447,(R (R Z5547 u106 106) u117 117),Z1447,Z1447⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3691,Z6952,Z3691,Z3691⟩⟩,⟨⟨(R u12 Z770 12),Z5197,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1763 u106 106),Z5695,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2809 126),Z6406,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3876,(R (R Z7135 u28 28) u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4084 u106 106),Z7204,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5227,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1823 40),Z5736,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6472,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z247,(R (R (R Z4332 u27 27) u91 91) u106 106),(R Z7594 u28 28),Z247⟩,⟨Z1047,Z5370,Z1047,Z1047⟩,⟨(R u7 Z1996 7),Z5902,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6713,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),Z4547,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1213 84),(R (R Z5459 u27 27) u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6096 u116 116),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3527,Z6860,Z3527,Z3527⟩⟩,⟨⟨Z641,(R (R Z4952 u27 27) u91 91),Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5600,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),Z6272,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3760,(R Z7014 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4214 u106 106),Z7277,(R u65 Z34 65)⟩,⟨Z864,(R (R Z5273 u106 106) u117 117),Z864,Z864⟩,⟨Z1848,(R Z5769 u106 106),Z1848,Z1848⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6528 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z293,(R (R Z4363 u27 27) u91 91),Z7682,Z293⟩,⟨(R (R Z1100 u30 30) u54 54),Z5398,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 Z2053 40),Z5974,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3337,Z6745,Z3337,Z3337⟩⟩,⟨⟨Z436,Z4628,Z436,Z436⟩,⟨(R u57 Z1244 57),(R (R Z5486 u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2345 u110 110),(R Z6132 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3589,Z6887,Z3589,Z3589⟩⟩,⟨⟨Z680,Z4977,Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z5634 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6320,Z2658,Z2658⟩,⟨Z3803,Z7056,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4266,(R Z7375 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,Z5820,Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z6602,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4416,(R Z7763 u28 28),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R (R Z5420 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2161 u46 46),Z6016,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3385,(R Z6777 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z493,Z4668,Z493,Z493⟩,⟨Z1316,Z5513,Z1316,Z1316⟩,⟨(R (R Z2453 u107 107) u127 127),Z6174,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3645,Z6909,Z3645,Z3645⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5032 u117 117),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1738,(R (R Z5668 u106 106) u117 117),Z1738,Z1738⟩,⟨Z2680,(R Z6362 u28 28),Z2680,Z2680⟩,⟨Z3858,Z7088,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,(R Z4300 u117 117),Z7509,Z141⟩,⟨(R u84 Z1002 84),(R Z5348 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,(R Z5847 u117 117),Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z6664,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4474 u106 106),Z7827,(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2248 43),Z6048,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3458,Z6817,Z3458,Z3458⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4716 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1464,Z5561,Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z6224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,Z6965,Z3707,Z3707⟩⟩,⟨⟨Z782,Z5202,Z782,Z782⟩,⟨(R u43 Z1779 43),Z5700,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u126 Z2816 126),(R Z6412 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,(R Z7156 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R Z7225 u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z828 1),Z5239,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1827,Z5741,Z1827,Z1827⟩,⟨(R Z2876 u127 127),Z6492,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z267,(R (R Z4342 u27 27) u91 91),(R Z7610 u116 116),Z267⟩,⟨Z1060,(R Z5376 u106 106),Z1060,Z1060⟩,⟨(R u71 Z2019 71),Z5930,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,Z6719,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R Z4565 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R (R (R Z5465 u27 27) u91 91) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2306,Z6108,Z2306,Z2306⟩,⟨Z3534,Z6866,Z3534,Z3534⟩⟩,⟨⟨Z649,(R (R (R Z4956 u27 27) u91 91) u106 106),Z649,Z649⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5604 u117 117),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2613,(R Z6288 u116 116),Z2613,Z2613⟩,⟨Z3776,Z7026,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,Z7294,(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5287,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5774 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R Z6542 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z297,Z4376,(R Z7728 u116 116),Z297⟩,⟨Z1105,Z5403,Z1105,Z1105⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨Z3353,(R Z6754 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z452 12),Z4642,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1268 121),(R (R Z5492 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2402 43),Z6144,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3609,(R Z6891 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4987 u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5639 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),Z6334,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3809,Z7067,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4272,Z7428,(R u65 Z70 65)⟩,⟨Z915,(R (R Z5322 u27 27) u91 91),Z915,Z915⟩,⟨Z1919,Z5825,Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z6620,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4430 u106 106),(R (R Z7768 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5425 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2198 43),(R Z6024 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3433,Z6789,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4682,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1337 u94 94),Z5524,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u40 Z2472 40),Z6182,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3663,(R Z6922 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z736 71),Z5040,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,Z5682,Z1750,Z1750⟩,⟨(R Z2692 u20 20),Z6376,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3862,Z7107,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4307,Z7539,(R u84 Z183 84)⟩,⟨(R u84 Z1010 84),Z5355,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5854,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z6689,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4498 u117 117),(R Z7832 u116 116),(R u7 Z339 7)⟩,⟨Z1182,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1182,Z1182⟩,⟨Z2253,Z6058,Z2253,Z2253⟩,⟨Z3488,Z6823,Z3488,Z3488⟩⟩,⟨⟨Z615,(R Z4927 u106 106),Z615,Z615⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5568 u117 117),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u121 Z2547 121),Z6232,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z6976,Z3713,Z3713⟩⟩,⟨⟨Z798,(R (R Z5208 u27 27) u91 91),Z798,Z798⟩,⟨Z1797,(R Z5709 u106 106),Z1797,Z1797⟩,⟨Z2826,Z6434,Z2826,Z2826⟩,⟨Z3884,(R Z7170 u116 116),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3959 u117 117),Z7185,(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R (R Z5214 u27 27) u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1816 u107 107),Z5725,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2833 63),Z6448,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4318 u27 27) u91 91),(R Z7566 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5360,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5864 u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z3120 u128 128),(R Z6702 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4531,(R Z7849 u116 116),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1203 u20 20),(R (R (R Z5450 u27 27) u91 91) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u12 Z2258 12),Z6074,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3501,(R Z6844 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z625,Z4941,Z625,Z625⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5584,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2576,Z6248,Z2576,Z2576⟩,⟨Z3735,Z6986,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4116,(R Z7254 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z5263,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,(R Z5761 u106 106),Z1832,Z1832⟩,⟨(R u40 Z2888 40),Z6508,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z272,(R (R Z4351 u27 27) u91 91),(R Z7632 u116 116),Z272⟩,⟨(R Z1075 u117 117),Z5390,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 Z2031 40),Z5960,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3325,Z6728,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z4579 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R (R (R Z5470 u27 27) u91 91) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6118,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,Z6878,Z3550,Z3550⟩⟩,⟨⟨Z654,Z4966,Z654,Z654⟩,⟨(R u1 Z1666 1),(R (R Z5613 u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u59 59),Z6300,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3786,Z7047,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R Z7322 u28 28),(R u1 Z43 1)⟩,⟨Z897,Z5301,Z897,Z897⟩,⟨Z1879,(R Z5781 u106 106),Z1879,Z1879⟩,⟨(R u121 Z2950 121),(R Z6556 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4405 u117 117),(R Z7744 u28 28),(R u7 Z308 7)⟩,⟨Z1114,Z5409,Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R Z5992 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z6761,Z3373,Z3373⟩⟩,⟨⟨Z483,Z4654,Z483,Z483⟩,⟨(R Z1282 u91 91),(R (R (R Z5499 u27 27) u91 91) u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2429,Z6160,Z2429,Z2429⟩,⟨Z3619,Z6898,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),(R Z5008 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,Z5656,Z1726,Z1726⟩,⟨Z2668,Z6346,Z2668,Z2668⟩,⟨Z3829,Z7075,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4287,(R Z7452 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z5334,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,(R Z5833 u117 117),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6642,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4453 u117 117),Z7812,(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R (R Z5431 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6032,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3445,Z6799,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z551 12),(R Z4696 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u84 Z1435 84),(R Z5543 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6194 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3679,Z6939,Z3679,Z3679⟩⟩,⟨⟨(R Z754 u95 95),(R Z5051 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1760 u106 106),Z5691,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6398,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3873,(R Z7130 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4067,Z7199,(R u1 Z15 1)⟩,⟨(R Z810 u76 76),Z5222,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1820,Z5732,Z1820,Z1820⟩,⟨Z2848,Z6462,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4328 u27 27) u91 91),(R Z7590 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5367,Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5878,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6709 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4543,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1208 u20 20),(R (R Z5456 u27 27) u91 91),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6090,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3519,Z6856,Z3519,Z3519⟩⟩,⟨⟨Z631,(R Z4948 u117 117),Z631,Z631⟩,⟨(R u31 (R Z1574 u27 27) 31),Z5591,(R u31 (R Z1574 u27 27) 31),(R u31 (R Z1574 u27 27) 31)⟩,⟨Z2596,Z6264,Z2596,Z2596⟩,⟨Z3756,(R Z6997 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,Z7266,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z5270 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1837 40),(R Z5765 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6522,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z290,(R (R Z4359 u27 27) u91 91),Z7661,Z290⟩,⟨Z1082,Z5394,Z1082,Z1082⟩,⟨(R u40 Z2044 40),Z5968,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3331,Z6740,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z428 65),(R Z4584 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,(R (R Z5483 u27 27) u91 91),Z1232,Z1232⟩,⟨Z2336,Z6126,Z2336,Z2336⟩,⟨Z3566,Z6884,Z3566,Z3566⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4973,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5628 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z6310 u28 28),Z2655,Z2655⟩,⟨Z3799,Z7053,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4260,Z7337,(R u65 Z63 65)⟩,⟨(R u84 Z903 84),(R (R Z5314 u27 27) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1894,Z5817,Z1894,Z1894⟩,⟨(R u121 Z2954 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4411,(R (R Z7752 u28 28) u116 116),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z5415,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2157 u46 46),Z6006,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3380,Z6772,Z3380,Z3380⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4664,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5504 u27 27) u91 91) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6168,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3641,Z6903,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z716 7),(R Z5018 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R Z5664 u106 106),Z1734,Z1734⟩,⟨Z2674,Z6356,Z2674,Z2674⟩,⟨Z3837,Z7081,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4292,(R Z7491 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R Z5342 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1937 40),Z5841,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6650,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4462,(R Z7817 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z5436 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2245 43),Z6042,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3451,Z6811,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z559 12),(R Z4711 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u31 Z1458 31),(R Z5548 u106 106),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3692,Z6953,Z3692,Z3692⟩⟩,⟨⟨(R u12 Z771 12),(R Z5198 u106 106),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1764 u106 106),Z5696,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2812 126),Z6408,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3877,(R Z7136 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4091,Z7207,(R u65 Z19 65)⟩,⟨(R u1 Z819 1),(R Z5231 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u40 Z1824 40),Z5738,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6484,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z261,(R (R Z4338 u27 27) u91 91),(R (R Z7595 u28 28) u116 116),Z261⟩,⟨Z1049,Z5371,Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z5906,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6714,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z387,(R Z4562 u106 106),Z387,Z387⟩,⟨(R u84 Z1215 84),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6100,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3528,(R Z6861 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z644,(R (R Z4953 u27 27) u91 91),Z644,Z644⟩,⟨Z1649,Z5601,Z1649,Z1649⟩,⟨(R Z2610 u116 116),Z6281,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3762,Z7016,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R Z4215 u106 106),Z7279,Z35⟩,⟨Z882,(R Z5274 u106 106),Z882,Z882⟩,⟨Z1853,(R (R Z5770 u106 106) u117 117),Z1853,Z1853⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6530,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z294,(R (R Z4364 u27 27) u91 91),(R Z7693 u28 28),Z294⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5399 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 Z2054 40),Z5976,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3341,(R Z6746 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z440,Z4632,Z440,Z440⟩,⟨(R u57 Z1245 57),(R (R Z5488 u27 27) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2346 u110 110),Z6138,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3594,Z6888,Z3594,Z3594⟩⟩,⟨⟨Z683,Z4979,Z683,Z683⟩,⟨(R u65 Z1700 65),Z5635,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6322,Z2659,Z2659⟩,⟨Z3805,Z7057,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4267,Z7399,(R u65 Z67 65)⟩,⟨Z908,(R (R Z5319 u27 27) u91 91),Z908,Z908⟩,⟨Z1899,Z5821,Z1899,Z1899⟩,⟨(R u121 Z2958 121),Z6604,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4422,(R (R Z7764 u28 28) u116 116),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5421 u27 27) u91 91) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2162 u46 46),Z6018,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3386,(R Z6783 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z4674,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1317,(R Z5517 u117 117),Z1317,Z1317⟩,⟨Z2454,Z6176,Z2454,Z2454⟩,⟨Z3649,Z6911,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),Z5034,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R Z5669 u106 106),Z1739,Z1739⟩,⟨Z2683,(R Z6364 u28 28),Z2683,Z2683⟩,⟨Z3859,Z7092,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4303,(R Z7510 u116 116),(R u12 Z156 12)⟩,⟨(R u84 Z1004 84),Z5350,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1960,(R Z5848 u117 117),Z1960,Z1960⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6666 u116 116),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4476 u106 106),(R Z7828 u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5440 u27 27) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6052,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3469,Z6818,Z3469,Z3469⟩⟩,⟨⟨Z599,Z4723,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5562 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6226 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R Z6972 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z787,Z5203,Z787,Z787⟩,⟨Z1788,(R Z5702 u117 117),Z1788,Z1788⟩,⟨(R u126 Z2818 126),Z6422,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,Z7159,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,Z7227,(R u65 Z23 65)⟩,⟨(R u1 Z830 1),(R Z5243 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1828,Z5744,Z1828,Z1828⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6494 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z268,(R (R Z4343 u27 27) u91 91),Z7612,Z268⟩,⟨Z1070,(R Z5377 u106 106),Z1070,Z1070⟩,⟨(R u71 Z2021 71),Z5942,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z6720,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z404 1),(R Z4566 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1221 84),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,Z6110,Z2310,Z2310⟩,⟨Z3545,(R Z6867 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z650,(R (R Z4960 u27 27) u91 91),Z650,Z650⟩,⟨(R (R Z1657 u95 95) u128 128),Z5606,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2619,Z6292,Z2619,Z2619⟩,⟨Z3778,(R Z7036 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4239 u117 117),Z7295,(R u1 Z39 1)⟩,⟨(R Z888 u20 20),(R Z5288 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5775 u106 106) u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2946 57),(R Z6544 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z298,Z4380,Z7729,Z298⟩,⟨Z1106,(R Z5404 u117 117),Z1106,Z1106⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5984,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3355,Z6756,Z3355,Z3355⟩⟩,⟨⟨(R u12 Z453 12),Z4643,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1270 121),(R (R Z5494 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2404 63),Z6148,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3610,Z6893,Z3610,Z3610⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4988,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1712,Z5644,Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z6338,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3823,Z7069,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4274 u106 106),(R Z7434 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R Z5323 u27 27) u91 91) u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1920 u117 117),Z5826,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),(R Z6622 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4432 u106 106),Z7799,(R u71 Z324 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5426 u27 27) u91 91),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u43 Z2202 43),Z6026,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3437,Z6790,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4683,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1339 u94 94),Z5525,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6184,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3670,Z6925,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z740 71),(R Z5043 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,(R Z5683 u117 117),Z1751,Z1751⟩,⟨Z2731,Z6380,Z2731,Z2731⟩,⟨Z3863,Z7112,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4308,Z7543,(R u84 Z186 84)⟩,⟨(R u84 Z1013 84),Z5356,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5855,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z6690,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4499 u117 117),Z7837,(R u7 Z340 7)⟩,⟨Z1184,(R (R Z5446 u27 27) u91 91),Z1184,Z1184⟩,⟨Z2254,Z6060,Z2254,Z2254⟩,⟨Z3489,Z6826,Z3489,Z3489⟩⟩,⟨⟨Z618,Z4931,Z618,Z618⟩,⟨(R (R Z1497 u94 94) u95 95),Z5574,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u121 Z2548 121),Z6236,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z6979,Z3715,Z3715⟩⟩,⟨⟨Z799,(R (R Z5209 u27 27) u91 91),Z799,Z799⟩,⟨Z1803,(R Z5710 u106 106),Z1803,Z1803⟩,⟨(R u63 Z2827 63),Z6440,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3885,(R Z7172 u116 116),Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39008 ok39008)
