import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918844284206678088) (lf 1071975465952804952) (lf 57349)) (node (lf 1324114368157466630) (lf 900818887292551220) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1035941177416278150) (lf 1130534357481406472) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584210993) (lf 5534689831825006821388) (lf 7584210993) (lf 7584210993))) (node (node (lf 106507) (lf 1117024658312331376) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 9150611983537613340730) (lf 11879702695) (lf 11879702695)) (node (lf 7583948873) (lf 1130525562327777302) (lf 7583948873) (lf 7583948873)) (node (lf 3195139) (lf 828750302298767380) (lf 3195139) (lf 3195139))) (node (node (lf 29138736029701) (lf 123151745466392) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819259543) (lf 9150593979034708475980) (lf 12819259543) (lf 12819259543)) (node (lf 123709622493385) (lf 1103492970520854566) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244351) (lf 909818389160312858) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 119857237147676) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421873) (lf 9150612001129799385178) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 134705073422430) (lf 1892455) (lf 1892455)) (node (lf 918820095219302428) (lf 8191264187117543702566) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1335429) (lf 1035940073810214988) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 116560312827956) (lf 11879620745) (lf 11879620745)) (node (lf 118760746303624) (lf 1130507969470382092) (lf 118760746303624) (lf 118760746303624)) (node (lf 2023669) (lf 7453160222693544607756) (lf 2023669) (lf 2023669))) (node (node (lf 112711552868493) (lf 1116978477548142616) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 12885606464) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 138003205521434) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 891813891221798932) (lf 3260685) (lf 3260685))) (node (node (lf 954862087049461892) (lf 1117018059967332376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2039993) (lf 1026937269984608340) (lf 2039993) (lf 2039993)) (node (lf 122610245066955) (lf 1130522265135022122) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293521) (lf 828753601639006240) (lf 3293521) (lf 3293521))) (node (node (lf 123705863954589) (lf 7822230229749414133804) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630403) (lf 136354475212896) (lf 1630403) (lf 1630403)) (node (lf 1108016365720846502) (lf 6051207670890045292552) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1008900883859898412) (lf 8781559999676346351658) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 2483101701) (lf 123154631229526) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982156300426) (lf 1130500273425743892) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040053) (lf 7969759128750899150860) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 1080962874132037656) (lf 1433739) (lf 1433739)) (node (lf 1482931) (lf 112163608428616) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 1103492970118201376) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 6493974572352735019030) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 9150359765465805717532) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126003273486450858) (lf 9150611997831264501844) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123160269373598) (lf 138000521297968) (lf 123160269373598) (lf 123160269373598)) (node (lf 3187075) (lf 7453250307880231714852) (lf 3187075) (lf 3187075))) (node (node (lf 3422871587) (lf 954857684774584364) (lf 3422871587) (lf 3422871587)) (node (lf 15369609417) (lf 16643981418) (lf 15369609417) (lf 15369609417)) (node (lf 13282196226605860028488) (lf 720650714149552136) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1008905281906409524) (lf 909831590682116158) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 188423) (lf 15033524320) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 9150485882748046737466) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 1103469879702585366) (lf 6375989323) (lf 6375989323)) (node (lf 136905775325369) (lf 999876090070286348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 1035937872303685656) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 9150611991234194735176) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 1103490771363348516) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227943) (lf 1071957876451164182) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 109961632350236) (lf 18143888187405) (lf 18143888187405)) (node (lf 21341143103) (lf 123152416637014) (lf 21341143103) (lf 21341143103)) (node (lf 7181475939) (lf 1130525565012131902) (lf 7181475939) (lf 7181475939)) (node (lf 119856096296984) (lf 8781559996377811468324) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 12148056227) (lf 1026915280154820652) (lf 12148056227) (lf 12148056227)) (node (lf 43435608825923) (lf 1130496974085505032) (lf 43435608825923) (lf 43435608825923)) (node (lf 62129856929895) (lf 999900281473581064) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035930178205564986) (lf 1071978769453793374) (lf 1035930178205564986) (lf 1035930178205564986))))) (node (node (node (node (lf 548869) (lf 109960491614280) (lf 548869) (lf 548869)) (node (lf 1433767) (lf 9150485879449511854132) (lf 1433767) (lf 1433767)) (node (lf 7047028807) (lf 137998104739852) (lf 7047028807) (lf 7047028807)) (node (lf 16175186156) (lf 6124985642184786214924) (lf 16175186156) (lf 16175186156))) (node (node (lf 1155211) (lf 16644104312) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (node (lf 7584096333) (lf 134700912082970) (lf 7584096333) (lf 7584096333)) (node (lf 3293443) (lf 828752501322055700) (lf 3293443) (lf 3293443))) (node (node (lf 83418980732527781374738436) (lf 136347495612440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577257623) (lf 8855464088253328293964) (lf 16577257623) (lf 16577257623)) (node (lf 1117015867454554312) (lf 1130525563401519142) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162439) (lf 118759604551706) (lf 3162439) (lf 3162439))) (node (node (lf 999903581619609750) (lf 1026906484061798428) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115691323553) (lf 1117012562409242714) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 138004682096744) (lf 57731273252903) (lf 57731273252903)) (node (lf 1026906486276390940) (lf 7969786166841337839658) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1335431) (lf 1117004867103031372) (lf 1335431) (lf 1335431)) (node (lf 101166882275492) (lf 1035926877187522612) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 134699570495500) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 909804095509053452) (lf 2007219) (lf 2007219))) (node (node (lf 7526974222789667537028) (lf 94563771711512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460909) (lf 9150593972437638709312) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1103472079396962336) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 101165002719252) (lf 3211535) (lf 3211535))) (node (node (lf 1252013892092182534) (lf 1117019159478976536) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16711688377) (lf 1117009263874195540) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967331868874) (lf 1130534359763107882) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211615) (lf 909828290536620064) (lf 3211615) (lf 3211615))) (node (node (lf 123708011454621) (lf 98967589650476) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 1117018059967381604) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 828744803935240200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 94567328989228) (lf 972878686393663536) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 9463472261) (lf 1106006) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 1116991671688314932) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167996941) (lf 1103490770289606676) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 792710507210866700) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 102261695397912) (lf 1695879) (lf 1695879)) (node (lf 1532083) (lf 116561655005256) (lf 1532083) (lf 1532083)) (node (lf 52232641470487) (lf 137999447556128) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277083) (lf 7453223278585886048278) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 810733701947621404) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107373) (lf 126458065109076) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 138001998348358) (lf 1843297) (lf 1843297)) (node (lf 131950724382727) (lf 7969786163542802956324) (lf 131950724382727) (lf 131950724382727))) (node (node (lf 12013838499) (lf 9150539918246993887276) (lf 12013838499) (lf 12013838499)) (node (lf 15369576581) (lf 1103463281693196296) (lf 15369576581) (lf 15369576581)) (node (lf 60480320979018) (lf 7305658325498614562824) (lf 60480320979018) (lf 60480320979018)) (node (lf 1080962875944468532) (lf 909835988728627270) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 1237127) (lf 15301640203) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 112162668904506) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1103473178237517846) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 7305586274501646270484) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3422740499) (lf 112155958018072) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 9150620998433449492552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 134701181108260) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162411) (lf 891795196571336726) (lf 3162411) (lf 3162411))) (node (node (lf 17594132365324) (lf 8412670146501176623132) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691405471) (lf 125351439925334) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 1103500669249847366) (lf 15369789603) (lf 15369789603)) (node (lf 126452897726488) (lf 7453277330577507614758) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 12148121765) (lf 9150620983040286703660) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 138001058430984) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648379043718676558) (lf 7453376393276635529224) (lf 1648379043718676558) (lf 1648379043718676558)) (node (lf 1116994971498381370) (lf 8191264200311683235902) (lf 1116994971498381370) (lf 1116994971498381370))))) (node (node (node (node (lf 548875) (lf 1026930675532202056) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 112162266251316) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 1103473177566429196) (lf 7047159881) (lf 7047159881)) (node (lf 16175169712) (lf 7010429357724455305228) (lf 16175169712) (lf 16175169712))) (node (node (lf 42333143932933) (lf 900805692213133336) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583343) (lf 9150666026733141884986) (lf 16040583343) (lf 16040583343)) (node (lf 1513271052682756168) (lf 138000118136858) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 3211529) (lf 7453232284685629177876) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 14630469656) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986675349635222) (lf 9150621000632472748108) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136354476007624) (lf 1130534359494672422) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293511) (lf 909835981346619418) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293661) (lf 9150620974244193681436) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118384) (lf 136354072559706) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 65428391780391) (lf 630578721601978376) (lf 65428391780391) (lf 65428391780391)) (node (lf 1116978478823964700) (lf 999900283755282474) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1597579) (lf 116557561380948) (lf 1597579) (lf 1597579)) (node (lf 101166882259080) (lf 9150566944242804670516) (lf 101166882259080) (lf 101166882259080)) (node (lf 99740291233317385855918090) (lf 137998641610772) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 7453205258689818394636) (lf 2023603) (lf 2023603))) (node (node (lf 647179) (lf 1080958476085461016) (lf 647179) (lf 647179)) (node (lf 132504104607917) (lf 126456722931776) (lf 132504104607917) (lf 132504104607917)) (node (lf 48384216547348) (lf 1103475377931894816) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326223) (lf 7453376399873705295892) (lf 3326223) (lf 3326223))) (node (node (lf 10671546515) (lf 868376) (lf 10671546515) (lf 10671546515)) (node (lf 34638576050203) (lf 8412724220483030745172) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 1103490772168654896) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178857) (lf 7453340377673756033056) (lf 3178857) (lf 3178857))) (node (node (lf 1008911880453079196) (lf 8043618180232095678508) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235375299) (lf 1080990361923174502) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 675614717875765256) (lf 66528037642343) (lf 66528037642343)) (node (lf 837768496066019380) (lf 7453376415266868084784) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 10000375941) (lf 1035947770391609434) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 136351522422836) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480269) (lf 1103500665894404116) (lf 15906480269) (lf 15906480269)) (node (lf 16712130791) (lf 101164465848332) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 1116998268757737496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 1117002666804428872) (lf 12550824083) (lf 12550824083)) (node (lf 4353854988144777773078) (lf 1103475378200330276) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3211553) (lf 828755799991205910) (lf 3211553) (lf 3211553))) (node (node (lf 10404224881745549475850) (lf 7527109337371195686940) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12953559197) (lf 131955623329876) (lf 12953559197) (lf 12953559197)) (node (lf 53332622901280) (lf 138003608961118) (lf 53332622901280) (lf 53332622901280)) (node (lf 102263909990424) (lf 999900283352629284) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 15235113123) (lf 1116987273641639980) (lf 15235113123) (lf 15235113123)) (node (lf 15369674885) (lf 137997836304392) (lf 15369674885) (lf 15369674885)) (node (lf 16175177957) (lf 7305676339897124077576) (lf 16175177957) (lf 16175177957)) (node (lf 864793392365174842) (lf 1071965575314260038) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 1188963496369373188) (lf 15435874315) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739076749) (lf 12482953274) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1103478675795738646) (lf 14966972615) (lf 14966972615)) (node (lf 2056429) (lf 765693303332225044) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 116554004594712) (lf 14161191059) (lf 14161191059)) (node (lf 12416606375) (lf 9150666034429723279432) (lf 12416606375) (lf 12416606375)) (node (lf 48933972287513) (lf 1130496976098770982) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309867) (lf 8781559988681230073878) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 9150539909450900865052) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 1117019159478976598) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 1103512763877933126) (lf 1876069) (lf 1876069)) (node (lf 136348502523928) (lf 972878685722574886) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 15369412773) (lf 9150666019036560490540) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 1103492968507588616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436235950) (lf 7969903241739952013320) (lf 131957436235950) (lf 131957436235950)) (node (lf 954868683447631936) (lf 909835983359918150) (lf 954868683447631936) (lf 954868683447631936))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875280517398604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 8412670159695316156468) (lf 12416589991) (lf 12416589991)) (node (lf 14564270279) (lf 1103478675124649996) (lf 14564270279) (lf 14564270279)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 9887797121270128132100) (lf 1026906483658555416) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 167130062790700) (lf 8265060184905422045248) (lf 167130062790700) (lf 167130062790700)) (node (lf 1728595) (lf 138001460477978) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 828759098391920660) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283269) (lf 1117015860944044056) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515701) (lf 9150666036628746534988) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 1130507971483648042) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178833) (lf 999917870841004058) (lf 3178833) (lf 3178833))) (node (node (lf 1297089473536073756) (lf 9150666010240467468316) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 869298094524989600) (lf 126458870415456) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 135805726941383) (lf 7453151213295266594824) (lf 135805726941383) (lf 135805726941383)) (node (lf 864785695783780396) (lf 7453376411968333201450) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 7158066364012550996100) (lf 1080980468130512980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 8486529193584326639668) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 120410282221763) (lf 1103473178103300116) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 738667311682322444) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 954862082686615576) (lf 1302673) (lf 1302673)) (node (lf 16174686353) (lf 131954281152576) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530389) (lf 134702523744288) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162391) (lf 909808495569223700) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 6641602571436743295004) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276715) (lf 123159530176596) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195727) (lf 1103500667773452336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244399) (lf 8191327234213792120864) (lf 3244399) (lf 3244399))) (node (node (lf 1335331) (lf 8043699245025388494892) (lf 1335331) (lf 1335331)) (node (lf 14295867587) (lf 131956831289446) (lf 14295867587) (lf 14295867587)) (node (lf 62129454227529) (lf 828750301493461000) (lf 62129454227529) (lf 62129454227529)) (node (lf 954862086109429812) (lf 8781560002974881234992) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 1220741) (lf 14630838362) (lf 1220741) (lf 1220741)) (node (lf 24741830492172) (lf 105565599039546) (lf 24741830492172) (lf 24741830492172)) (node (lf 647239) (lf 1103512760522489876) (lf 647239) (lf 647239)) (node (lf 66528373178456) (lf 8191264172823892541452) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10805715081) (lf 109956934729752) (lf 10805715081) (lf 10805715081)) (node (lf 3557179412) (lf 9150593976835685220424) (lf 3557179412) (lf 3557179412)) (node (lf 66526426882133) (lf 134702523777060) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178789) (lf 891813891356016662) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 7084401006900703232156) (lf 1080983764853276758) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101313184) (lf 138004682702958) (lf 15101313184) (lf 15101313184)) (node (lf 112159514787864) (lf 7453376408669798318116) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 55528894341157) (lf 119858310889516) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276696379524) (lf 1130493675550572552) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15906676909) (lf 792708308187611144) (lf 15906676909) (lf 15906676909)) (node (lf 102263910219834) (lf 999917876880851032) (lf 102263910219834) (lf 102263910219834)))) (node (node (node (lf 9731907717) (lf 136348770959466) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488486540) (lf 8855419042361449857082) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231113) (lf 1130507970141470742) (lf 5302231113) (lf 5302231113)) (node (lf 1941693) (lf 81370839990292) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 116555346771992) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 9150539935839179931724) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769369) (lf 1103486373450989606) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309873) (lf 909815090625380378) (lf 3309873) (lf 3309873))) (node (node (lf 103364630315148) (lf 1116978477548617756) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362584112) (lf 16107044950) (lf 4362584112) (lf 4362584112)) (node (lf 6980149284) (lf 138002266128458) (lf 6980149284) (lf 6980149284)) (node (lf 810733704162213916) (lf 7453340380972290916390) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 125906229436549) (lf 9150422829054728552500) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486189767) (lf 1130525561388253192) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407076245678) (lf 8191327221019652587528) (lf 131407076245678) (lf 131407076245678)) (node (lf 1035933476740448320) (lf 972888577166475338) (lf 1035933476740448320) (lf 1035933476740448320)))))) (node (node (node (node (node (lf 90117) (lf 954873081225707592) (lf 1071978764487688286) (lf 90117)) (node (lf 161635054706694) (lf 8043681235024925491252) (lf 161635054706694) (lf 161635054706694)) (node (lf 1035941177349128326) (lf 1103463281961631756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161841) (lf 666609712409772044) (lf 7584161841) (lf 7584161841))) (node (node (lf 221195) (lf 16107044871) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (node (lf 7584096335) (lf 134700241584150) (lf 7584096335) (lf 7584096335)) (node (lf 3219847) (lf 7453205263087864905748) (lf 3219847) (lf 3219847))) (node (node (lf 46732801155093) (lf 125351037157400) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819161239) (lf 123158993305676) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930389) (lf 1130514568285077542) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277119) (lf 909820588183601178) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 1008892085552283676) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421857) (lf 125358956118106) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029942616135) (lf 138003608305758) (lf 61029942616135) (lf 61029942616135)) (node (lf 954848892238331932) (lf 909818391173873702) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1597573) (lf 112157300195339) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 981883680853770292) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 1130512367516958732) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 720652908340920332) (lf 2056437) (lf 2056437))) (node (node (lf 95118293049477) (lf 10469212184) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 8265123235300205346880) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 138003608223770) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 909828289731313684) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957683957892) (lf 15301640216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 1035944469373567060) (lf 12953526453) (lf 12953526453)) (node (lf 137453853434066) (lf 1130525563669954602) (lf 137453853434066) (lf 137453853434066)) (node (lf 3342673) (lf 7453232291282698944544) (lf 3342673) (lf 3342673))) (node (node (lf 123708011454623) (lf 8412526040109193527340) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663171) (lf 8855473108646722584676) (lf 1663171) (lf 1663171)) (node (lf 1071983720075411622) (lf 6124994647185017716744) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1026915282369413164) (lf 8191327239711350259754) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1409392645) (lf 125353654517846) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 8855473082258443518004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981896882577490058) (lf 134702523645972) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007269) (lf 765688909446594572) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 1116991671687872536) (lf 1695883) (lf 1695883)) (node (lf 12550840499) (lf 954873077937373256) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 1130514567882424352) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 828750302432985110) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233365) (lf 94568469331996) (lf 48930482233365) (lf 48930482233365)) (node (lf 1126004372998078634) (lf 125358553464916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926708908190) (lf 1130534360165761072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3219847) (lf 7969759141945038684196) (lf 3219847) (lf 3219847))) (node (node (lf 6644097059) (lf 8265096202707324796972) (lf 6644097059) (lf 6644097059)) (node (lf 13758963845) (lf 136355548954736) (lf 13758963845) (lf 13758963845)) (node (lf 61030076801099) (lf 7453223270889304653832) (lf 61030076801099) (lf 61030076801099)) (node (lf 1026919680415924276) (lf 972881985465417790) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 319495) (lf 125353654567012) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 8043699252721969889338) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 1130491477466808342) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437720) (lf 6272568606372032331796) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1543675923) (lf 109958276907032) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 125357748158536) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882121) (lf 1130512369127571492) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 7453340372176197894166) (lf 3260711) (lf 3260711))) (node (node (lf 17594132414484) (lf 8412634117704157593628) (lf 17594132414484) (lf 17594132414484)) (node (lf 21341134906) (lf 1080987063388209238) (lf 21341134906) (lf 21341134906)) (node (lf 7181492323) (lf 138001460822078) (lf 7181492323) (lf 7181492323)) (node (lf 123154362794008) (lf 828755801064947750) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 15369281699) (lf 9150611975841031946284) (lf 15369281699) (lf 15369281699)) (node (lf 56629748359235) (lf 1103478674856214536) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856929871) (lf 101164197412872) (lf 62129856929871) (lf 62129856929871)) (node (lf 102261695397895) (lf 130854232637544) (lf 102261695397895) (lf 102261695397895))))) (node (node (node (node (lf 286727) (lf 981894678989979720) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 109963242962996) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 1130491476795719692) (lf 4899528713) (lf 4899528713)) (node (lf 132507124990128) (lf 6272559594774731063308) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1400971) (lf 16643981323) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1080966172667363386) (lf 16040452267) (lf 16040452267)) (node (lf 7584096329) (lf 137999446966298) (lf 7584096329) (lf 7584096329)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 83418980840616371454885892) (lf 704536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855785096216887446) (lf 9150611993433217990732) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123159866671304) (lf 134701315325990) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211591) (lf 122058139484186) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 14630600794) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808365639) (lf 5460866824533992112136) (lf 61029808365639) (lf 61029808365639)) (node (lf 1035913685531148316) (lf 792726999885283370) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1597575) (lf 13690830859) (lf 1597575) (lf 1597575)) (node (lf 96768164659336) (lf 1080962874132316212) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979607107) (lf 137998105378828) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 972854491231764492) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 1008900880973791256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 123158187999296) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 1130493677161185312) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244303) (lf 1071957876316946452) (lf 3244303) (lf 3244303))) (node (node (lf 10256777027746147745798) (lf 15435874328) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 14227783764) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 134702523875376) (lf 1826911) (lf 1826911)) (node (lf 3277151) (lf 972878685319921696) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454609) (lf 7084387488397454164012) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 15301689444) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 7305586267904576503816) (lf 62129454243941) (lf 62129454243941)) (node (lf 1080958477897957420) (lf 101166881767472) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 10000343173) (lf 704523) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 12080463924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167988748) (lf 1130512368053829652) (lf 5167988748) (lf 5167988748)) (node (lf 8121147495) (lf 909828289194442764) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 1116994970222805016) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 1008916274136924232) (lf 1466531) (lf 1466531)) (node (lf 65427317907527) (lf 1130534359092019232) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293467) (lf 828753600967917590) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 8855247889082935050268) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685107357) (lf 1117009263874359380) (lf 12685107357) (lf 12685107357)) (node (lf 6510338137) (lf 134703731900490) (lf 6510338137) (lf 6510338137)) (node (lf 85771235328024) (lf 792723701350400036) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 15235063971) (lf 116559775957036) (lf 15235063971) (lf 15235063971)) (node (lf 15369674957) (lf 1130484879457419272) (lf 15369674957) (lf 15369674957)) (node (lf 60480320978986) (lf 7453232278088559411208) (lf 60480320978986) (lf 60480320978986)) (node (lf 1116991672963498036) (lf 972886383511928902) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 1368199) (lf 15301959780) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 8265096210403906191418) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 1130494776001740822) (lf 13893198023) (lf 13893198023)) (node (lf 136905573990584) (lf 7453160227091591118868) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5570256915) (lf 1035940071326973976) (lf 5570256915) (lf 5570256915)) (node (lf 9002857884217955877012) (lf 126457259802696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 137999715991588) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 7969903249436533407766) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 8486457122796149047324) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 1117018059967332438) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 1130525565549002822) (lf 15504007363) (lf 15504007363)) (node (lf 9329000472) (lf 855785095410728998) (lf 9329000472) (lf 9329000472))) (node (node (lf 11611185285) (lf 126455380754476) (lf 11611185285) (lf 11611185285)) (node (lf 56630151012419) (lf 1130507969201946632) (lf 56630151012419) (lf 56630151012419)) (node (lf 132507192058063) (lf 7969885227341442498568) (lf 132507192058063) (lf 132507192058063)) (node (lf 12483387450) (lf 909831585313407038) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 286739) (lf 109960223342664) (lf 286739) (lf 286739)) (node (lf 11879637157) (lf 954862082821095476) (lf 11879637157) (lf 11879637157)) (node (lf 5973286921) (lf 1130494775330652172) (lf 5973286921) (lf 5973286921)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 918820090991050776) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513271053890732108) (lf 138000520839194) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 3227913) (lf 828755799856988180) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626117) (lf 1026943867054456856) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974287171734) (lf 126457528238156) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1117015867454554312) (lf 1103478677137915946) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3342663) (lf 972888576092618778) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293657) (lf 126454307012636) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118368) (lf 1026943867457142880) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808136231) (lf 6493920521460625080328) (lf 61029808136231) (lf 61029808136231)) (node (lf 10470121500) (lf 101166479114282) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1335443) (lf 981901276328181844) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 119858847760436) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1130491477332590612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 7969714092754625363980) (lf 2056419) (lf 2056419))) (node (node (lf 148439304323078) (lf 1116987273641295896) (lf 148439304323078) (lf 148439304323078)) (node (lf 132503030833297) (lf 1116998268758081600) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704925204) (lf 1130496975696117792) (lf 5704925204) (lf 5704925204)) (node (lf 3195157) (lf 891794097059708948) (lf 3195157) (lf 3195157))) (node (node (lf 86871553228934) (lf 1117024657037197336) (lf 86871553228934) (lf 86871553228934)) (node (lf 32439015923739) (lf 8486511196778003169364) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756520526) (lf 1130512369932877872) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309929) (lf 8191264183819008819232) (lf 3309929) (lf 3309929))) (node (node (lf 8265006124671624773776) (lf 9150422824656682041388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13758963907) (lf 1117019159479009382) (lf 13758963907) (lf 13758963907)) (node (lf 62129454243913) (lf 891787497707880456) (lf 62129454243913) (lf 62129454243913)) (node (lf 864790093830291508) (lf 7969903263730184568880) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 11074117765) (lf 119856096428122) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 8043645209526441345082) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131049612) (lf 1130525562193559572) (lf 129756131049612) (lf 129756131049612)) (node (lf 2040055) (lf 1071957875780075532) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 12885426200) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 13422477384) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1130496975964553252) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 7453250300183650320406) (lf 3244321) (lf 3244321))) (node (node (lf 10404368996933625331722) (lf 8043618171436002656284) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12685058221) (lf 136353669906516) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179297) (lf 16443179112) (lf 123710025179297) (lf 123710025179297)) (node (lf 105562444922904) (lf 101166076461092) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 8338730055520019054755) (lf 11543429164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964864194) (lf 1103469878763061256) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 16175177933) (lf 7453250292487068925960) (lf 16175177933) (lf 16175177933)) (node (lf 900822189384204346) (lf 972888582535184458) (lf 900822189384204346) (lf 900822189384204346)))) (node (node (node (lf 9740205143286557491204) (lf 15436177510) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6936768500368374268044) (lf 8265123232001670463546) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1130500273559961622) (lf 16040714439) (lf 16040714439)) (node (lf 2056381) (lf 101165002080276) (lf 2056381) (lf 2056381))) (node (node (lf 12013723795) (lf 1008922871206674456) (lf 12013723795) (lf 12013723795)) (node (lf 12416606359) (lf 131954818023496) (lf 12416606359) (lf 12416606359)) (node (lf 66526426865689) (lf 1130500274633703462) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178801) (lf 8191327228716233981974) (lf 3178801) (lf 3178801))) (node (node (lf 87971467526284) (lf 116558702215196) (lf 87971467526284) (lf 87971467526284)) (node (lf 864796144299262110) (lf 15435874390) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6980149346) (lf 1130534361642156102) (lf 6980149346) (lf 6980149346)) (node (lf 136348770959384) (lf 999900283486847014) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 15369281669) (lf 131952938975276) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 1130514566271811592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080995317645164718) (lf 8191264170624869285896) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 981890277923356679) (lf 8191327255104513048646) (lf 981890277923356679) (lf 981890277923356679))))) (node (node (node (node (lf 1106053) (lf 112159246434380) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 8486457135990288580660) (lf 11879637129) (lf 11879637129)) (node (lf 13490512009) (lf 1130500272888872972) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 666609717644263436) (lf 811059) (lf 811059))) (node (node (lf 9887797121271134789642) (lf 1035913683047514136) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 167133284016172) (lf 9150503900445091135552) (lf 167133284016172) (lf 167133284016172)) (node (lf 5839167571) (lf 138001997414426) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 7453277320681902964756) (lf 3178765) (lf 3178765))) (node (node (lf 810733704834072708) (lf 15033171992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622837) (lf 131955086458956) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 1130512369530224682) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211601) (lf 122052770775066) (lf 3211601) (lf 3211601))) (node (node (lf 1297089473536073752) (lf 131951865233436) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1597507) (lf 15033253984) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 7969660047360073564168) (lf 135805726941351) (lf 135805726941351)) (node (lf 900814492802809900) (lf 7969903260431649685546) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (node (lf 10994736881380184383498) (lf 1026919678201331764) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 120410416439491) (lf 1130494775867523092) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 98961818288152) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 136352327729216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916693) (lf 138001058627616) (lf 14295916693) (lf 14295916693)) (node (lf 3227927) (lf 8781559987581718446100) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 7822194192156302082076) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150620029098) (lf 8486529211176512684116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195679) (lf 1103503966308384816) (lf 123710025195679) (lf 123710025195679)) (node (lf 3285391) (lf 999887085186564128) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 8265060173910305767468) (lf 2617548835) (lf 2617548835)) (node (lf 15369609411) (lf 136354877866086) (lf 15369609411) (lf 15369609411)) (node (lf 66527500738633) (lf 7305631303900850290696) (lf 66527500738633) (lf 66527500738633)) (node (lf 954862086377865268) (lf 8191327243009885143088) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 1351813) (lf 14630871130) (lf 1351813) (lf 1351813)) (node (lf 26391299260428) (lf 7822320309438543102010) (lf 26391299260428) (lf 26391299260428)) (node (lf 778319) (lf 1130534358286712852) (lf 778319) (lf 778319)) (node (lf 8121139304) (lf 909804097522712588) (lf 8121139304) (lf 8121139304))) (node (node (lf 11879456905) (lf 981894675969933336) (lf 11879456905) (lf 11879456905)) (node (lf 3557064724) (lf 123158724870216) (lf 3557064724) (lf 3557064724)) (node (lf 48934106603545) (lf 138001058660388) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227941) (lf 909828289865531414) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236565) (lf 900805693153017884) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 14630469718) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 1130512370872401982) (lf 123709958062240) (lf 123709958062240)) (node (lf 116557561364504) (lf 7969903257133114802212) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 10773132750418740527108) (lf 8855446056262632734764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964814980) (lf 1103473177297993736) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15906480301) (lf 891813890416492552) (lf 15906480301) (lf 15906480301)) (node (lf 981886982677020730) (lf 118759604682840) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 13490004101) (lf 868363) (lf 13490004101) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 9150566947541339553850) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510207053) (lf 1130512368188047382) (lf 6510207053) (lf 6510207053)) (node (lf 137455329968316) (lf 1071938082556821524) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 29138736029715) (lf 1080980466318344216) (lf 29138736029715) (lf 29138736029715)) (node (lf 16577405095) (lf 116561923440716) (lf 16577405095) (lf 16577405095)) (node (lf 66526426767385) (lf 1130507971215212582) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326257) (lf 972865486348091418) (lf 3326257) (lf 3326257))) (node (node (lf 846764701413179532) (lf 10469687324) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362584096) (lf 16643981398) (lf 4362584096) (lf 4362584096)) (node (lf 15369789605) (lf 1130534361910591562) (lf 15369789605) (lf 15369789605)) (node (lf 837755301926486044) (lf 7453376409769309945894) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927851487757353094) (lf 134699302060040) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1974385) (lf 972852293282758664) (lf 1974385) (lf 1974385)) (node (lf 105562445267008) (lf 8781623067663315697738) (lf 105562445267008) (lf 105562445267008)))))) (node (node (node (node (node (lf 155653) (lf 954873081494143048) (lf 155653) (lf 155653)) (node (lf 1324114368157466630) (lf 8265042163909842763828) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1646665) (lf 1130484879725854732) (lf 1646665) (lf 1646665)) (node (lf 62129789796400) (lf 5903624713299868942348) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 352267) (lf 16107266160) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1035930175990972474) (lf 16040468655) (lf 16040468655)) (node (lf 6510190665) (lf 137998776467478) (lf 6510190665) (lf 6510190665)) (node (lf 3227907) (lf 7969714097152671875092) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 126450683002904) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577454247) (lf 8486529206778466173004) (lf 16577454247) (lf 16577454247)) (node (lf 136903762026697) (lf 1103500667102363686) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309887) (lf 909823886718533658) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 9150593952646429409308) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 126458467762266) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 1130534363252768862) (lf 61029942616103) (lf 61029942616103)) (node (lf 85771235803164) (lf 8781559997477323096102) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1138823) (lf 112159515033676) (lf 1138823) (lf 1138823)) (node (lf 12416589961) (lf 1008905279020646452) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 1130514566540247052) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 765688905285713932) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 810742494416699416) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 981890278997311552) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 16845176858) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 972878684514615316) (lf 3326221) (lf 3326221))) (node (node (lf 954862087519248516) (lf 126450951569432) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184565) (lf 116555346788436) (lf 136902151184565) (lf 136902151184565)) (node (lf 137453853434058) (lf 134701583761450) (lf 137453853434058) (lf 137453853434058)) (node (lf 3227993) (lf 7453250305681208459296) (lf 3227993) (lf 3227993))) (node (node (lf 106113677893777) (lf 810742498040643628) (lf 106113677893777) (lf 106113677893777)) (node (lf 1728707) (lf 9150621013826612281444) (lf 1728707) (lf 1728707)) (node (lf 1108012517094375590) (lf 6272568599774962565128) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1035922481624170540) (lf 1071950177185366058) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 2483134469) (lf 131950724382806) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 9150620987438333214772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 138001058529300) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 7453277316283856453644) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 12080021528) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 8265096218100487585864) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1130525562998865952) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 7453205264187376533526) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 8412526031313100505116) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559227) (lf 8855473099850629562452) (lf 12953559227) (lf 12953559227)) (node (lf 123160269275294) (lf 138001461477438) (lf 123160269275294) (lf 123160269275294)) (node (lf 9059893259) (lf 765702103586127908) (lf 9059893259) (lf 9059893259))) (node (node (lf 11208532131) (lf 954857686116761644) (lf 11208532131) (lf 11208532131)) (node (lf 15369674953) (lf 1103458883646619656) (lf 15369674953) (lf 15369674953)) (node (lf 61030076801067) (lf 738665112659066888) (lf 61030076801067) (lf 61030076801067)) (node (lf 1035926879670681652) (lf 999903583229689918) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 581639) (lf 1080989264223535204) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 8265060181606887161914) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1103472078725873686) (lf 6375989319) (lf 6375989319)) (node (lf 136905708437688) (lf 6493929535256949604372) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812111379) (lf 1117002666804314136) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1035937872572366920) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106505241) (lf 1130514568150859812) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309863) (lf 7453376400973216923670) (lf 3309863) (lf 3309863))) (node (node (lf 17594132414476) (lf 8486421093999130017820) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953575611) (lf 1117015860944044118) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 1130534361105285182) (lf 15504023779) (lf 15504023779)) (node (lf 123154631229464) (lf 7453250308979743342630) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834058006599) (lf 1130500272620437512) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503521126143666995278) (lf 1071957875511640072) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 102263910383674) (lf 7453376422963449479230) (lf 102263910383674) (lf 102263910383674))))) (node (node (node (node (lf 155659) (lf 981894679258415176) (lf 155659) (lf 155659)) (node (lf 1892519) (lf 918833287144243252) (lf 1892519) (lf 1892519)) (node (lf 48933166964745) (lf 1103472078054785036) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507124990128) (lf 6493920523659648335884) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1663115) (lf 16644137080) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1116994970223198266) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473472877428808) (lf 137999715434522) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 3350935) (lf 738671709728833556) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 1035947767908483096) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974287270054) (lf 125358016593996) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136354476007636) (lf 137999850209318) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227975) (lf 12348882970) (lf 3227975) (lf 3227975))) (node (node (lf 35736342732825) (lf 125354795368476) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557105825) (lf 9150666044325327929434) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808365607) (lf 7305541231908302716936) (lf 61029808365607) (lf 61029808365607)) (node (lf 85771235967004) (lf 909828291207708714) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1204363) (lf 13691347020) (lf 1204363) (lf 1204363)) (node (lf 101166211170440) (lf 1116991671688151092) (lf 101166211170440) (lf 101166211170440)) (node (lf 99739700883462732043010058) (lf 1130534357749841932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 6272613637970259607564) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 1035922479140667416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686381) (lf 9150611986836148224064) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1103473178908606496) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 7453340371076686266388) (lf 3260687) (lf 3260687))) (node (node (lf 10256777027746147745798) (lf 131948912394264) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576115755) (lf 8265123246295321624660) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 138001058758704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 999900283084193824) (lf 3318163) (lf 3318163))) (node (node (lf 864779649745649808) (lf 7379535393577343860780) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235342531) (lf 9150666049822886068324) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 7453160220494521352200) (lf 66527500755045) (lf 66527500755045)) (node (lf 1116987274916986924) (lf 1071957878195994672) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 11074084997) (lf 1008926172627337306) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 9150666023434607001652) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 1103492969312894996) (lf 15906480331) (lf 15906480331)) (node (lf 8121147479) (lf 972878683977744396) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 12482723864) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 1026930672914841672) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 1103473179177041956) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326235) (lf 7453232285785140805654) (lf 3326235) (lf 3326235))) (node (node (lf 50031738724379) (lf 9150395794262824747036) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 14227947604) (lf 12953559221) (lf 12953559221)) (node (lf 6510338081) (lf 138002266783818) (lf 6510338081) (lf 6510338081)) (node (lf 94567328481304) (lf 909828290805055524) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 11476983971) (lf 1035922479141011500) (lf 11476983971) (lf 11476983971)) (node (lf 14295867525) (lf 1103464381204840456) (lf 14295867525) (lf 14295867525)) (node (lf 60480320782378) (lf 7969741112153366380552) (lf 60480320782378) (lf 60480320782378)) (node (lf 12080021515) (lf 999907981276201030) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 1630343) (lf 126450951569419) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 9150539925943575281722) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1103475377260806166) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 7969669061156398088212) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 1117004865827602456) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1080973869248757832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 1103512761596231716) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244331) (lf 8191264178321450680342) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638229) (lf 954848890023739420) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575583) (lf 15301640278) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 134703462809670) (lf 15504007331) (lf 15504007331)) (node (lf 131950455947288) (lf 891813892429758502) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 15369347237) (lf 1116987273641803820) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 1103490769484300296) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192058031) (lf 8191246156226359771144) (lf 132507192058031) (lf 132507192058031)) (node (lf 900825487919087680) (lf 8191327250706466537534) (lf 900825487919087680) (lf 900825487919087680))))) (node (node (node (node (lf 548883) (lf 1117002667811340360) (lf 548883) (lf 548883)) (node (lf 12416508069) (lf 8043735278220454035508) (lf 12416508069) (lf 12416508069)) (node (lf 7047028745) (lf 1103475376589717516) (lf 7047028745) (lf 7047028745)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 9887652997285959254020) (lf 85767678558232) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 1513271053890732104) (lf 16443179034) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 3260681) (lf 7453250299084138692628) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670533) (lf 1035951066443415576) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989973884518550) (lf 1117004865827848268) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 1130500274902138922) (lf 1794139) (lf 1794139)) (node (lf 3195211) (lf 999910174259494938) (lf 3195211) (lf 3195211))) (node (node (lf 1297071879269613592) (lf 1116978477548781596) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 869299194305052832) (lf 9150612004428334268512) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407143526599) (lf 828743704423596040) (lf 131407143526599) (lf 131407143526599)) (node (lf 810742500255236140) (lf 1071957877793341482) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1597587) (lf 1026937272601968724) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 9150593965840568942644) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 1103472078591655956) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056403) (lf 7453223273088327909388) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 11543085080) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 12885770304) (lf 12953460881) (lf 12953460881)) (node (lf 5906276372) (lf 1103478676466827296) (lf 5906276372) (lf 5906276372)) (node (lf 3227925) (lf 7969903248337021779988) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 16107044888) (lf 18143619768341) (lf 18143619768341)) (node (lf 32438948806682) (lf 8855446078252865290324) (lf 32438948806682) (lf 32438948806682)) (node (lf 1576312652513886286) (lf 1103492971191943216) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3342697) (lf 909815092638990368) (lf 3342697) (lf 3342697))) (node (node (lf 1008911880453079184) (lf 9150449846254446313516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295834819) (lf 15435907174) (lf 14295834819) (lf 14295834819)) (node (lf 66527500755017) (lf 909801896485797896) (lf 66527500755017) (lf 66527500755017)) (node (lf 900818890849321012) (lf 8191264192615101841456) (lf 900818890849321012) (lf 900818890849321012)))) (node (node (node (lf 1155205) (lf 1080983766665396314) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 864793390150582330) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 134700107366420) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 7453340366678639755276) (lf 2023655) (lf 2023655))) (node (node (lf 10805715085) (lf 918844280247222296) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 9150566955237920948296) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 1103478676735262756) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 828759098526138390) (lf 3277089) (lf 3277089))) (node (node (lf 10404369013426366930954) (lf 8043645193033766928412) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058205) (lf 1008926169741606998) (lf 12685058205) (lf 12685058205)) (node (lf 15101313240) (lf 16845832296) (lf 15101313240) (lf 15101313240)) (node (lf 109960223064088) (lf 1071957877390688292) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 954875284611940484) (lf 1130491476527284232) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 16175177901) (lf 765686710423339016) (lf 16175177901) (lf 16175177901)) (node (lf 918836587893719098) (lf 111063023288394) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 1188989884648439812) (lf 131948912394247) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488486564) (lf 8486484160886587736122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 134702523662358) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 909808493555564564) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 1026937269984591896) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 136352864600136) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769417) (lf 134702523793446) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211569) (lf 765699900402040858) (lf 3211569) (lf 3211569))) (node (node (lf 103364831715476) (lf 1026906483659030556) (lf 103364831715476) (lf 103364831715476)) (node (lf 1581121) (lf 868438) (lf 1581121) (lf 1581121)) (node (lf 57181383442468) (lf 1130525565817438282) (lf 57181383442468) (lf 57181383442468)) (node (lf 1138712) (lf 101166210678822) (lf 1138712) (lf 1138712))) (node (node (lf 99517413499013) (lf 136350985551916) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 1103500665089097736) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436039342) (lf 909801898499457032) (lf 131957436039342) (lf 131957436039342)) (node (lf 981890281211904064) (lf 972886378143219782) (lf 981890281211904064) (lf 981890281211904064))))) (node (node (node (node (lf 1138821) (lf 981896878281670732) (lf 1138821) (lf 1138821)) (node (lf 12416508041) (lf 8855392017465150701620) (lf 12416508041) (lf 12416508041)) (node (lf 119310502125705) (lf 134702523580428) (lf 119310502125705) (lf 119310502125705)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 85769020735512) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155863667154988) (lf 112163071557696) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 6107603027) (lf 134703730999322) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 792714905257377812) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 1035953265466703896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581241) (lf 136353133035596) (lf 1581241) (lf 1581241)) (node (lf 51683154083914) (lf 1103492970789290026) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244369) (lf 130849266532378) (lf 3244369) (lf 3244369))) (node (node (lf 10625756967207516209176) (lf 136349911810076) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5033746499) (lf 9150666047623862812768) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 666607518621007880) (lf 131407143297191) (lf 131407143297191)) (node (lf 954857688331354156) (lf 8191264189316566958122) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 872488965) (lf 14227767307) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 8855464075059188760628) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8043708269824413548682) (lf 1130496974890811412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 7453232280287582666764) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 1026919677798285336) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 918844280918343752) (lf 1466419) (lf 1466419)) (node (lf 14564368533) (lf 1130507970812559392) (lf 14564368533) (lf 14564368533)) (node (lf 3277079) (lf 972858890352525332) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 774704904928591900) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004373065261234) (lf 1026937270387376212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123160269373646) (lf 1130525564072607792) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309935) (lf 828753601907441700) (lf 3309935) (lf 3309935))) (node (node (lf 2885984291) (lf 9150503889449974857772) (lf 2885984291) (lf 2885984291)) (node (lf 15369674947) (lf 1117024657037197418) (lf 15369674947) (lf 15369674947)) (node (lf 66528037642313) (lf 7453205256490795139080) (lf 66528037642313) (lf 66528037642313)) (node (lf 981883684142137396) (lf 972874283515314224) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 1105927) (lf 123154631311456) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 8265042167208377647162) (lf 97318390292645) (lf 97318390292645)) (node (lf 909391) (lf 134700240945174) (lf 909391) (lf 909391)) (node (lf 8121139288) (lf 8781559983183671934988) (lf 8121139288) (lf 8121139288))) (node (node (lf 11879587985) (lf 1008916274136809496) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 8486529204579442917448) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 1103486373316771876) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 972878684648833046) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 8486403079600620503068) (lf 18143888236557) (lf 18143888236557)) (node (lf 174826644299834) (lf 1026943867054456918) (lf 174826644299834) (lf 174826644299834)) (node (lf 15101264032) (lf 1103492972131467326) (lf 15101264032) (lf 15101264032)) (node (lf 9060401176) (lf 8191264186018032074788) (lf 9060401176) (lf 9060401176))) (node (node (lf 10773348923200854310916) (lf 9150593961442522431532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276964864132) (lf 1130494775062216712) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 1080994217999302828) (lf 909828288926007304) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1008908580441292858) (lf 1071975470918910040) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 13490069641) (lf 1138794) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488437388) (lf 119859250413626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583948877) (lf 1103492969447112726) (lf 7583948877) (lf 7583948877)) (node (lf 3162371) (lf 6272613642368306118676) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 1117009263874179096) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577405079) (lf 13690912844) (lf 16577405079) (lf 16577405079)) (node (lf 103971162662587912732344344) (lf 1103490771497566246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162431) (lf 909817289648668698) (lf 3162431) (lf 3162431))) (node (node (lf 10805829783) (lf 8486484144393913319452) (lf 10805829783) (lf 10805829783)) (node (lf 35738289045536) (lf 8486511200076538052698) (lf 35738289045536) (lf 35738289045536)) (node (lf 15906676901) (lf 134704670769240) (lf 15906676901) (lf 15906676901)) (node (lf 864776899690758172) (lf 891803992664358950) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 1368103) (lf 7527172400960118521908) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 137997836943368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211049) (lf 8781623031379431981064) (lf 7584211049) (lf 7584211049)) (node (lf 1080969473014235200) (lf 999917871512141912) (lf 1080969473014235200) (lf 1080969473014235200)))))) (node (node (node (node (node (lf 286725) (lf 109960223178824) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 8486403092794760036404) (lf 1368227) (lf 1368227)) (node (lf 5973286983) (lf 1130485979237498892) (lf 5973286983) (lf 5973286983)) (node (lf 132507192107185) (lf 6051198665889813790732) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 614411) (lf 16643981319) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 8855473085556978401338) (lf 11745452199) (lf 11745452199)) (node (lf 7583932489) (lf 1130534358420930582) (lf 7583932489) (lf 7583932489)) (node (lf 3252619) (lf 8781370836397368541204) (lf 3252619) (lf 3252619))) (node (node (lf 83417800140907063963435012) (lf 131948912230424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577454231) (lf 1026932872340865100) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930377) (lf 1130522264866586662) (lf 136904298930377) (lf 136904298930377)) (node (lf 3350935) (lf 111063023042586) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 123155772080156) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389089) (lf 1080983764853407834) (lf 106115691389089) (lf 106115691389089)) (node (lf 65427989127207) (lf 134706147213416) (lf 65427989127207) (lf 65427989127207)) (node (lf 981870490002604060) (lf 7453277332776530870314) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1204359) (lf 1080976070084001868) (lf 1204359) (lf 1204359)) (node (lf 828759099600830600) (lf 1026919677798563892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 50032947060803) (lf 1130525561656688652) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007251) (lf 101164465209356) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 954857684640038936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686383) (lf 119859653066816) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 138004682096666) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 999900282278887444) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 1080990361923141656) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 1080980466318360660) (lf 16711622837) (lf 16711622837)) (node (lf 137453652033738) (lf 138000118644778) (lf 137453652033738) (lf 137453652033738)) (node (lf 3342681) (lf 7453277327278972731424) (lf 3342681) (lf 3342681))) (node (node (lf 123705863938193) (lf 9150395803058917769260) (lf 123705863938193) (lf 123705863938193)) (node (lf 1859779) (lf 126459138850916) (lf 1859779) (lf 1859779)) (node (lf 1108016365720617126) (lf 6493929528659879837704) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 94565113888779) (lf 909828291610361904) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 2483200005) (lf 704519) (lf 2483200005) (lf 2483200005)) (node (lf 837765199746654346) (lf 126455917625396) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679437) (lf 1130507970007253012) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 7969786150348663422988) (lf 2007221) (lf 2007221))) (node (node (lf 1433735) (lf 1035930175722176536) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 9150539933640156676168) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 134700912672800) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244315) (lf 7969714098252183502870) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233353) (lf 8486313007608072929308) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107381) (lf 9150621005030519259220) (lf 12685107381) (lf 12685107381)) (node (lf 122610177917086) (lf 134703463465030) (lf 122610177917086) (lf 122610177917086)) (node (lf 9060401163) (lf 7453277329477995986980) (lf 9060401163) (lf 9060401163))) (node (node (lf 11476967587) (lf 8855392013067104190508) (lf 11476967587) (lf 11476967587)) (node (lf 14295834757) (lf 1130480481410842632) (lf 14295834757) (lf 14295834757)) (node (lf 61030076604459) (lf 828753600028393480) (lf 61030076604459) (lf 61030076604459)) (node (lf 98965375500340) (lf 104465953521726) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 1122439) (lf 1117018061242564708) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 9150503897146556252218) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 1130493676490096662) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521802424) (lf 828744804740546580) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127763) (lf 13422362648) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 8855473093253559795784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882073) (lf 1130525563267301412) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326247) (lf 7969885235038023893014) (lf 3326247) (lf 3326247))) (node (node (lf 15944663597068) (lf 954848888681562140) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691405487) (lf 15033172054) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 1130514570432561222) (lf 15369789635) (lf 15369789635)) (node (lf 125353654517784) (lf 828759099599880230) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 125906229436579) (lf 8855473077860397006892) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 134702523547656) (lf 56630151028807) (lf 56630151028807)) (node (lf 1648379043718709326) (lf 7453340364479616499720) (lf 1648379043718709326) (lf 1648379043718709326)) (node (lf 1080966174479351866) (lf 7969903271426765963326) (lf 1080966174479351866) (lf 1080966174479351866))))) (node (node (node (node (lf 286731) (lf 1008916276754251848) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 9150503893848021368884) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 1130493675819008012) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175186096) (lf 828743704692031500) (lf 16175186096) (lf 16175186096))) (node (node (lf 1155085) (lf 774704900767711256) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 12483117114) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256589733960) (lf 137999849668634) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 1117012562409111576) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287270038) (lf 8855473095452583051340) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136354006204616) (lf 1103512761730449446) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260743) (lf 909831583300042778) (lf 3260743) (lf 3260743))) (node (node (lf 53328528777241) (lf 1035913683316555804) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288670369) (lf 131956025983066) (lf 106115288670369) (lf 106115288670369)) (node (lf 65428391780423) (lf 7453115184498247565320) (lf 65428391780423) (lf 65428391780423)) (node (lf 1080949681804935196) (lf 972878685991010346) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1335435) (lf 116557292945492) (lf 1335435) (lf 1335435)) (node (lf 101166882275464) (lf 12080300084) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291179273090748661770) (lf 1130485979774369812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 828750301761896460) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 94565113888792) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 9150620994035402981440) (lf 106114751766673) (lf 106114751766673)) (node (lf 5906276434) (lf 1130494776672829472) (lf 5906276434) (lf 5906276434)) (node (lf 3293455) (lf 855765300040679444) (lf 3293455) (lf 3293455))) (node (node (lf 1252047976952643590) (lf 136347495776280) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 34638576115739) (lf 119860995244116) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034767) (lf 1130507971886301232) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342687) (lf 101165808025632) (lf 3342687) (lf 3342687))) (node (node (lf 1008894837821505680) (lf 7527109346167288709164) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161633475) (lf 136354743648356) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 7969669054559328321544) (lf 57731273498697) (lf 57731273498697)) (node (lf 11543085063) (lf 7453340386469849055280) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1122437) (lf 1026940571136852058) (lf 1122437) (lf 1122437)) (node (lf 26941055131685) (lf 131953475846196) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 1130514567077117972) (lf 13758980237) (lf 13758980237)) (node (lf 7986798679) (lf 999900281742016524) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 105560230330392) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 1035937872303800392) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907479) (lf 1130494776941264932) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178785) (lf 7969741119849947774998) (lf 3178785) (lf 3178785))) (node (node (lf 50031738707987) (lf 98966515908636) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 9150666041026793046100) (lf 12953559213) (lf 12953559213)) (node (lf 6510288929) (lf 134704671424600) (lf 6510288929) (lf 6510288929)) (node (lf 98965375057944) (lf 972878685588357156) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 12013887651) (lf 94565114232876) (lf 12013887651) (lf 12013887651)) (node (lf 15369609349) (lf 1130485978969063432) (lf 15369609349) (lf 15369609349)) (node (lf 58830449360938) (lf 747672311913824264) (lf 58830449360938) (lf 58830449360938)) (node (lf 12080734260) (lf 108864000032838) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1122313) (lf 126453166194790) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 102261695627322) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1130496975025029142) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 8781325800401094754324) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 13690830872) (lf 12013707411) (lf 12013707411)) (node (lf 12819308723) (lf 13422641224) (lf 12819308723) (lf 12819308723)) (node (lf 66526426865737) (lf 1130534359360454692) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260715) (lf 909809595080851478) (lf 3260715) (lf 3260715))) (node (node (lf 103914654638221) (lf 8855392004271011168284) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 126450951569494) (lf 12819325103) (lf 12819325103)) (node (lf 1035953273856082082) (lf 138001997692998) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 131950724382744) (lf 909828290939273254) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 12148056197) (lf 11543593004) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 1130512367248523272) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957436235982) (lf 891787499989942280) (lf 131957436235982) (lf 131957436235982)) (node (lf 918839886428602432) (lf 1071961172301643838) (lf 918839886428602432) (lf 918839886428602432))))) (node (node (node (node (lf 548899) (lf 13422878792) (lf 548899) (lf 548899)) (node (lf 11208532105) (lf 8265096207105371308084) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745161) (lf 1130496974353940492) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 7969660049559096819724) (lf 974899) (lf 974899))) (node (node (lf 9887797112474035109892) (lf 1008892084880637976) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 62126769446957) (lf 109964048269376) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890715720) (lf 16845832218) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 3293449) (lf 765693307493105684) (lf 3293449) (lf 3293449))) (node (node (lf 117110136348821) (lf 1080987063388209176) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 13691076684) (lf 12953526453) (lf 12953526453)) (node (lf 52232909905947) (lf 138001058709546) (lf 52232909905947) (lf 52232909905947)) (node (lf 3342667) (lf 111057654333466) (lf 3342667) (lf 3342667))) (node (node (lf 1297089471455658008) (lf 10469851164) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 869299194036617376) (lf 125359358771296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526567) (lf 7305577260705321746440) (lf 131407143526567) (lf 131407143526567)) (node (lf 837764098019508268) (lf 7453340383171314171946) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1597603) (lf 116557561544788) (lf 1597603) (lf 1597603)) (node (lf 10994520700901422022666) (lf 123157382692916) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 120410416455883) (lf 1130493676355878932) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056371) (lf 7969732107153134878732) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 900818886352863256) (lf 1187975) (lf 1187975)) (node (lf 16174817457) (lf 9150666030031676768320) (lf 16174817457) (lf 16174817457)) (node (lf 14564368595) (lf 1130500274231050272) (lf 14564368595) (lf 14564368595)) (node (lf 3326229) (lf 8191264177221939052564) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 16643981336) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 9150593983432754987092) (lf 105016045559979) (lf 105016045559979)) (node (lf 1576312102422495310) (lf 1130514568956166192) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3162479) (lf 8781559994178788212768) (lf 3162479) (lf 3162479))) (node (node (lf 1008911880453062800) (lf 9150485875051465343020) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369576643) (lf 9150666050922397696102) (lf 15369576643) (lf 15369576643)) (node (lf 66528037642341) (lf 6493974564656153624584) (lf 66528037642341) (lf 66528037642341)) (node (lf 918833289358835764) (lf 909823888732012592) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 11074183301) (lf 1117012563684425818) (lf 11074183301) (lf 11074183301)) (node (lf 26391299309604) (lf 8855301948771138011194) (lf 26391299309604) (lf 26391299309604)) (node (lf 647243) (lf 137998642249748) (lf 647243) (lf 647243)) (node (lf 2039929) (lf 7969903243938975268876) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 954873077803057176) (lf 11879456909) (lf 11879456909)) (node (lf 3557179428) (lf 119860189937736) (lf 3557179428) (lf 3557179428)) (node (lf 48934106603593) (lf 1130500274499485732) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293473) (lf 7453277321781414592534) (lf 3293473) (lf 3293473))) (node (node (lf 10404369013426299748362) (lf 9150449837458353291292) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12684992669) (lf 119853881704534) (lf 12684992669) (lf 12684992669)) (node (lf 123709958062240) (lf 134706147819630) (lf 123709958062240) (lf 123709958062240)) (node (lf 109960491499544) (lf 7453340379872779288612) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 29140078338083) (lf 9150566939844758159404) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026932878649868420) (lf 1103472077786349576) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15906676941) (lf 7453277314084833198088) (lf 15906676941) (lf 15906676941)) (node (lf 954865384912748602) (lf 1071967774337515594) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 1188989885655097350) (lf 131950724382826) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8707655931444491223180) (lf 981886980462428218) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978770998051014) (lf 138001058545686) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007229) (lf 972858889278275604) (lf 2007229) (lf 2007229))) (node (node (lf 945853788350218387) (lf 1035944469373550616) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12819308695) (lf 954875278302806092) (lf 12819308695) (lf 12819308695)) (node (lf 53332287234073) (lf 138001058676774) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244337) (lf 101165807435802) (lf 3244337) (lf 3244337))) (node (node (lf 103364831715468) (lf 85769021210652) (lf 103364831715468) (lf 103364831715468)) (node (lf 35738356162593) (lf 1117024657037197398) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778798116) (lf 134703731245130) (lf 6778798116) (lf 6778798116)) (node (lf 774704907143184412) (lf 1071957877524906022) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 125906229502117) (lf 837768493851426868) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520195) (lf 1130522262853320712) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080995317645164718) (lf 8781559980984648679432) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1026926277485690944) (lf 8191327257303536304202) (lf 1026926277485690944) (lf 1026926277485690944))))) (node (node (node (node (lf 1204357) (lf 1008918476045942860) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 9150539922645040398388) (lf 12416589989) (lf 12416589989)) (node (lf 14564270217) (lf 138001058463756) (lf 14564270217) (lf 14564270217)) (node (lf 64877763379250) (lf 828744804203675660) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 112710479126669) (lf 1080949679992307736) (lf 112710479126669) (lf 112710479126669)) (node (lf 167133284139057) (lf 116561118134336) (lf 167133284139057) (lf 167133284139057)) (node (lf 6107619411) (lf 138002265882650) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 855785094202769428) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248530) (lf 1080989262411497496) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711688377) (lf 1008922871206690900) (lf 16711688377) (lf 16711688377)) (node (lf 51683154083866) (lf 1130514568553513002) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260753) (lf 7453223284083444187168) (lf 3260753) (lf 3260753))) (node (node (lf 106113677910173) (lf 7527082324569524437036) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644359235) (lf 131956428636256) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365720846534) (lf 675614712641273864) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 981879286095626284) (lf 909820590197129258) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1409359877) (lf 123154362794070) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 9150611980239078457396) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 1103478675661520916) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224480056518695862450) (lf 7453250294686092181516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302667) (lf 1035926877187244056) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 9150503904843137646664) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109332) (lf 1130512368859136032) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293463) (lf 909809593067192342) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 8855211860285916020764) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004373065261226) (lf 8855464092651374805076) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1008928926708908190) (lf 134701986414640) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3252619) (lf 7453232293481722200100) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 112161729380396) (lf 2886000675) (lf 2886000675)) (node (lf 14295867593) (lf 16107044970) (lf 14295867593) (lf 14295867593)) (node (lf 13282196226605860044872) (lf 7969714090555602108424) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1008905281637974068) (lf 8781623053369664536624) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 73735) (lf 1080987064931844192) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 8486403096093294919738) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 137998775828502) (lf 5302214727) (lf 5302214727)) (node (lf 8121024600) (lf 8191327223218675843084) (lf 8121024600) (lf 8121024600))) (node (node (lf 792721505079361672) (lf 1026930672914726936) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 103916265447573) (lf 8855464086054305038408) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 1130507971080994852) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 101165136936982) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 9150485866255372320796) (lf 15944730714125) (lf 15944730714125)) (node (lf 174826644299834) (lf 1035951066443415638) (lf 174826644299834) (lf 174826644299834)) (node (lf 6913040483) (lf 1130514569895690302) (lf 6913040483) (lf 6913040483)) (node (lf 9328836632) (lf 909817291662245924) (lf 9328836632) (lf 9328836632))) (node (node (lf 11611185315) (lf 123156845821996) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 1103475376321282056) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 972878683709308936) (lf 1957999) (lf 1957999)) (node (lf 1026922978950807610) (lf 122058139566174) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 900799099506311300) (lf 1117024657037197319) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 123157785346106) (lf 11879702699) (lf 11879702699)) (node (lf 6510207049) (lf 1130514567211335702) (lf 6510207049) (lf 6510207049)) (node (lf 3187075) (lf 6493974571253223391252) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 14227767320) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819259559) (lf 119860458373196) (lf 12819259559) (lf 12819259559)) (node (lf 103972048137830297584074776) (lf 1130512369261789222) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211583) (lf 101166210138138) (lf 3211583) (lf 3211583))) (node (node (lf 12819112095) (lf 9150566931048665137180) (lf 12819112095) (lf 12819112095)) (node (lf 4362469408) (lf 123159932829786) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820260004) (lf 1103512765085892696) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 900805696709787676) (lf 7969903258232626429990) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 161630826807302) (lf 7822320306140008218676) (lf 161630826807302) (lf 161630826807302)) (node (lf 1035937878814244998) (lf 1103512759717183496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856913457) (lf 999873891047030792) (lf 62129856913457) (lf 62129856913457)) (node (lf 12885426187) (lf 8781650096957661364312) (lf 12885426187) (lf 12885426187)))))))
set_option maxRecDepth 524288 in
private def p39241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd487c50fb899a04ba87cc08521ef43c4379867f0d4e43d663b8d5100c211a405950f18c020a6a865c2f51a2d42fe2ff8d26a1231cec364508d8ce619bc05c80d52121316e33781cd04951ebe84680a198b633bc68881bb00c642fc04480a10f5e19bc8658d430506097c694808521e20dcc1c281ff0dc21cfc86290f38d56034422a80b2a1e31ebc85f825f1a52021403181871b0a425c877c0b321db1aac875c6870dc242a2872c2830cde0aa41b950cb98b633bc68881bb0f5e19cc338829504ea329c04190bd0cde0a2485f8089049600a40508455212e03440c38d84a17b018c859d0b3016542de37081fe98b742fc3d782651a52021462d818703063614643909700c202cc35586870dc242348548d10a14f42f436e4c5ba17e1ebc8758c0100be429c66582651a52028433790b706e606b4146816b1a22316c854803f0dba19fc34780711ab204dc17b8c86a16f42dc853d0a721d63002853d0e5051a344485f87af04ca34a40df90cb214d43ae1118d58a1d31d0436e50e5831642fc3d782690ce619bc1b9831d073142fe87280bf217d439661687af055e435466580810ce619c4872827b217e061c0c18d85190e329c0ae90eb027643a2875c061212e433285fc7af055e0a0c33790bea1d3088460050bfa17e0dca873c7430d89439661687af055e4354665828301020934337866d04ba092c6778037008a329c0ae80950d3619fc36190e506e603340c38183088a36146438d7b01ce14640a950e58f5e42fc157c6730ce219bc13c827d01160a2487140a18f5e19cc338866f016a02e405d8373055e028413c827d21c7071c12540a18f5e19bc05c80bb06e60abc6a18375017a02d4126866d0142034c2208c011af6017c043909ca1c311b42a350df8e821c2286ec45900ca02cc35386ab0cfe1a1c38c870d091e14b41f850db8166436636290d78e861aa286ac17f0cde0a0c869c38906e51ebe3d78d58a1a31b3c0cb50b3a1661aba867c0b3213e1b3a84dd09b02ba022461650c58c6e18ac034806b06211ebe85d8d29218a432466587af1a860bdc17a8c871a2201840df821f044a07fc6778c010dba010409d867f0d1e01c2864c66f02fe0e1c1b947afa17634a43d7824f19de332c1118c0105ee0bd46538c871a22039c0df90c8a19b039c05986a70d521aac33f86830d0e1b3c36286bb032e054c296812aa18b02ec06090bb1a521ebc1418d43049e33bc1288c2d00a6029c1468d11037e0bdc64382231802432c665816b2189432e03181ff0dba19fc34790c90276001403850c980c604ec09481ff218f1af439d86e2a18b329c073806318b6088c6008137007e430e094807121831ae485ec7410d1d422e36886b38e861aca3d7c66d13b21ebc84550b799960e1c6ac508ba11619bc85d8d29217a0dcc14686370c56321c18890b7064227d480588b4a17b19b40c381831b0a321c65385191af6416c85e8d728f5f1ebc85fc3851ab11ebe1ba90bb1a521ebc042909d1a8542f626689d2a17719bc855c08b215542e60678546a16f42dc0738ca6a06f023481b50b780c219bc1b9828d025e344485ac6bf037e42ce0ff90b18d161b92857c5610b9142b637280b30d161aba855c289048d42a60df81fea14f422c64350a58532428e05990a18de6427e3a086a6a13b19b414c86f30cfe1a9c059845708b2425284dc15902b6057462d8c2d2133014405350978cda119423090959ae6416c6bd5093897a0482848c39906e52c3e0f88b0ea11f11c42a3508d85ea3562845c2f71ab1422633782910bf203341b950878ce2421615b8610a10716f432c5081831e154283fc64b0b6a196283ec14d02c541e63239078a0f7194c332c641063e199283cc2c105cd41de0c3837320eb033c2a246678ca6199a839c6410cc941c60c98550a0df072c01c506d83260dea28fc49f0a3d199e32083290ccd198e3208662a0d706a42ae50698cde0cf419f82cf0489419e01980350add41961448242a0c70a1c1225061803e00d41ea41c98392071c827505f867a413c04581c705120912131c1c704c6090a82ec4712051407622c86032039405e1d49016a0b7023423583a908892c3e3238323069a0b92584c0ed02352c165828b090b5616dc5884b09963216b45874b0596162c242d88b04a0b3411c2048deaa0af001c000820120ab0a6c829c6dd20a31d0437943418cde0d241a0504f8cde0d02826c471030a14fa37ec7410df9412e1a7867aa09302f406681aea08f10442038deea08b01b41fd504380ce036403f50418e1e40fe39d86bca07b0d1c16182e4a077030c0648038839707240e5863ea07301b423583faa06f11b4222503585c2046a819c0d9206305f40d6502f8c121844142902d88ea0342815c0f1095540a60c0853ea03b0024000840907e2407424846698ca219a2813c4570925409606c8067083e01fa811c2e1024906de076811c836306dc05c81b08cd7141c33550218c8219aa80fc66f151d4076384901b8e821c6280cc2850bed405e046846b087915065f9851917f114f62a080cd0a7940560fc81e70071404e1ab867aa0230d4433d500f88521472806c1cd0485173621485cca01719345b1c4e70cb92cd68058b3509b22d8a805c4df09d62c9a804c4a3094a00e2803c65d0c2e0b5a802c52d093e147212bc29704ad2c06243848b1601) (ReplayFast.packedGroup 6 0x346c233859310da45328c6c66d20b602343378373019a061c222803704964634678518f8cde19b463f8c6f011a0a241258373006e033422251778bca002c8bb518d9a36348c2c984cd16dd45de18e91268d0f19b46818d0d20b617fc67f8583176119fe3d7867f22ee118c0438686a31306fc031918184721bac34186df21511a1e0df90bc8cff46248c0917700c61ebc2318087231a42ec8c78cb301661aac34386e10cfe2f841118d2719a616140dd82008cff018c05986ab0d0e1b84353867f0d1e04ec03880071a4e1614100518f8f5e118c8bb91812312463485d911900c605fc86483870176033c0d68159010e19b464880b30d521a0c36281530a32151c691518da2ee018c3d78463010e43d4126918d1a4e17fc89e518d855e02248bb87af08c6021c8c5c66f231546268bb87af08c6021c2f290f5001619bc8c48c6f0116462e144824b037242f28c4c5c72309461e37590f90535461633886330c56182c2d08c85230717fc2c28bb0a303002c2f29126a2ff05640a9517d849e303a821c04b208545de005917719ed45e601f8070a2ef1ebc00590f506b645dc65783870ce2182c68685ff06f62ae28bbc7af001643d42f2917719e2171c635806108c6021c338860b1a1a17fc89e824f199e088c5ee813b125945de635806108c6021c337808b0512091c126913d0bfe34328a1c6370c56432418845e58016450c2f2516d9a06164c6b345e58bca002c8b6917722f2340a8bdc7430d3945e600587af0cda416c67f85831a1945de3d785e522da19b42c2917720b635e28bbc7af22eb164c2c28d6ea2e719b46478c9f0b2645c682d8c9aa2db179400587af22da323c2c28ca4a2db1ebc8b681830bca002c8ba85c722e234248b18cff0b1e162c2e39172a2eb1ebc8b685c70bca16442c69173a2e6146c30f8333203d45ce3368b8aa2e319b428c8b8aa2db060c88485e50f5e002c3368cf11922018c2c98d1b20b6458c68f8d2308c6146405986a90d561a0c34387150dc245b40ff516f8bc22e2a8b6c66d0b26346c82d8d1f08c619c400b84330bc218345c7515f80a6029a2f2c1830f5e002c336915f20b6458c2f2914319e2348c68f8469010e45ae031914ca28719bc0458289048e092c0ef91428bcb060c8af87af21ea002c2f25169810a018c0df913304721b7c8b2c7430dd5179630085e490eb06a41cc45e5a2c6459423185c70bca1ce434386e110ea34248b3c063226521d6338860b0cda21d45c391330a32323a8b2c08522c619b482d8d031aea018c89984692159458e2388c1ea2c319bc8958bb0a2bf19c4005862b0c6616a43d790f50c1a18045dc515d9a06456e82a9132a2b31a9c3a0869aa2af015405551558112012405351538cde2a228a8c6730092012c0bc4709807a1a2c03a82010d1e005c33f870907e5453e23184671acd443e389868d81661a34358468b8dba1b9433f868b0d1e1c44887514da15a080a8a5d1091a362f84233914981661a9c355867f0d0e1a3c386910fa21e01d28a3c73f0e1945161328246a2870bdc114514180c6019467f513f810a19bc22e860117622a1c11a913da1460a6a89dc67f0d4e02ca89cc201226f06e4125513585ee3542899c1bf040144c60b581aca25708d454351278c6e18ac18850f5a1ea02243d79121001633cc031866f224e032c649808301661aac34386e11a82161410081b9037e092c68a5127801633cc3d790f5225634540df9127224242f2897c687225b1aac059512b811219bc144824704ca0dcc18e8228a253164c1f951278106324a892c0630cde07fc85481b91a2a0a2412551238b0a350287ac00b21ea1eba890c66d08c6119c69b905b1a65447e068802d0265446e0768132a1ef171c1ce8519086543d667982af217634540df806303fe1b8434386ab1836020422e80b2983f19b42a3400b8f5e446c87a82af21760a3433790f702fe43241b983031a5a307c1ba845d001543de14686730cde0bd41cc83730606061c6968085183e094487b50f181661a9c33f86f321e1002e04282510015447682d8d6aa23743d415790bb219544660738c90a22f01c40028128853b0a740595105812a0a6434e90f98e861bd287ad0f9042a43e4146808918b61ebc8828187030605fc10b8c77221243d2886d10d0165445639f86baa2271aec39f86aaa1eb2fa40308cbb192e43d4888c13b01ce4436356903f02514416146908d21f2022462d806b0f5e19cc337837301a20dd41cc8303220a0934886429d8d5e0a7437cc68b0df144368868d2ca21f00241f9510da2121154005c66d05324294379800b00c2019433f8c6f18f61ba482d82392217171c63f5109810602146485105838a014c04486730c6e18d431180ab220e0b9c07b81fb077640ea87cc28d0112316c035866f21f20dcc1ba82f506064234068910518ee34b464b808308aa018485251059a5a441466d5107811205ac84c5105849e345a881c7410d7143e63398671051a022462d82750f5e02e40c3818302fe432c04290f918ce32346558ce708d24404866813b19b608745ec5101811205640ad80a700a230da87cc7af051a022462d90cb010a05fc0c1818721f232dc6398d3d08d243fc8808be4a19b01848665101843a34b287fc061008204ec87ec071213f02cc84f868ea1f31ebc146808918b6432c0c18187049e)) (q (ReplayFast.packedGroup 6 0x334a8f8c54d092944de06580bf0cde42a40ff91371965430e02f91170e5a1b940ff8013000e430a8f7d1371a45445e02f86970d7e445a8f6c469212d47ae661905b197d47a639d8702a3cf19b4230846518fe416c63d51e581ce02141988151237e478e88a86c6a1af006405990d70d01438e39686f099af19bc66b8d150116438a8f0c0ed23b9477e14285f8a3b7476c65351c7838e471a8eec069030a04ca8edc3311a5147662228d36a3ab020c8ea47138e0e1c4a8ebc0890cde097c12351d586ba054438291d38e5a1b2a8e8d1590165473e35480b2a1b30cc405990d902a1406e059849520361a9a8e6c2850c11472e68a83311a5d4726045919ea38f19bc045825d049147165438194a35318cc31591a8a3870cc40a84c4180be470a61bc03d007e30dc60291ab1881470e04a8073238327ac34f51bf81ce04a28dec28306e546ee0428236a37309fc125519f8cde467a8dbc05f032a04a48dad1150da546ce39d86eea3631c8c38386a4a35f1bc48d6c72d0d4546ae04480d704d2457a346c68d0e45467e0e682870495227644e80fd020625b244ec8f9020a2272867d0cf0331465639d86aca31312748c0c4f30961431635780b2a0a30afc16c4c5b888a357a5dac671232d2ec63008d6490f7092c68c46e98dd2414414c433590f62ed45d8919f0c6e18ac1048c8f061a0c6462d823305160cd46538c930ce219bc30690b78c022a2a19aca4b057e0cd2844d00b16e9316e0318c91221206fc8c0487b976a467c43d908918b627bc339867104ea085464b508d863a0e42844c6730ce2022c04482790f5121ee6478bb51926467c031887d210e1b9436e872d0e821abc379829b0bf6422443d80b2a11311542fa845d194d421e031866f215207fc89b8c90a0ab18dc315831497632ed48cf866f233217946499087191e018c5d88373211203342c085f5040617ec82a4bb1976a467c6499087191e018c0fe82af011217948cc86730cde0dd45d890c5211a0e640bf80d108de327c04391890532324437b824b0e7e06e485b4bb1991e018c8cc866d176203340c391951946416c64f808708c242925dad19f17692efe1c28c96976b46b48cc86230c6e18cc31586710cde27bc15682a9177e0dcc0c191ab176a0c428d6c6230c6e18cc315867113de0ab45df91ab061a2ed6109820d194a15fc5da85ab175546ae31186330ce2087c1908ca50afe2f042db8baaa35316842d284730be9469e109830ca34b351410a821919be093c69751a39abe118c6b251a18c022efa8cfc6230c6619c48d08c8d23460c648cf51a38ce6188c31b86330ce20b948cf51a1992e19c410f831d19262ad414b8611177d467e52581d90afe2eaa8cec2150629466e8838398a3330a4414185e4a20f0354883518f9922171c64f45418a822f420fed0bb03fa421c14a85e5052218dc31586710cde0c440c1837306ea463c23991978c2217d28cac6330c56464e2d285f8a31f450414c86f70e7e1b848c790a919ed463e8a08cf11a36080c2c48d26a10f0a542f28291231e083484385f0a23301846918d1b223243ea8c8c39d0031463e106908883fb42ec14a81fd0bca0a4417b8bb1019a061c2fc85f5221217ec106866d0c6618ac6358d090b4a018482d913d08c2340a8c5c46508c21a0a8adc0d322a9426605c80bf213130c68ad8c31180a056c6044c3182c20574618515b9866322c0af8c0a83fb462c85d829103fa018c319862b176203340c385f90bea17ec2d2910907be456c89e917708c2348a5d8c66f17610a762f885f90bf6115414e515b8522018c0df90bd08aa17e42fa85810bf6456a8c5c2950bc946161c380d90359460e11c917d8166435c37551798e821ba2675cceb22fa305a8bbc66d1a3e416c68d51618116462a8aec375053d449e0df8593040943d639f86e099d709541288cd2950f1b4c4f5c73f0d2521b603191788d0f19b423184670d07340c82d8cfe8cff01840599113025d179600587af0cda18cc31590f50bca19fc3418d0318d6416c2d48cff224e45dc678808508ce0184338860b1a1a17fc2c1916122791a0e2f2800b0c6e18ac18880630d0619fc2f287af21ea002c33886330c561a1c111860b0b4221b463f8bf31af217fc2c289270276330c86482891a3e45848ae486d83aa19bc336905b22ea21b44f581e90c022a1c52189f3857e0b5a436c66d20b645d48bb8bb90bfe454c11a8d268d0f1a0c33f90f500161ebc33986710c6618ac30585a10d0e339467591770bfe161413a8cd322c227aa343c671045619cc436868722ee09d44f985ff0bc2349c12789ea93e702344f9824f04aa305c0698049089e02aa8bbc08d0cde19b4144824b006e11140668bb1863a0dca343c1bb00c645b46bc8687040217fc82a486d80ce19b482d8d790d0e17fc4f982af01a6012420d807e8d0f093412790bb1a3d1a0e2f287af21ea002c341918518d51a0e00590f50cfe18ac3d7866d0c66463c82d85a90d0619c430586868d07002c31586330cda1ebc87a867f22ee17944368061231e416c2d48085037e42a436f86830dd608e4338860b156a460c14b8d6f0b262ec28c7c6710c6618ac681860b0b42460c6bc486d8f5e19bc8c7886d1a3e340c045828904960dcc0dc81871aea327c234918d810642f2436c0610f5e19b4319862b20b616a48c6828919e2) (q (ReplayFast.packedGroup 6 0x132430f5237a21219b419a9237196611740be818118de348c073867f099a2e2c28c9176a46f0cc480f51a588ce060488e5137a0b635d285fd1c9221219b49168cbd1932359468c8d6102fa31e4073923720ab44dc3368d5f20b6356c62dc4cd0cfd2ec63ff91c91a32442406680bf00be19b402081bd003208e41cd85c718b52ad63ff80cd019641542fa800b234a2ad41bb8bb0956b41543ff80cd019617d4005867303160e548d290bf2392442402f909d0ffe4724884805f214a178c55a50bf819a032c2fa8bb1052e2ad414b866f14b2033406585f50ffe47248ed8235217d4696339818b0ffe033406590550bea002c1ca924d234a2ae28dbc13b236d46968e48377234a3462926c7ff019a032c82a85f5001619cc0c5839515720ddc6b2845d0ffe4724884805f2279415633890550c15492e09d91bea29f453c6b9845f1af547be6b0818518f1462e0038074a0ab1ffc06680cb041a17e262fc37713570cc44d547ff98be05f48f78caf191e020c02f90551a12462c05986a70e821c6406680cb0ffe17d42fd8d0d248b153420a8494a3df033406587ff0bf2160482a805f248a328c04191ef019a032c2fc866d0c6618ac2d2905b08ae35d28f7c0b30d561cfc37080cb017e19bc856913323dd491606680cb0ffe17e42c080bf00be19b4337924508b649241258037037211148568087193d49268848c91248f06fc85652458106033406587ff0bf2160405f805f0c6618ac33785a507be49140dc81bf049645dc230914ca48b116c85650a181660ddc850829ea487102c24a522f866229ca89bc66d08c211946af905b1ab544a615682468fff317c0be818320aa032c05f805f0cde1ffc6888ca7199635946c29097010602cc35387410d1e1b648948d290496091c0dc81c7049a33bc02090ad00ea07742d78d88a253329c041805f212e02cc35487430dd61b1406680b9017e19b419881bf046e093484d815510f714648fa8d7a8fff317c0c190550cda1ffc6848d61194621ec69183312252118c233911da23a35d2894c87b1a4606fc6518083019a02fc02f866d01661aa43a186eb047a171c66bd1f51ae921ee6518083019a032c06280bf00be19b4337824b006e06e40e3844519ce35d40208463215a02cc2c085930d4e35ac3a092088fff317c0be81830ce619b489b839522521ffc919887b195e33ec681924319e521ee9178673030605f41ca80cb017e19b433781b9037621ec1258cd71966347c921c3770a322a9a917c4692403017c04190b28fff19cc62f818302fa0e5423480cb017e19bc6478c991916324c648837704961ffc0dc9200a25319cc62f818302fa44dc1ca8469010a44a46478c991916324c0df8377240144de23480cd017e19b489b8335191e48bc8fa918ea45f033406580c5017e017c337824b23ae00dc0dc8c09010200f405990ad0d4e16042c9874119364826347922ea26f11a462f817d00be020c05986ab0e7e1b849049137195d4826234805f010602cc89492330d5a1cec39586a70e821a6c06580bf0cde48fc28c8d1f048e475c1269209184948fe2a68534898f132c263861ea473017c8935129817e03343368c5f030605f4234805f010602cc356873b0e0648e4222839b20b61aac39f870d247e32bc65f840b225148fe82a8c5f02fa156405f866d019a060c234805f010602cc356873b0e0648e4220844720b61a9c3a087190cde48fc19892418a9a29fa91fcd5b0a9a102c24752398cda48ac91b8d5ea4570cc41b150b58cda19bc85a8cbca3cf171c53b50b599860cc42e3851914ed317e82a90b5019602fc02f866f18be31ac64080832456479c91c8c6f049600dc91f8c87215a033406285810b26100c63d523fa16a317c82a8c81019a032c63591e72456020c02f923ca47342d482a8c8123ce31ac9158c5f01060334065805f2472321c91ec5f924771604856d0ad040148e685a90551902317c336923318fe48de28c92358b8e2e2a919c0cd017e48c633691f4a0ab06140c39054a457032c05f866f037206fc1258c6ea3d719b4231846723d5450e06680cb0bf217d42c085fb2286080a900c05f01661a9c35587410e7e1bcc370829f0402178455a5143a0a60a7a85ad201024e032c915922d216a32648a18c8aa45b06040c38cbca16b032c0939201245648b431b862b216a0c52917c3fd080a01d2912c5851ac542d69129201024e032c8a1805f01ce42d46618461010642b489b50b5819a032c05f866d0cde416c2228cbf006e1334125812f216a32ca916cd6122863312915c1270c6e18ac1ad8314a35b02548d686e4a45306fc1989227849a08da912d201024e032c31b862b195e450c18a5223874212f41ea503580ae40d2910c24d2131483602f920ca43f0cc41ae521d93d61bda90dc0e70106484c0a8487b819602fc33781b9037e21ea90cc405019a03142058d5b242f0e841fd521580be01da909c66d0d8a1d0c3689211832e483e2a4853ca40304ec093805f2406323c04191bf0d7a1cec3569201016548360208070a41300f490452018c6e18ac8c59200a41716042fc520982ba0252903cd29238e33ba902c5f91a85480e09d90c2a40334240c38314a3ff0334065845f08c635ac6c291fd8b3a17e28fdc5c71ae9462e336918aa3f30ddc14f51f7819a02fc3368ce523eb0e8c22251f3a1fe) (ReplayFast.packedGroup 6 0x1a9c3a086cf195614ac0c3922d20ab47bc09d921099571aac39f86bb18ce1ffc02f818905ea32ec9258c67019a02fc3368c810a3247d463f4c679862116466b87ff2392442402f8127030647bc68c8d6501661aa43a18715246643dc6af41499862335c3ff91c9221219b40a681491762062c0be817f246e31e468c8d65099a2d5c2e3905497632ec40c38bb103061ffc17a84592392442402f80b30d561cfc35d8cbb18ee49bc2668d5097630564618845919ae21ec3ff91c92212017c6b28cbd02b605740598c4718421aa48d590990e86337c12686810dd62ec2618c45910f61ffc8e4910900be02cc35486ab0d5a1d0c39f873b0d8a1bac386872b186630c40be8181244243ec91f81511956004c07280e7046e30bc1268213220e319c1298c06a47f06040be87ff2392033405f805f0cda0cc492b8c6f1a46347c20584cd088a0e6c1f852218cda19bc53e833118de348c2668536a1f705643ff91c92212116402f8cd7016630cc618818102fa1aa43a186eb0d8a21ec0a68cab244248fc10990fb24c647de12691f6a4c702e405f8c62a1f719bc93190fb180d48fe337808f02be498c87d8c2ea4431ffc8e4910910f6116466b805f016630cc618817d030232ac35487430dd6033405f866d0ce2084c910805924da47dc126909923ea114a8fbc7ff2392442411b823b037a33bc2e391f6a44300f420587ff23924424888c4592203017c0598cd38d4e1d043478074995719bc63790fb1a4530ce66b80cd017e19b48fa925e98631ffc8e4910908b2017c05986ad0e761cac355873f0d7630c46598c3324b230de91f8d22986330c43ff91c92212116402f80b30d521d0c37586c510f60cc40a88013046e09349334c338ffe4724884845900be02cc355873f0d761a9c3a08719019a02fc3368cb30816496469185190a9a347c2478447088130c63ff91c92212116402f80b30d521d0c37586c5017202fc0ac8c33186e30c461e833102ae004c11b824d18c701540534c3d9966056c61e4c3798661ffc8e4910908b2017c05986a90e861bac3628c370662055c0098237049a102c8804c3782b21ffc8e4910908b2017c05986a70e821c64347887b017202fc659840b02ba305c8d580510152334c2238041091e063c0394c3382b21ffc8e4910908b2017c05986a90e861bac43d8295029a49a46558c33000e010461b8cd3181e488411b4c338ffe4724884845900be02cc35387410d1e49ac2ac818524ea44446318c33081604dc039511182b644446175275a4d615640c285490ffe4724884845900be02cc35487430dd6053443d92691956056435387410e3202e405f805924e24444605840b015249ce223848ea2231ffc8e4910908b2017c88880b2a4d719b429e926aa4e331bc6038c672132489e0de9226a4df017c09d812a995705746598cab037a094c11b526b90f60534934815906b60624935815b24de19bc9208c52a4df21ec3ff86730c4618dc076805902360864172526d819a02e405f866d088202a46128519184d49ae3ff91c919ae0d6c06680bf0cda332c6598cc523ea42d2934c2130ffd132e265861ea4cf44042078d5584323552880c7ff2392442422c805f01661aa43a186c50d4e1d04347887b0172084c03a8005007a01040a88cab2202303a932c05f007601d2931cc8118a6309c073815f02a149862668c7ea4bf1ffc8e4925d866a463c653525b8b8e10ca92cc7ff2392324402f925893031ffc8e48cb31922017c3398c1702ee05744c08d2324b306149258c6e930319b428c8980a4af05f40c08c6f1a46133428c8536a43704ec90d4cd788b2033406585f50bf617e42c087ff2392442405f805f0cda335c20580b30d1a1aac248873f088e1c3422083f3073a35e266bc0cd019617e42c087ff239202fc02f866d081e495c66b925907ea0fcc266839b073a111463f817d19854966884910e99af017c06687ff2392442406585f90b02103c34685f50bf6335a92bc05f019a1ffc8e49109019617e42c0840f0d1a17d42fd925719af12542a4910f00be19b41f9839d0a7a335a92bc05f019a1ffc8e491090196103c34685f524ab17ec8f852538d6202ca928c54d203548de9168d6102fe3312902c2f51aa1476617a8c76a29327ac38e487b8ffe0334065805f10f6324c8a48d2f02fe060c0c3800b196e31cc69e85f923fa04ec07385811a8234cc2078465099a04ac82083f4a29321ec06680cb0ce2452489091971a8545263ff91c910f634546498331019a032c336866f229234cc82d8d3723fa350c8d2c5c7151d10ae1988015002e055c215823ca2931ffc8e4910910f6017c05986ab0e7e1c3406680bf0cda3504207914907e60e6c1ce91d8a293033406585810b06481287dc4cd14e121ee06680cb0ce2465c43d50bf881e425e02f9148956b118c8d2487b8ffe47240058ab52212033405f805f0cda42fc87d8ca71996476c0be8181190e3614073909701661aa43a186c510f6055a87dc05f0ffe2ad400591c9217e033405f866d246e43ec2e391a524a247d464f4cd7819a02fc3368cd6a34b19b48f584692349494619887ff23924424927c05f249b02cc356873b0e060d8a87dd1091966324422e817d030202cc6378d230d521aac35680e70e861cfc39d86c50d761cac2e190fb22ed170e07385190b86055c29b832f099e)))) (q (q (ReplayFast.packedGroup 6 0x23453fc46f23e926066af82f71a991ffe28c80830cde0cc43ff8b570116467c145824b037221ec466c66f01160a2c12580370cda11bc222487b80be359c681847308b648f23ffc331085f119428c80830cda10bc1fdc05f0cde347c045828b07f510be046846f08821114223839b0106102c86e43fb8496102c0e38ce5031302cc0208cd2829336142668c8680ef1ffc06680cb0cda052403b8c9b20b647f492f407782921ffc8e49109019a032c02f818900ee05f40bf8181195602cc35486ad0e861cec36286eb0e2a1cac21791fd0cda10bc82d887b07f630c40738157066248d46af43fb990e0fec6b2487b8cda34648bb8c6f1a4634a42e18b8a885f31ec68d8d5b07f7039c198815680ef06243ff91c92212017c336866f07f6061c0c2807710f629fc82d842f119a1b143a186a9186e02ca466c15302aa039c1988c78885f1ffc0a491c92212017c2178c07016521ee03b83fb030e06240a4866d0cde0564466887b1302416c61bccd72345260622e8d7290f7056446680770ffe05241fd8187030a062443d91c9221202e402f866d01661a9c35487410e861a3c36286eb0e2a319c4c0905b1862039c0ab8331197a357c90c813b24b600240394c3198f231fc215925a9303356c1988980919b01dc3ff814907f606148e4842f119901de06580cd0ffe05241fd8187030a47248fe8d1b14fe356c198807687f730c43ff8149195606248e4910900be02cc61b82f503061ebc6258c47197619b482d87ff2392442402f80b30d521d0c38a86a70e821a3c0c48c7702760fec92d8d4c87f70334062805f073600241fd840500e5312e0a48d48988f1ffc8e48d16986f1ab439d872b0d521d0c38a86eb0d8a44243368c4702aa054c00a8c370662356c6b2905b24b6357a61bc6ad0e761cac61b8cb2988f02e405f866d02b2312c6338d551ab632f482d815b02ba357c6238c210b8e0144218844701513556336866f19af0cc453e4c679996359484d8331049a055c0098236989719b46598d230a6a063c4884c318ffe052465591c92212017c3468c30831305243ff91c92212017c0c4817f03022ec45ab8cab01661ab439d8703245530be1988ab58cde46921afcc810a3231fa0c4c1490ffe0334065866d0312061c0c2835f185e312c53f905b23fa468c1988c6724362ad2633cc8708c631fa53fc185030e05243ff91c9221232fc63d8a7f0276484a625d1c91a3647f42174c2f86be06240c2818702921ffc8e49109019a032c02f866d01661aa43a186c50dd629fc82d91fd180e30bc0a8801301ce08f48858c86985f06241af8c070d4e1d0436781870a5619b419890551979301e355873f0d761ffc8e49259196529fe63d8d1b1ab6039c8e1435f831206140a6835f00ee29fa55acab5199529fe0a4845d08ae30ca217d17708c634a203bc14910f61ffc8e49109019a032c02f91fd1ade32fc63d8d1b082a04ec4c086ed0e7e01da1afc189030a0d7c0a68159029221ec3ff91c9221202e405f805f0cda02cc35486ab0e861cfc36286eb0e2a1aec466898120b629fc665922d198610ac2e3842f0476111c049824d015a302a53fc14d02b2061443d87ff2392442402f815b02ba492c6178c07235649c24c0c159197e056c0ae8c4b184646ac84c922719c523363ff91c92212017c05986ab0e7e1aec0a4887b22ee32cc6378981235647ca1afc159029221ec3ff91c92212033406591fd197e31ec0ae8c23235643fc671418982921ffc8e4910900be32ac1af80b30d561cfc35d81891902492c662418983121ffc8e4814906be32ac884866d0a3229fc82d8cc3119a31fa53fc1490ffe47248848cbf18f6233609d90cc83131ffc8e49109029232ac02f8b5706be062446687af01661aa43a186eb0cda05640a68a7f18ce35aa53fc14d02b21ffc8e4910910f60524655805f16ae0d7c46680b30d561cfc35d86a90e861bac336851914fe416c661815b02ba313c61291ab23ee426253fc14b029a19bc65f8c7b24de14b42ac8a7e919b1ffc0c482f50292033406591fd1a9101de349807686bf1ffc0a48cab23922d5c884805f0cda060c5d883310166233435386a90e821d0c38c86c50dd630c40a88005002608dc11e824d06be35ac6c2905b23f50d7e3ff91c92212017c05986af0e5a1cf4356873b0e061a9c3a0868f029221ec05c80cb0c4618cc338866f0a3230cc1af83750576084c6aa85fb00ea15fc2f485af150532ae06680cb0cda32ac8f68d6b23fe44da655d1fd08b635aa466c1590ffe47240a48b5703062ec4198910900be19b405986a70d521ab43a087430e761c643758703186223346b58d8518cf331482d815b02ba35d46298c270b8e4264126823a919b2ec4198866d0a3230cc1af88cd197e416c85a48cd8cde06344664c338cda4252618c1490ffe033406585f523fa17ec6b58cbf248a35ba5d8c66d1ab6358482d85191abd2d5e8bb85191a450526619866d16ae05243378a7d16ae05246338c31176232ac0c3922d243631e2655c4590ffe4724884805f01662d5c6554bb196ae052c5d84b5798ce30c466b87ff239219b40c5817f246e34646b2923318f213346af85c70a322d5a0a4c14908b21ffc8e4910900be43dc0598c6718621ffc8e491090d521d0c362815301ce476463c50f7829211643ff91c92212017c0598c310cda) (q (ReplayFast.packedGroup 6 0x1d0439f872d0e321c3439e858f001634bc5d885e78c022d5c2f3458f885e47b4041832f0b1a132c6b2899b00be02cc355873f0e1a1a9c3a087190b1e19b482d866f151e32fc5abc08d00be19b42058a710bc243ea538c40b011a017c33690f68b1f020c28b814d06660a0402f80b30d4e1d04367866d20b601dc5ab8a710b17163c2c5861ea1f71254248852d088e0fc41cd84429acb020c1988d64a1ef35bc1fa839b0a5a43769398442a19b180c6c44d65a3da493a538c40b212d132e2c68a71011a19b42654a71865e10bc538866d0b1a416c6b290cd23da020c4cd805f01661aac39f86e1224e179467d50cd8bca356a6b2c42f23da020c1978a711336017c05986a70e821c64315866d0b1a416c31985a90cde35945448a8f0bc2433465fcd5b21aa32fc2ac9240a19b102c2c991f119f643546574d658106017c059814d1aca425285fcd5b06e60e146a44d658d4e1d0436780771aca2d5e6ad8b5721aa153465f509580ee19bc67d909506e53596355873f0dc248e25abc66f1ab60dcc86a8375033232fa538c42f0b1a0cbc1988a710cde2a3c315866d20b618cc2d48a890bc22a4c338860894e33444315866d20b618cc2d4866d20b635cc3378a890b2316246c4432f885e01dc337832f0b2247245ab8d19051a0dcc005830306ea43546378cb301ce13348db814d14e116462c6808d0cda132c2c8842f065e266c6b2858ca12b0e1467b4d658cda0234337824b006e110c2238247049a416c8f6808300be02cc35387410d36426c227909493371ebc6b24591865e19b42c6905b085e47b4041805f1a3244bc35d911918de0bdc68b432f8b1a0234336832f0997033c8fa432f8b1a10bc26591c916ae145c8e48d29065e0e7e336905b0ce218242c8432fa39247b4041805f01661aac39f870d1a520cbc1cf87eb8b06349a265c42f0c5619b42c6905b0c6616a404691ed0106017c338866f01661a9c3a0869b0fd6132c123824b049a00dc2218447133605345478a890bc22a4c30691d7212a426e01e80989337111c126805f01661a9c3a0869b0c5618cc2d48671013642548eb80a50c1a266c4cb85e1132542566098c2320ab102c603c593212d132e21791ed0106017c05986ab0e7e1c34315866d0b1a416c31985a90a2e19bc5ab8cf10b262a24197839f80be102c6b783f5073e132a3f5c08d010619b43378d29048e092c1268037038e110c6778447089e010404c8c2c8e07160c6bc45918cde2a3c319862b152617842cf8a888b1b10bc28c851723da020c02f87eb01661ab439d87030b1a347c91591991abd16368f6808300be02cc357872d0e7a03046bd86710cde0a248cf827f1abe340c3068d370c022a4c2f4832f0b22163430f47eb8a3210bc6bd91ed010601dc02f8c07188e347c05986ab0e7e1aec3708c7b00d61fac6af800b060643541af924b19851fae6bd86710cde0cc43f580d120aa03743068d370c022a4a82ac66f0ab249046614c7b98f6340a623c05f0cde022c8cf824b1a0600a401b81b9038e339405980410d4e42b43a08581241245b2603c519085e47b4041805f08ee0f7c6038d1f01661aac39f86e1188e2ec463d8d0319a70bd46a64c7b80be42a2623c5191af619c419886090cde2a4c2fe8d78980f030c217851923da020c02f866f233e092c68181b9216510be3368c07085d1ffe4f586ec885f10bc6ba808300be115c3ff828f0516311c68447ff885e1ffc6698d230bf216042178d7508ae020c02f8c7b19ce35ac8fe92471a11339e22b805f073a339a6b7c05f19cf102c1f94cd38bea01dc338866f0116091c125802901a20acc30847ff885e1ffc6ba4c4b8e8216043798c4b0be132ae1c28d5098f735d422b808300be443a3ffc42f08e635ac205839d017a030c22b87ff0106017c0c48d2301661a9c35486ab0e821d0c39f87190dd61c341f985810be217ec24884470852112411d8c27049a455a0c4c05f0cde092c0e3818919cd21ee2328589217d10be43d828f019e030428c80830cda10bc8fa8c7a99031c642484c7b80be340c633c45b21dd10be43d828b0a3210ba618c54d0fb92606338861090f719b4603887b18ce14643ff808300be0d7c073845b01661a9c35486ab0e821d0c39f868f0e321b14375870d0dc2054463d80c3017a11cc6b3840b1862260411b4c5f84a2317a633c7ff0cda21ec60385190106017c22d80b30d4e1aac3a0873f0e321c343708c6718f717d42fc85fb0b0231e46b391fd2266340a63cc45b00be102c24a852d07e9319e041851900be116c05986a90e861bac36286a70e821a3c0348077018602f42398d67081630c411b898102a2318e07081329863017c8c5498182b2093463186710cde114c612809314d121ee28c808310f62334217c42f22ed21ee3378d1f08b6022c8cf824b07f606e443d47ff829a053c4c087ff18ce0a446188d6098cf320403b866f186235841b98375236e33148648d50989717ec14f47ff8ffe29fe046866d14fd1ffe3ff85191302053c0a680770cde0d7c6af829106e60dd48db8cc3219235324c0c14f130230c489a8d60986f020c22b8c37188f43bc6914c3788ae020c8b04c31810619bc1988d230116467c14588cd049634246ba81b9038e339c020805f08ae42b405985810d5217e43a184730d0246446b549818ffe14643368981180f) (ReplayFast.packedGroup 6 0x1cfc38c86c50e1a0fec6b785810be217ec24a8549187b02f431b862b036a0e3c1864ab588b2020c02f80b308de03242058459029601dc02f86a90d561d0c39f86c50e1a0fec1f88d6f0b162ad42c48d09099a31aa55acd83099a3212534c0c90b1704cc06780c3010619bc01980e101da092c0ab8153066230f21fdc14b010600541ce815706620fea095c0b3222604aa2a1c671065f0a448cb414b865e19b403b814b0a8d0cce336814f811a11120a5c543065e11c423a814b1ab6179403b80cf0cde150c1978471217e052e2a1832f08ea266c23686710296053c30683330016357c69785c723410cce19784750ce2053c30685431336052c236847108aa020c02f86330c5616a42c583330165162e02f8d3722da44fa199c6ab0e7e1c3435387410e32102c3368ce70b2633cc29e860119c5053e2a1832f08da29a40a78cd31abd053e0a78543065e11d44cd8ab50295053e534832f08da033c2a180770cde05340a783331abe0dcc86a830306ea330c8db8c7e866711540418543065e11d44cd814b00be02cc355873f0e1a0ccc28d858b19cd29a62a1832f08ea266c0a58455019e020c02f80b30d561cfc37091272129052e19784750a86052c53491c900163462534c32f08ea052c2058543133611b42388455019e030c337869d048e093436cc08300be1b648788d368d3b017c0378cf10b26452a0a5c543029647248658d188297150c1978475133611b423884550106017c319862b0b521a748a98a6902963594678910f232129a6338808f0892114c5345153a2da454a534c66f14d11a762a1832f08aa033c04180770cde05348d2869d0296359468c8373070a345a0a5c543065e11d44cd846d08aa052c60b51a58a860cbc23a899b08da11540a58d1e8d3b00f422480970d3a1d0c38d8c0ea32701ac14080d09a0f18cc3158d06a1c31a3c3a086dd2151150e336832f00ee43842a1518b811a48c22a1c32f00ee19b42a184550a8d455e14791fc999f0ddc52a47eb8c6618ac14285f922c616922a1c7eb065e01dc336854322ae30bc66751578a860cbc03b866d0e06151a85cc05f247510be041842e8e0711c423a8d728a871fac2a18c2f0816020c02f80b30d561cfc38686a70e821a3c84987031add424e02f800900e9338e2a484948a870cbc338854319c6424c6bd8475211f0a3c8cb4ce38fd6020c02f80b30d561cfc3708ce31a0644cc2c48d788a87020c02f80b30d4e1d0438c832f00ee19b48478281212635ec23a85f50a8617ec2a49242a1271fac041805f01661aa43a186eb0d4e1d0438c868f06620cbc03b866d0cde102c60784470852112493287e50476151c12680bd08ea02ac616508f87be0cbc319862b19c635ec23a8d07850a464a671c7eb0106017c05986a90e861bac35387410e320cc419780770cda303c214823d0a8e06fc23a8d10981f19b4205920f091d1fae19787eb0cda01dc87047eb865e01dc87d918b22ae0cbc041807700be19b405986ab0e7e1c3460791c91a3e1fac8d24c3b80ee307a3f5d1c90fd6339a607d157065e470c6078c3a999f423c6b34c3b865e020c61d80770cda423c67f4c3b80be02cc03b866d2172022c337824b03721aac39f86e100be07fa607c08300be02cc355873f0dc20f7c36c8d0322da080a36cc08300be02cc03b866d073a303c85c808b0d521d0c34086a70e821b64347808300be19bc123824b049a008401981b9038e333c020801903b601d407282d3081a30ec8498d06981f022c02f80770cda19bc2c98547019e092c265c1b92159052e045808300be02cc19780770cde09fc8e38d65048e092c12681b90296458c6b386a90e861a0435387410d36020c02f8ce318460104265414b8106017c05986a90e861a0435387410d36303c0208ce51a06304c1ce814a99cb017c8854c0f8d521d0c34086a70e821a6c041805f19ca303c1ce803d0297052c04a51c38106017c05986ab0e7e1c3403b866d1a3e33c48c891a5a11e346a8c8c59319cd455e19790fb00ee455c8c5d163229d455e694808300ee017c33680b30d4e1d043479145211e35ca8a2c40b011601dc02f866d0cde01d401e80410a8e30b467780cf228944e6355873f0dc234a4045919f1a22017c9039137837607fa89ac45908ae359a897c6710516465a87fc05f0cde33fc68d808b051644e287dc66d00ee163287bc66d0b1b11d42a3442f81ce19fa197c66d085e0cbc2c6905b1ad643ec87f8d611b0a43dc233808300be06fc885c593215943fe19890fe952719c433786010c1a2a4a87fc39f1b0943ee217832f1b0a19b42c6905b1ad6119c04680831a46467c684859321f619b482d90971ad543ee336905b081635aa542c5931509359613f91d68b1b0cbc6ba858d1aca358287bd2051a113596217832f0bca32ae03b866f050632ac1b9458d885e0cbc6c2858d239230bc6914cbf847a004c0a8458d885e0cbc6c284630106017c05986a90e861bac684858d1a46171c19881bf047916361978d09085e3614231808300be02cc2c68d3d0b1f163c2ff8d828b1f022c05986ab0e7e1b84337913d049a09240dc81fe8b1b022c35487430d021a9c3a0869b065e020c02f866f04fe475c123824b184e09340dc803d0997426c04a84270297052c00c432f865e10bc2c684cb1aca266c8f6808300be02cc35386ab0d5e))) (q (ReplayFast.packedGroup 6 0x1c3435487430d8a339c6b783fb1abd052603b814908aa116460f885a829306240a48077183e2df2603c00700e106260c481490cde0a0c03b8373070a2df48b18d4896fb301c86a855916fa32aa603c077050619bc1b9838521aa32ea5bec14b0cda16462a68b7e831306240a487af0cde0a0c03b8373070a33dc041905483130524239866f050601dc1b983851a920524337828300ee0dcc1c28cf708ea0524337828300ee0dcc1c28d510292020c205805f01661a9c35587410e7e1c6438686e1031235bc00b82048313435414185810b1217c492a8cc8829305240c48455187506260c48cfb029201dc33685470296020c238847508da356c4cd8d5f0b260e7467385910e071c2c3a187148313052403b818908aa116422e84570fd630ca0c4c14900ee19b40c48546888b022c13f80d08883023422043ed86621f6a0c4c1490296020c02f847108ea11b405986a70d521d043a187190e2a062467f8d031a220e745be8c0e8313020c02f80b30d521d0c38a86eb0d4e1d0434d846d08e2033c061814b0cde111420587031ace0624218842d0b8e00241f644458106017c05986a90e861c5437586a70e821a3c31584750c6611c42d4846d0192052c2228d6703122166849842c888b020c02f80b30d521d0c362814b00ee19b433784450662055c53a80e101ce164c0998c86888b020c02f80b3180e44e20a4c14b0106017c3368149088a216c42c8cfb1ab601b482d8d5f1856266c05986a70d521d043a1868f0e2a16441cd80172126101461e4c2b850a17e42c08d6318471054671485b8cda116c22b911c90b311140a4814b010601dc02f866d0cde30ac05986ad0e761cac42c806d1846342453e885b0a6a0cc42a68cf1195e09fc06e80d0984719b482d808300be02cc0a5866f1846311c66b86ad0e761cac35487430e2a052c0418cd2988f1014036808300be0e6c00b8c3da4760ff2611c66d029619bc6118cd70cda416c03686ad0e761cac35487430e2a052c04180772272321429a8ad70a9630f413f8c47056610b42448b8e987b106469048598cda18cc315866f1ae616a45c28a7d171621642f08331171e346c13f82b29857052c03b866d0cde341c14285f50bf201b482d85fb0b020acc61e8c2b19ae33c2615c14b010601dc02f866d0cde02cc35487430e2a338c20a8d791a4e10b4224833118561f6c672c0d701a1338e02f80b30d4e1d043478075000e42b261ec08300be005461e8d091a1a105467180b2856719bc045824705660342671c14b010601dc35386a90e821d0c38c86c5092a47c40a98549195e0564635c0dd035d30f600b808300be42b2222c1490296020c02f866d0186033c22a84451ab6416c2398d5f133602cc35386a90e821d0c34d87150b22002461e92351a3130f63378d65048e308412684490131164692d842d1a3211246b28c20888b11540a4814b0106017c336866f088a02cc35486ad0e861cec38a872b0b22416c6358c3d19ae334e3368671190a14d4242842d15fe45dc6b28452990b35d4691842d1aca11246134c3d8292017c0a5844508aa020c059859100ee1ab439d872b187a31ac20286ab0e7e1b84064839b002e0ffc2c08200987b115468485350a92153461e8cae98d719b40a58671184631ac5c58ad707f22e142f08609171d31ae35487430e2a1b1422a80bd0186052c0418c33227210b4198844708920554616815900aa02a2611c6a70e821a3c8494ab5871e06b22c8c0cf0186052c33686330c5619bc6b985a914fa2e2c5c283310bc2346c8948b8e888b115406780c3010619bc23784731ace33fc05986a70d521d043a1869b0d8a1bac38a8189085a002421583ed9a3635941238c23049a02620c4c0bd0186020c22384491846359402a8d1b245202aa0a4c14b0cda18cc31583df0292341c2d4818919f6162c4cd418987be0524683840b08b2052c041807700be19b405986ab0d5a1cfc39d870d0e56062455a80dd07da0234222802b006a034413f813324410fb6355873f0e1a1aa43a187150c560f7c31985a908b2052c04183ed1ade16448b68593085a2df692d844919e2359460945918d561cfc3868459029618ac1ef86330b520fb46b785911a210fb633683ed17092ad602f845908160f7c68386ab0e7e1c340c486a90e861c5436286a70e821c64347862b0c6616a40a5866d16fa2ad40468441088a111c1cd849122de35ba55ac559081611641ef814b01062ad46b7916d0b2610cc6848caf0bc247c25bec559029619b43378d85199644e42a6922e956b052c041805f0cda002400a839d07da01cc0a98cc3031e2df20c4c3df07e20fd41cd839d066645b46bd414987be052c33686330c56052467d8189133616a42c5c5931709062622c808300be11bc6af910f19ce16246b14149881611641ef808300ee017c55a847701661a9c35487410e861c643628c850292062406480c30cda04cc61e80350a9243720c4c0c9029601dc2c541498106017c05986ad0e761cac06780c3029619bc91081490312092c26681b919ca31aa642c6ab0e7e1c3435487430d8a1a9c3a087190d1e02f4061840b08b2052c041807700be19b41f883f50736002400a844300e6055c0a984470662056424791390a92063c2c981af195d2ad622c808300be02cc55a846f019e102c22c80770d4e1aa435587410e86) (q (ReplayFast.packedGroup 6 0x340c6118d78981f17ec00583350852409c24884151b0615346644b87850a1a0c2fa85fb0bf2160453c80850016017c22c8c3b01661a9c35587410e7e1c643868c79194529e60058a792392324253ed0df0d1d29e614280770d06341c2fc85f500da0f7c2c082b322ee33c46938859810e115c611468388de11cc360869d08aa0a1434146c18016326a34ec00b193d1a0e00583350852170e043840b00be162c05985810d4e17c43a085fb1901162e02f8087221e339a2a1c37714a510c60ac81ac885744846a1432f88aa44ba0c4c5ff171d052e1248149849a44f2050c5a11709002e005845908ba115c42d90fb1865002e0a480a10bca052433880a10c1a052c0c48c4b01420cbc8e4808300be052c00581490ce218340c4858b01661aa43a187150dd61b1435387410d1e19b4337842a865f02840c481490ce218340a5866d0d820284041805f01661a9c3a0868f0296002c0a486710c1a0624197806d086234442a18075080a485a2a1c007240110c60c481490ce20284306800b029610c48e485430b1719b44cd8d5b1a32180482d869c8a87020c02f80b30d5a1cec39586a90e861c5437586c50d4e1d0434791c9017a052433880a10c1a002c0a580770cda19bc2a18471190e170c21545438cda19bc6b98d1b0c020cc453c44318cda052c00580a1029219c43068189065e416c06780c30106017c33784311336357c3008b87227a171c1268433848e3462218c14b01420524338860d019e030c3378431049606e49008c4b1a2110c6041805f01661aa43a187150dd61b1435387410d1e052433880a10c1a002c0a5866d0cde312c215cc331a52476c2158c2b14f2121c216432f989635ca0c4c1490ce20284306800b029619b46998d4314fa416c69b832f187634f40c4808300be02cc357872d0e7a1ab439d872b0d521d0c38a86a70e821a3c0a585350bd2122c2448858865f0524045919f19e6052c041805f0cda19bc067824b037242b40c4cb8b0bc22e3a050c00b029202840c488cd05ea32120c4c1490a86020c02f847319fe458405990ed1a3502860058149029619b433780a1239223342398c0e8143002c05081890292052c041805f0cda0cbc6ad8cfb20b644bc6af8d19016606fc35490b90e8617e42f786c50e2a030405d85fb227a0934128824f1842337c02980ab014e111c0ac8431046a0552197c1490ce21844041805f0016028405986a90e861c5436286a70e821a3c0c4814b0cda19bc2f7832f066230ac0ab8a79002a004c24390b9085a1a0a197c00b014206242fa828b18de105469341898106017c33780c3019e11cc67f80b30d561cfc37081890b0217c42fd913d049a091c8548d1a831333fc02f913321fd02860a480830ce234cc239912f22ae345467981bf217218442f7400b8292052c33686330c5619c41ef81890c1a0cbc00580a10b52312c2c58cf2865f062419791c902960524623432f829206240a5808300be02cc338860d08161a9c35587410e7e1a3c370832f0866312e30086d88867017c6258d10865f0f7c31586330b5219b4679858b1a85062621981490ce20cbc0a4843303122336338908e8313102c041805f031202cc35386a90d561d043a1873f0d1e1b143708c2b066242a467d41898866102c041805f016631bc466828b24160622637c08300be02cc355873f0dc21a9c3a0868f19e2312e03a800703fd1a766af85c7170d10ce0a581490d3a4724219800b188f19c43068a7d0816020c02f866d01661a9c35487410e861a3c3628c4718560cc4360899a9857052c041805f185529f6336866f239629f2623c6710c1a19b468a8d290d8318045c7443388de11d434e91c9019e102c03b805f0cde32ec1b9837505ea0c0c360840b0292020c02f80b30d561cfc38686bb188e312c6a8843324c1312e69e84cd18e51b061ef8d231a3e31bc1ce9119099a1b0438983f08db319b45c7469d8292312c2f28c4b0d3a102c119814b0db2355467d46d98106017c05986a90e861b1435387410d1e052c67180750b2600144cd91db02ad1a7633886730292033c061866f0816312c34e82470496071c13e824d006e0f7c041805f01661a9c3a0868f18f611dc36c914498f719b422784428d3b0f7c34e8d28989711d40a4808300be32ec63d8d09016643b46254c7b99a601dc067866f19760dcc1ba846f08160524041805f01661aac39f870d0dc2343463d84338106017c05986ab0e7e1c3435487430e2a052c1ce8ce70866160414e82351879343602f8d37073a0fc469684cd05ee31ca669ccbb0292020c625c0cf018619bc205807706e60dd46258247049a017c05986ab0e7e1b8485280c3224a33ca625c05f1a2a33c40598ce318961a9a65dc46f019e0524041805f0ce202cc0c48cab8b022df630885f0829305245be845508b2117422b8c3322ae462c6b34c878cda19bc6b58d231b0a416c19891e71ae931de224881c96fb05245be90d505ea0c0c041805f01661aac39f86bb18ee46fc09d8cba990b11cc6a44c7fa36a066a623c3f1002a0e740978c7e987b19b43378a7c8b87472403580830cda19bc53e8b8b0a6a0cc42a4854d22ee170c6598c6f026606bc070917e9857055c0028074981f356c66b8d1a87f715342ac83fa96fb2df40a491c91a2e35140a58d5496fb08640a443fb8cda2dfa0c4c6ab0e7e) (ReplayFast.packedGroup 6 0x306c6138519136233ac111885b8c6e18ac186482d8cda19bc22489af14c6094428c8d3c8fd719cc33882790cda18dc3158d15182e348c28c8449137233ac111830c8567052c15586730cda0e54159858d06bf034c03180830e120cc40df87150d521d0c36286eb046e09348aa870d02b205540a880e706bd1c5622b80b28e1b034c033867322aa446c0ba47098ab219b468a8cb31a461b061bb85190a9a2a8a159c67302960e54336867108a605dc2c686730ce209e4336866f0ab21b0419882b30a32254c5318a7314a626c4049819118151b062ac8d15182e32cc691844906ee153454c42ab8106002c5ee8be117ca018c22b8331037e02cc35487430d8a1bac11b824d04a2093c5e38bd90112014c155910701aa2f2c05380e502b20542155c3310cda1634155468382fa0c520a5c6370c56052c18a458b80c647920a5c14b030a05f43418559001619b42a08bf90b222f52159c66f184e33140ae844912a10aae2ac800b0cda19bc2a08bf917aa1534539414b8296002c2c5414b81060acc337814b011609fc123824d1aca471c341800b17e6002c600846317ba018c15545e7893e403a159c00b0bce052c15984730d810ace337808b04fe092c01482b30be91b06041814b011609fc3378247049a35948e39141226a1a0c0058bf30557002c5ec8bc7008a11248e88098829718dc315831502960aac92e45c5854a03421f6c2a701a10aae0a582ab0d06002c33686330c5619bc5ee8beb17e6300419885c714ee15048b185a9150a2fba0a5c2ab00d2002c142814b01ba171468380d122c61a0c5e8800b0cda19bc2a083ed17d5171600585c50bcf1a0c5e845c588ea002c2f385c50d062fe22f3c00b0d062fca2e2c14b055644242e287430dbe1a0c2f3469d8b4a17c2341c6370c56089418645e788e6450400590a917b9171628c847308ea115406180dd0e2a179c2e28d5b073a10b42238449184201240559025055215540da45e78a32002c336866f19ae2faa0a5c28500d2002c33885e7066a327c5e88c8b01b6052c68380d122c602243f585591946114c214854d103d179e14282ab2212052c68385f922c616042f38d091aea018c0df84572159179e8b1855907be0a14034800b0cde179c2a08bb10a32036c1988cc3186203422f3d1630ab20a14034800b0cda30f41988beb197a036c2a6884d01a1171619885c38a3230f2155c00b17c2089468b414b88e6450423a8455221202cc155814a8b172f441128c9685571154239914101661aac39f86e101860a141559087191d0aae31b862b05560c321cfc39f046d0aae22a8473228202cc355873f0dc21aa43a186c508ea002c1558331073e08940ff8bdc873f004c0df81571a061464684432da35217c2155c00b044a2faa0a5c6a90e861b1468c8d1f1922348c28c8a6880ef11d4683400b801601dc0a58a7f0bc9002e0a582ab05ea002c64b42ab8016327c64784570016327c043814b00be02cc8b086ab21d6324203bc14b001601dc3378283177e0dca14ec4751199052e155814b053a4724196866d20b6002c1cf8c9a8a6f1804248439f8016017c8848ca708ce02cc35386ab0d5e1d0439f872d0e321c3439e918b0016329c2338c930ce211b43068ca30bce312a196c46f11990a76336814b20b6002c64d814b14fe108c005805f194e323c8b984672492462c0058ca708ce108c8b9832d191d052e14e8537053a0aac0058ca7073e324c64f8c8f010e118c045800b066a017c33780b30d561cfc370914d03fe17840dc814a8a6f47241cf44779a6e34542e38d42865b022c02f866f019e092c0dc820108161a2a14ec2ab053a2334155829d001601dc3368c9f191e151c005912f1922021c02f8c6719450a76155800b08ea11cc22a80bd019e030c03b805f1926327c6518c9b010e170c2c5840b0166111c22485810d4e30242f8874100aa02ac2fd8719049a12548f8829d0a92322c1ba81b48557002c64c86830cda0cb415591c9098e0e7a155c00b0cda11dc8b884770d060cb400580770cde326c1cf806d011609fc12382ab01a111de196866d08ee131e04691f488ef1a0c1ef914f0016329c6478c9f0b26162a1cfc00b24b90cb6196868308aa033c061800b066a017c336866f1936329c82d918f193e471c6b28247010e3234604824d01660104224915901310cb6341845500160cd402f8ca708ee47248848c91231e17142368ca301661a9c35586ad0e821cfc39d87190e1a1cac5ab839f0a6e0cb426344778016329c20583df08aa0cd433686330c5616a464785930d3a463c236847717091a76005805f1aca1c2460444778016329c647859307be18ac31985a908aa017c23b8ca310e202cc35386ab0e821cfc38c870d14e11a0e34e8683001601dc3f5882d0d82341c53c916310b51b0614286c10be929e6142869d0bea17e42c0800b00ee017c683806d05664924647482d850a17d41ef86c11a0d1fae336867101120234604845318ee327a360c0770572464a34ec69d08e61b0234ec46f0d3a002c22a80bd01860a142e1858b088e11242c08c090be2015415680aa8d071a0c0058b870fd6455c64d47eb8d06002c19a866d0ce2341c82d87eb0112327c229842910591fae33686831a0e416c0368b87050a17d42fc858114f2021403b805f0fd6034442d80dd01661a9c3a08719181e))))) (q (q (q (ReplayFast.packedGroup 6 0x468c4cd8cfb00c6020c6b18585229906266a28d2f19f6018c0058beb0cde062423a822319be06ec15585fb183e02fc06585f90b02080436e87410de60a6c126824f08650aae23a866d05550e7e23a866d0bf60aae2fa80cb0a8d062665e8d610a320fea050c0830296002c1558189014206041cf8bf31a0634dc6bd806308ba180405986a70e821bcc38c85430b1f036403381ad036a45442a4858e8a87457469b439f82960aac0c480a103020e7c2c8854308c619c430680830016170c5ee806701b218040d681b522a2152403f8405092a1c8c38386b111061c522e1c14b0556062405086710c1a0e7c0c085910a8618cc31585a10c02458c8ba8bb88b23020c6a18d1100c6115c05986a70e821c640058c0101b2019c0d681b51b1245442a486030b1f01fc20284948a8719c430686330c5633cc2d08d410b0a17f45dc442b801619bc5f083310b8e42da159c4710b510286155814b014235ec69b8d030c6618ac338858e814310ac0c482ab0296164405082b31a1218cc31586710c1616842a18d82856718cc315867105651646041800b0c6e18ac6008d111b0a019c031851910b6088c18a8cef02fa40cc0dd815903fe1b9439686cb18c6054a2c7c60b0b4235e42a1c5ff0a6b16145dc442b82960e7e339908c8567182c2d082b286bf095485242b38cda146436c8b8b052717845c240a19a7a14646a18cf30cda18cc3159123014108de12789b083130aac0a586730c6e18ac1ca82370312340c69b8cc300c60ddc15989531ae9062611b86370c56254c339814b072a0aac1af818919e632dc2158d3d00c60a4a1afc67302960e54155839f066214d41af8ccb216a33121afc37706bd14d6336866f14a6295428c85c71b090d7e3378477085634f43f18292846f19cc0a583950556020c33682371a0634dc661806306ee1fac1598d750a8e115429a42b39986020c336866f23da02cc5538a590d4e05343a086cf0a9a066211bc67302960e5415580830cda08dc159818906be32bc665854700c647ac045866f019e091c12690f086bf0ddc1af8d110ce218342a1435f86ee020c336835f08c6151c29ac063011619bc0678247049a42921afc377010619b42a38063011619bc0678247049a42720c4c67302960e54155866d06be06241bb85351a221a1c68485190fe60a4a0c4c66d0ce2332c66285190c16062466445358a6a018c2318673072a0a4c23180630106163a29ac063010636148f680b310b61aac39f86e1044607fc0dd8cee86bf002c3368bd50a820ddc55342b38ce60e54041866d19e632dc2158d4300c60a4c69e82b30a8d0cbe03182008567018c045866f019e11c41258d330372442a149c0830cda14645538911032614d405991950e5508de339814b072a0aac041867105260cbc159835f00ce08dc04480d301a211c430691410b220cc438a86a90e861bac2e181bf185e34422e1c66f047a171c6658377219a295a2c8cd2919660ddc2a1c601157108de0a582ab0ce60e5419786710cde09e40bb8543105a052c1558673072a0cbc0bb8543037e018c04182370e861aa438a42378662020c3758c2f046e094461645439966305c1bb815d12b10d7e005866f18022f845ea85c70662333a159c14b0ce60e541cf854305660d7c2e1432f8cde11dc8e58a8e8557052c33986710cde0aac045828b048e092c01481c704fa0cbc06a8591065e18dc31586828b23034423986330c5619c4308869c865f0aac337828b0116091c126814b010616446818d371986018c1bb832f214916460a582ab051616440668bb48b2319c4339808b051619bc123824b038e09f40dc8029049a020c005832f0b2211d406880d30e122f922c8c673072a020c33685910e12034c06884730ab245044aa8caf0d8234224aac0830e2a1aac39f86e10ce232ac100470980162f745ea806306ee42922c8c66d196e34f428c85590b210aae15580cd01961c242fa4953830a0c52416ccaf18be304a384c14b13010e7e339814b072a1c22155c14b0106002c1558bf31a06347c03181bf06621fac4a9839f08ea20b21cfc3311a06018c0418d75073e1d0c354895188b602ca1cfc00b17e6036404186c50dd60e7c1269155220e05644a88c4e92a7347c69b800b17e619cc338866f04f2309412882370dd61d0c35480b308a611644d78d6708f2106c4d647eb9a3e0cc469b8673072a330c1bb866f14b11ab611182748b1b1ab405945438ce619c4337827902ee150c198858d0fd614646628c5f184d1fae336866f14a626c41bb825118151636336866f196e306c69e815d0a32254a2a1c66d1a2a305c6598d2302ba0ddc28c89548567002c336866f17c22f945ea85410662150a155c14b05560acc67883310b1a1fac23a882d19e633c433986710cde09e42298c13089209444d747eb99e2170e19885c31a1116361598cf10662052c67986730cda19bc1ca8caf06ee294c28c858d1a110ace0a582ab056643dc3f5482d8092036403386330c5619c403f841b0c2216942f747eb80c61fac4168331037e170c22b80d9010602cc35487430d8a1bac11b824d22aa441c0ac8c5312a303940a8482d8092022406c8067010619cc3388d151a461184059885b0d4e088c3a0807f04ea1c6420280ab1a4e111c30184908fd719cc338827908a61fac198882d0ce619c413c866d0cde) (ReplayFast.packedGroup 6 0x6fc04282231dfa093c3f9823890b73ca40ad8ea2905b0ddc14c47f38dd61d0c37a829905360ddc3018f348fd708e437586f10e861cb437a86a3053202541ba84308dcb09441278e348d070214198868302a11ab606c903322aa02a41a785db0d5a0e42370c37706621b847b746c5810a1b54368873b0e861bbc3628cbe8dc302141118f3f037a093c374823c8dbb43e437546c981b20214680815902de0544364873b0dde08f411d81bd049a3cfc055822305ce0f040fd46cb849e088c7ab46bf9eae088c7e046bd837e088c7ab8feb049e08e437587430dea1faa357cf4104463e32059c0630376095402281ff0dca1b7439687410d5e1a8c37980b3013211f414d46a99eca3c047668e3d010a0cc403080e704a208ec37586f10e861cb435486f50d9605440ac815d1e46036414c8375035a06044a88f80846f019c06980490d72018c3708f031da6020c35e807f0d7e3c9409e8f8d1f36088c20e8f9f1e823e640dd8459046d1afe7c680e70106018c3f18f9f0dca1b7439687410d5e1afc36586f3016604bc22a87f302b205ac0a98e950a2a14c409c8f9d1f36154c81447f381a6455412687eb8c060a6a35ec6d90d7a1cec3718f8d0fc7018c11191371e811b8638b81bf010a018c85486e10e7e1bb411c824f0e573bf41118f068e2f06fc38ac085066208f4386c6ed0e131cfc37087008e0b1624772470180c642a236cc063237d1ae67808ecd01ce3d9419880850d7205640a886c90e761bbc11e81bd1e7e1b0e1118f6e8d73034c8aa86bb049a1bac3a186f50536180c7c1469381ce1a3c34987410e7e1ae4369926f200a065a360c037006a07ec1e581228d0f020c34346bb810a022411e823b037a09348af8f3e8d63039c02f8331010a1ac40ab815102b20d8c7c086c102763c8c06a86ba8d83017c19891bf0d721d04347805f010a445c39686f1180e08f235dc13f0d563dfa1b1c6bb025e1afc29a83628d7714c492646b180be021436386c90e7e1cec35d86ef237e08ec09d8137049a3c8c8838e908d5706042a981ae8d4f154c0d843eb87360fac2c084551f62100e03684028d3b06042a3468782ae1a0e2a0823c8b8716cc7cf4591830215122c7d0490a8915068d986c88a6b1cb4382420580c6487c10290a88527474c37242058dc21cfc380407781420a0c31b862b0cde0814188818306e601dc15490ba80ef14d4050820521aa19cc149817700ee0cd43368b8b203e05344cb4293814218ac31b831121aa0a4c050818321c90a4e05081830e1901de050862b0c6e0814188818321aa19cc33686330ce205dc149916300ee16a43d7925d0b8e33c46598c171a3605742c9897d0852114c4b242938142435433782830c5618dc102831103060dcc33882931916328c6488c0908a615642a6844914ca08d415489ba865b1c1c38b4293814219bc141862b0c6e0814188818306e619b43198541056e0cb42d087af05261b622a0c5191a12018c61b4535853a08161128205014219bc141838506e6061c14a835b001619b42a083791549081629a80a10cde0a0c1c28373030e43540438205238e359485d824d044a002c5e88bd50a822f645e380e7008a057404a81530d36150e3a086c2840b02843378283070a0dcc05f822500162f745f085c7040a300229ac0a105ee002c1128bce899742a412891ac84031cfc3a186db0dc21bd40ee820108ef16ac14d442b81c604d4094439f806a0f6a155c66f23710a760058be8846f16248564205810e018c005866f050a115c05986ab0e7e1b8411b8205037206fc1258be0846f0a1400585810bf211cc5fe858917dd028600580a1046e2f4410e8c96846f028400582ab014247243398671073e132c1988237043a085c13a8d4d0856184414e84771526356223bc66f1a8211dc6a185fd151510ae198866d0cde34b46a885191362093c66d423789960cc41cf80a12392002c2158535046e08545f4423780162f94339866d0ce219bc5ec8275046d14d6005829d0a8110ae0058be517e619c4600860d0855132e05091c900162f8410e8d16873f028410d839e886705f406843fb806e0f6a1cfc00b04322fa2155cbeb043a35120c4d17d04790286338814b0142324c155818907f6329c3068601194e323c319862b0b4214d46524189855602846478063193e021c0a58ca30312329c64f80871926002c5e883350ce2183462589510c0210a43538b1b0e82114c38c8049204a409c2a58ca08313328c22d8c8f00c6324c0058bd10ce2254435387410e32062464b8223191a184465281bb0c0642b42c783958b02032c2f841899926018c65189510d4e1d04379837503120a7a155c0a1191e018c64f80870296326464983350cde322c1bb82ab072a4974653808b08c602cc35387410de642948fc824d0bc2132c124439599320ddc6478063072a117c64d914322c50e56043839f00c64282155c14b014232643398395191e324c6458c9f010e018c651845b01661a9c3a0871906ee328c6458c9f066a19b42ac854d154610a481381898c063292050c14b010602846af8cfb03120aac4cd91a31a8a002c5f5822319be06ec031922521590aae15583fb830243da155ccfb010635842308d4500162fac1118cdf0376018c33890ad0b020aac1458b7c855734bc66f8d19049e44f43018d62831302840a58d5f0312)) (q (ReplayFast.packedGroup 6 0xddc37190e90d121bcc0ca882d02b2093436043e18d9205f406a80831a3a018c05086e11d2a039401f83e1038607040dd8f4100a626040ac872b028a3e347cd85c3040645ac85887e30d2e06d403a831f080a14422e1c05302fa03543f9912d218a494c4f586f90e4601d42e1913d053e09341ba80ab036a111c2a484928fe705f43f1831d03691f8e2a9845b1f390f9e22a8581080a0f9c2008f988e5700fc072886d0d1e1a442a190e90d66054c10181090dff127430f85871f3d0f8668e817d0dc23a5401f806303fe1b7c8588697218a115403a8681080a0e6c1f086eba08a3e62370c05114a91b2606a80831a3a02841858ed301ce430c09b813f1d2a3e6c028816b0d56266c7ce80cd0dd600d416683150caa100c7cc846518b51ae6354823700c602140df86b90d92379c798920313ee1c047718ead0dbe1b8c85891650d121a5c8628239049e3d5c12680ed00a2357404480a10d82056437081471fce47747f484651fca3f04378c0ed00d20bf417982e1024212e431f81cb075a00e2370d21508fe065a365c23d22ca1bfa364c1bf0e021b7c371916523d208f41988ef906ee0d82360c0ed213204ca35cc1bf010a018c35c8de71e1e1c0436f90b121ea459434b8239049a441c75680e5007e1a0403a912d080a0e6c22a83e1208a3f9235cc6b902fa06fc04280630e021b7c85890e921ea459434b86f3047a08e4198824d1b6a441c73a803f10da01d40a28f13225a0354240829f06ea06d42a9845b1e291ae60df87010dbe42c48b2823d04720cc41268db51d7e441c88b81371ce908de35486b1046e1aa435c8f251f2e3e341118f411f3e06ec0ff90e90de6180c8fc46b98d721fcc78746bd81ca1a0a35cc1bf0e021b7c8b2823d04720cc436542378d5208dc358cfaf1e0a1c5c7c346ad8dda0c4e87a81fe86170c2c3188312846f012406986a90d5a3e5c11b817d00fe101435883751f1a06d43f185490dce43a47cf87230de6180c14d8497049a111c05546b19f1a1f8c8748f9f0de6180c14f46ad8d5206fc38086df22ca08f411c824f0d5a0cc439546ad810a1af2354cf011ef23d947b483310d5a38f4128823b0dda1bbc8b290e313d647a437a86a3243e0dd41bb8f231ede1aa46e5803d0e760a6c24380748d5338f47b282511e021aa411190331e7e05640de86f08d5b3c047bc8f6506623da404486ad1b961ac476680690d723c8c1bb835d135e1bfc748916500a203b411e823b0372004c0de824d0072475479f8159015e1b041708f6e8d733c043588ecd02fa0cc436486b902d63a4235ccf0106621ac4766817d0d721b2606a81ad0d760dd437791e906b91ae601f8f0101ca1ac4766817d00be0cc4041815902a21b1c87389eb239e04cc03a8455006a1014822840b1ef51ab60448f011ef23d941988f691a02028406986b90dc20124791817d0d5a295c03f816f1d220cfc072889d03721b241798f6e8d83008c3604b7d81024412265c08109950d7e040835e8e87018c856468b80ca1a2a3a0c45b23e11cfe0408c408e7b19bc82f473b8102426a39bc413208d1cd602b90228cd71904335407580be01d2038c05f00e101ce02f807282a3020c0a841ff80c607fa04cc081013108e6042823882a7020c0a941578106055a1f9c06507e50256040809487e301941f843f580ca0fd20aac08302a9080e0318202825f0184097412d80c204b2216c0870859025e04080968137020404d423d810a08f211dc08504751a1639f86848e4b1cfc39246db8e7e1b6a35ac73f0d6919f63a0867c8e671d0439b47078e0e1cd2397c7070e5d1c9e38387268e471c1c391472d8e5a1cf236ac72d0e651a2639d86d48d031d0c34040198d120062342c68500311a0634080188cfb19f400c49b180be26c25abc05f028200fc0ad89b09573039c094c06102512a960bf91849547022c8314a9981164192549c55320b919a6320866884c7022c131443d811a10f2057c089015d02ae04480aa8aff190c2bf42e98c8e0ba2175c64705d510fe046843e88870234221424b8116092a121c08b048509160458244848f022c1234a8f81164032124c08b04910cf6337833c897f191425f45238cda148a292c66d0a49149e336852687fb01b41fe407f80ce01fa054c0890151029e04480a6815b0224056413380d204ca173c64705cd0bb632382ec85cb191c17243438cde0d0a19fc66f067d0cee337833a8a5319b429443ff80da0ffa200c06d080101de21180768557022c1554a8b8ca2198a542c647207929fe1d4903894f3013c8124a7780162fda539c00b17e529c60058bee94d3002c5f24a6580162f82531c00b178d29660058bfc94af012452ac16b1335294e22e8f848dd31ba411c49f780c60504870886c8d971b2c7e049bb8bae19ea35ec6bd1f8126e60a381969363471403846eb81720144044811b213202a417082df0dd526be0a0815b0d8a06524d6c67b0bae0c8c0fd499b81aa022405480a7035a26042ed834f04e9227606a808906621a0c0ac80a9014e06b42ed834f0cf6191c3228c4d113a27da4c0c0d5011202a405385db12fb09bc33d496584463d02375c5db04e9080603186ed04021baa4aac2511c95254e07080ed0d0625464a8815d02b638524a8ce3102be3a0a441c2231c691bc60428331047a1bc439686a30d06001404a47f39e0e) (q (ReplayFast.packedGroup 6 0x1d2354c0d50016313433d86a9189a002c228867a97b304fc8e78eb508b6154c75b4a57837e2df40bf80d5070e06b40b58bd9026e295c1278beb85ee3b225ecc1bf1d16093c0209169038601d42c08601080a102c75d8eb1178f11cc20046b182fe1ac45e346f18de219ea5e3c00b037e352c3708bc71d45259612789648d6303540bf81bf070e06b40b5895516fa035435881ad02de05ac005886d189a19ea4aac1bf12aa093c7458bc790da2df63478a93a1d207fa4aac1bf12ca08e474586ed13d621b213bc237037e0214059835b04ee1cac0df808506b6255435c8d8e92ab2a4c4aa8b7c9527088c552815917b109de11b8277178d0c067ea85891f9109de06a80b302fe09dc11b830114e62fc43708d99177e370c0298beb049a02ac6ee844701aa05fc1c381b515262fbe17b8dac952715240318085027237c42a98df308b644ec38c8a9309252fae0df8a9303851aa613880aa860302cc11b86a904462df4126804901aa441c111807f17d20124883826f044605fc6a68d4b06012fa60df808517cb3a8c7ea8edb02723f4c20e8fc917c316245eec4590e852df60df882d905a070a354c229037e2df43564277846e02cc35482768e5738c435cc2510e5509de0df82770d72363a5ecc1bf0dca070c2e187f317ab180c72d427786b609dc1118e4b04a206fc042872a97a30a445e7c47301a109de0df86e50d5909ce13b867904e52f2e06980510152176c13a835301a60144054807f077e0492354c2370d522f1e6de8bc7177e3c7a5e3c2231e512efe0df824f0d592ee61008f348dd302141ba86e9049a456c496c35102e91aa611b80b30d5224b46ee426f80a60354137816f014d24b606a838714ae09341278dc300a6029c0b7892c9527180c6fa492d97e229cc06a86b10cf51aa654980b3046e093c126915b02de2df435443e58c2224b2180c30105ce0f945dac03302652ec601980f305ce07ea354c0d51a9a3d346a58fd50c061aa433d4ab98e02431c55c4b87852203425bec04901aa09340558447049e05fc0df838704463d7c0da807f0a921014301849706261c72549c23714af06fc356482d8c063f522e1c6031ebd161e8818ab8846f161c79180b3046e372c2e18e3d04a2057401e80950d3e3dbc4f58071027620b22e1c5c31edd29564f59214915f27ac03845c3915e3a4417b8ecd0276170c126824f1e7e0b844c081590d2648544d7c4151f05266e1d083d88d27039c09d868f0a861a4c0a9498180a2049408d80af00660f2c0fd45c38276170a4b2c1bd008208e43ffc7ff00e122be02f808502b60504072803f00e21a3c34886950a8644ec359868902a604240cb849d10f714bc28e47f3808a06f4361c095235e08e211bc2371edd161e05985870d851cd617b8ecd026e2ae2361ce3d04a20d6c3f98f3f0e6a3a440af8043012a1a7c4f586c31b9601c409b8f6f105b0bdc76647359ede0d6c71e87f31e7e094404282f704463b346e58061007a145c09f8f7f105a12f439a482d82b2025434f869b0d4627ac89d86f900ea120414d47f384a2062c04281bd0e570dec37445878166161c7b746ff874e0e9431f46f180a609c4375c45101551ac613886a9115e0a5c46746a980a609c405585d31259170e88b8ab921c640fc11c8695000e01c22c3c17f1a06340417b86e11d9a3a4411b8dcb026e00fc28bc07121822ae21f2c0d5015626ec0fd42f383b61b6c376423784463cfc7c1824f037a180c0e1d187047102ce35480b30d6107060af86bc816708dc35480a10166170c7cb8f8d1c7e3c941bb8f0302ba042c7a08d1d0382374c01e920316ae26c45be8ed31d2a051c126806905fa0bcc076805705c23e6c08d8121097205dc0e5863f06a2161c0fd41c19c7e3c941bb8f0302ba2594085c04504aa2df2059c6a90b863c0c11b8e3f01660f946e98f8d007a020c031810b0dbe42c48bd8697218a01d40e08f410a2e11e404b41c1807a42c434b807521d21bcc36f917b04aa1cec243829a821705f40ff82030026070c0e081bb1e82145c0858e9507cf03b4099410b807a020c03183e7239e44b435990e713d605440a98071028a27cc08586af893a12ba1f3c03d07ce1a3c34885430d6605440a989f30dfe042a2c3c5670ff600e21f3c3e700e9145e0ac815f0d823a521f2c6af008a06ec12a81ff0dbe43a48bd86f3012a0a640ac8375206502ce1858ed3010602cc6e9803d218604dc09f8e951f360f94101916b21621f8c34b8075080a12f428543e58106039c0598dd3218604dc74a803d003206ec7a0813f1f3607040e18581063a0f947cf81590b0a16242c38fa11f3211cc37586c702a614545498f9d0a2e187a375c9eb00ea1b26202840087cb40d40d88735006a1f8c280855307fe19fc7ce84cd1f31006603181ff0dc642c481f8697218a04bc22a8075003210141f2839b0dd502ce11180b31e811b0607690348b871aa40df82370b8638a435cc2510d5b1c3411c45c3837e1ab411e82390662094472a42378d5208dc35843e182762ae211bc2370d521ae47818f971ba6020c1f08f2506ee2d5c74a92031da603b40288d1d0112018c05085c3028e3e6c7c691dd1f3a1b040ff81bb1e821bc47cc887b1f3d1b06858845b2189170e9018ed31f2e0ddc2e181ff000e26c403881590d2e1b0437c824d1059170e9018ed31f2e) (ReplayFast.packedGroup 6 0xbdc3498147027631f47758b871d921ac4126898102e21caa605ceef082a2fda395c2e1097a048401981fb0afa19ea358c1bf0386180c777469390da0bdc02889650d6230046058159013e3bbc3958693242a101420592231fe1303e1d083d49817093417b898124063b224c0c2e11301233e01b83d690db21b460088ce980f09dc77c472b980e10542098ff88d6306fc031872a820f20b424680b3020e1ac44aacdb505ee3afc09d8c011e2d1ac6083882d091a29cc05984b90d62014402982f712aa050409d8e6a970f021412780410472070c376916513d6473c24080748e57021411c81c30dda45944f591cf09024852358c72b05ee2e1c6bb8eef027625947af8bcb0d612e1e17b81bf00c602140448c010276105430181c3049a02ac2238beb08aa116422e845b1dca3bc45c38eec98131054603c6932429300652b841524292f46320867a8e571cac467c9f71d711cae0c5872b10db050409d82f71cd51cae3f5824d0e55041e41681bf091a29cc0598277193a36d477c817f070e06b437081591cea0bdc01f8ebf026e038c4b2886d0d1e1a448bc86b3047a27cc083482d846e3c02246c0b3105a3da4044806701a62f4478280831f0e06fc031804900fe10147db848d1e4e300412680ab088e1d0c89d88cf0e32061c247854d1f692f4622d8bd1030e3ed2600c1bf00c608e48b49165119e473c0c3845b1f69123606980491f6e01fc2028f871e0a019c044817f070e2a940da816b0a920bdc74d8ed701ca233c8b49167049a1b8c37380ab207e1c8c2238bd1091a17f47dc829101a211d42398fb51f622ff6266812e97a3115422e80d105223ee2467c5850b123ee45e88fb0905b02cc41688cf1ec9245e89d90d0919f3c0c04180630092034c033808900fe088c2028f9f1e82180c467824d0156111c5f5845b122e061c7ce4beba276320248bc45508ba03441488fa0919f06ec14d86f721ea0cbc2c4841b1f3120b64168f01037e088c78b8efd0c062faa416c06f09711ba60df86e88e1b0a442fb46e9809201fc033882d049a08a405380ab01120ecc1df83c10906048435cc03303f5120e08681e100710f96024807f046e06fc04283e50e86106c18043e5809201fc033808904ee02cc48b83e502863f4c22c841d1f910f9613b80b30112019c48b815b009208dc0df818b0dd2120c12680a702ea19e41f244838472070c37786890906065a25cc277046e02cc35c88cf017202f40698051037e018c04290b305ee36b407381bf08b637cc3868701027a1b7c6f890e722ca08e42a3824f0a2a149c6e1815301e212e417081590245233e059823704ee1ae44678bf114e6014404481bf00c602145dc90c521c608e4126824f014e370c5e5c1710de12ee622a845b08b211746f98de91bee2e1e0c3806d170d233e17b805100fe088c5e588cf080a06fc38086df0dce43a48b287230de608e4126824f01563d7c2238603092e064c14f48cf82b2088c03f8bfd080a02240df8063119e2ee25fec1bf000a039c7648eef049e080411c4bb9810a431489d90e30d9e1c6411c8195049a0a5c05584470921233e03381bf08aa2ee411c824f08b611747ae88cf1ec12ee603381bf0dde42443448153032e14bc5dc841d08b2120c7ac8beb849e070a5e5cbcb22b514fe377916521221a248e78153032e115428a852f0a9237cc0c3853e97732ee40c3854f1fed2ee622a80d1052211742a78ffa922f115422d845d1d6e3aec467c187170d1ae635c80d31b32245c386c2f7157236b235cc1bf0d721c3411c824f119e366448bc13517dd233e1118e8b026a2faa35cc1bf0e1a08e4127824d03161ae46e180530e57029c0ba867906a20f96467829707c91ae60c5804900fe456c1118f5f02ea180c33c8611083e3d6c2ae854f122d1aa66fb85851be914c61d0840284ef08dc0df808501660d6c298872b0a6209dc11b80b30d5202ec0df8bb90d72392c128803d0472070c37690e313d61a8c03a84870e751ae60df808506b60e1c17b86b902fe06fc0318e2101ce04fc72b8bfd06560dca5fec085047a1bbc8b29091239e054422d81590d4e39625fcc071007a392a5dcca930d1e01c490a803d082a396a549c1bf15251aa62988277046e02cc0bf81bf0d522ee4725817f037e018c042838705ee06d4710813f1cae154c72c845b21652ee60df817f0d52392c17b8ab91c411fae0df91690472070c37685b314a91aa60428251007a1faa298c277046e06fc031808501661aa45fc8bfd1d063ca417b85311d8a02e405e80e70e021b7c85890e722ca431411c845b049a093c7998f1f0a8e0b844c08515180114c635480b3046e09dc5fc8bfd1d0614c40c38bb91e6530060ac815297732ee40b88cc1001606fc031808508b643148718239049e1bc478f453185ee3b140738051037e018c04287010dbe1b8c85890e722ca40fc8628239025e115412680a702b2054c28a85310a8e3cca5dcc0511982002c0df80a70d62093478f823900822ee25fec1371d8a0bdc7944bf98d5208dc0598f2905ee2ae4762497d8b02100a2a0c1510a8208f2358c2e1130209c6138897c8d5309dc11b80b30d621aa406a800b1a962efc7a6826f0de1072e0e581fa97ef01d452bd0a70e011aa606a817f070e06b40b5816f14ae0bdc5fb80530d512fde06a800b026e31f43784bf393d6)))) (q (q (ReplayFast.packedGroup 6 0xa8411d80b3044a0a8c3f983e0854702cc11282a104760a8c3f9c16b0d5b3f040df868301ca3a8a150c0b3029608ec15086ad17e2363c3f988c984d6220e136867a8d5b1ab4436c2251c9520b61128fc08d5b06fc0ac915b049a1ab23ffc2a922b50a861508159047606fc042806307c2379c6c78331011208f43769165222a473c36c84551b5a10ce034843287c308ec0df808500c602cc03383e11caa0cc411e86ed22ca44548e786d908aa38840be903301a21d441c6833e87c306fc8ad824d04721bb488a82a92066089436c8eda8543056411d80b305460a846f38d8f06621fcc135833f11910a8614281bf00c60f840ac82a08fe705648ad80a71b7a01440ad8d98854702cc1518693819606b2150c2a122b50a8e151838f1c96456c6ee43e1810a395472e833108ba062211dc0b31eca0f8471e823b1e021a4c1008f3f043e3dba349c15902ba3c8c06e86ba8477041c6e58f651e023de43f98f011eca041c6e583e11c7a00f4059807102ba3c8c06e81591ef20cc402f80830d1e1a648bc86fd22761c8c11d824d01261a4c39582bb0bf63e0c20a845b092e3e042a4818103651cae1ba921e8d270a1452943e18166035c04481071b963c046818f651a021a4c791872b0fe63de414183e1008200fc79f8e91179646aa1f0c05f010601c434789eb22060f84034818321e51fce39a868f00e2001400386828e6b0cc42a191790dca004c11e472b81ae05640ad8e9100a2029c135826d0e550f861f08ecc8e57340c680867a8d271a4c7b746e985761b0e2e9867a8d271b0c0838dcb0d2605ac748803f0dd21a3c038470d843e3cfa374cf0101ca3d9488185430dca1cd47bc46e586620542361c1590d2702cc06b8f011eca041c3498f790d770e24351c17f03591a4e6e591ab1e7e010406b83310ffe1aea342c2c9209d19f61ab85d504f5041e0838f6e8b870da40684237830e08da29fc11d024a03bc17244b98a9e123a083c2250167041c7d3810701663e32246c03d02ba26c223ec32f002e0fca1f5c4750e1909de2388402846f0a4481640b3820e3c1c11b81bf0166094411c90e30d460214031827702ba11f486240b3820e02cc78341dda42a452424740b3820e392c13b8237020e02cc0ee8ddd07d6050409d8ea31db6060c1f344778826153c90a83ef950e065a1f5cc011fa90f961d083e388e241121cdc30100ce02140318edb03061c0485890c508aa0344148845d1fad0c060df8085027a3f4c20e830117ba3f220eec39b020e077411b439b81a6041c1f241dd81a61ba2083c0b3020e07747b48f051f0e3914041839b1e4e0f8c6eb886d007a0bdc1f58ed687c739147828f2702ba08041118f4687373e1c0df8f050106391469a8d37070e0fbc6eb803d08ee3a6c17b8ed701ce255409f8fb3073605640b6848d049a094c7a380570e550e6e0bf81bf00c606c40d68553017a3ed4549845b0d1e44b43a180750d0a160420283e307360ff47d8447788ee04dc416448d807a1b0a23bc03d09710fbe7c38e4504462a947a381590403094c3f941dd820e02cc11b848d03ba3c0c71481bf04a208e437689eb05ee3afc1008db5007a04ec03842019e0606fc71482510472088c77e804504023c5a0eec1dd07de0bdc9018ed287df06fc1f7803d0cf90fbe4fb8e1505ee388409d89651c6a0b8471089f71c2a04ec4b28e3507de396c126847702b2302223bc0570236049401984bd03f6395c1e2841711c5077629f8e3f1ba6057411181dd008a3d020eec2231f3e3d040dd8255012a1a7c35186db21ea1be40ee8477065d14fe0418063037e14fc2e186e517dd170e349803b037e020c0c58063026a04f42e18d8f1b3237c4128815d0fe608e46e1916505c212f48e78121005a037c5dc46e58dca09440ae823922ca473c12881bf0472438c351847d813611f40e146e5977e220a29fc53f17de0bdc710825102ba1fcc1118ec88a7f06fc03185c301ce020c6c7825102ba14fc11c45c3837e088c37281c3130205743f985c2930338d41278bd503851a4e0df867d1b1e220c0df824f0472080472d467d82ba0944361448d846e041c059848d1e0638a477c81bf04a208e437690e313d61a8c33e8db5007a01d439d8487038519f61118aa51dfa05643f9448d846e018c08380b304ee38fc792848d1ba619f43498083027e3e6c71f803d1302301e89d868f0dc201d25c3c5d708a526060bf84550fc6116c2a28f9c8cfb12346e9867d0d270bdc769467d807a145a246c223154a3d040ac81bb04aa011404a869f0d461b6c87a86f903ba0cbc14d85ab1f3d08de78082371ec9041e059848d14e6041c7b48f051f0e375c3498f2710da19f24aac08307d7039c1f5486d827620b617b8ed68fd7153c0cb467d810619f43479215082a3eda33ec06321d244ec8b3845508b216042988fb087d706fc03180710d1e43a489d867d07d6459a349cf871a6a0bdc3498ed71d3604dc01f84b994ae01c2083c48d14e602cc0838f651a3a374c25c8e9505ee3b4c34992031e491b8620a8f9e8d2705fc37044b9807e3c0c17b8ed3026e145a1f7c1bf00c6021411c87eb22d21bb48b28eef0b0227ac88a91cf01ce49bc90a845507de10142008ff0820f041c06a882d091a02cc6038955020e0354603882d091a29cc059869309711ac61d090448d2706fc031886d00a2) (q (ReplayFast.packedGroup 6 0x4fc75a410781ba041c135c283071205fc36281ac820f259406e838f020e05fc0da82f704d639ac01f8c0a84d704dc09f8eb50aa61afc0b8c45b1d6d041e0df8063020e05c47568e5502be08ee10f86c082e30e3c06e8331047a45940b885410fe6056410f83ac82e3021409b817102b22f640d8410780aa0e3c06e800b037e018c11d87171d5a357409b8ee30fe605bc33d826d020e02aa11dc0dd0016032c14281ad02de0cfc11d8d5d0cf609b4375423b83122274072845d1d7505c607381370d063ab20a5c013037e076c059814b04d636d46de823b1b6a37741808de702e2035c1cd4171854205c41cdc4311b1d05c61c28bf114e606fc031808501122ee48e790c522ca42c411c824d014e02ac0b8852f0d520cba150c05100ae363c1508dc2860306fc031818908b637cc18091e11b590c060df8331047a1bbc8f480e70d06063490f423b9b7a366411d81350db61af2135c0b3044a3c1c059822504420c0405981db0026036c135822501120f84025807f07363ca21f0c26b01b6012c03f8225037e018c20d8fc11f9211640c443019c963ca47a682a182ba0802135c0db0542089413583e102e60a0c044804900fe06fc0428be50db221b2135c22101b608941f0828306022544135430187c206fc03180850092456c03f824d0472459479483010b16473c0c1871487c3216c356414b8166037400981bf00c60f840a58db50dd21b2c0d6815902d6363c1008dc3043e3772365c3891bce1aee19886cb0e55052e00980b30442410c0a58c9f193a3bf478b88831c52094c8b4858908363c420a5c0b3044a0884009814b02b205ac135ce4b04023d320a5d043044203740a587170d7639547ab8feb04a645a42c4841b1fc9052e112804b04420374552826b029614fc322888287c302cc00981db1192377405981db0026232478380b303b6004c46489af17d22a4c1f04be98166076c00988c9135e056406e804900fe2fa40be8bf905060e243624bf98d5a004a4d7c0dd135e1aec1f049af81ba01243ff807f20662fa2464c8c9044a36d2464c38f01ba06fc03182251b321ba40d681b502b21af417b8dad027237c42a98df30e1b116c35f46e982fe06046f38c011be51b0672a82011ead0eb634186e901ca080470a41078ba60aea009c1db01663c040838dcb00be1c34791814102763dbc7488ecd01da0bdc8ee8f791f02116c00943ab875a0eac31f40138312004c0de8bef1e7e05648d586c08e1b3dbc0838dcb0166076c780805f17f23a444648e3d071e0374604817f035a0564386803d04a6025434f89eb135e01d2604c8c91c7a0e3c06e8f790e1a06f4100818902b2116c0d681811f0123266818d011192441a600c45b03112fe606e805f1e02039409b81451ede3b347bf838f02fa1fcc0da81590aa63e0422d8bef05ee3de25f7c08521b12f761aa82e4831302141988188910709ac441910697ab429c1974bcb8dfe0f525dfc38d0cf52ad60b7867a954b0e240bf913084d709ac0b8915a95270e240bf82830d89294e817855492cb1c5c7e048e3a3d2487a1f0cfc1037e0f8235ecde70d7a366211dcd9902b636f20edc1db1f1a076c11d88e312ca02ca4fbc15902ba3c944c0c0dd0fe5259610f8f4103762df4906495585820b92471c1db0166374c378c2251f19076e11d80b30de2076a43dc45b22751bc6378887b15261a3c5fc487b843e295c9068071007a38d2378ca570de121b6034818301a11bc69068071242a00fc43680d71e9a46ac43d8171001610546bb86f090f7105475c486d843e10547af482d80e6470404b46c192a21b04710815d1d891cd634c872309291b060ac882d0d821cd4725482d9c6a057478f43e187c2392a3f9c17d15691ba671a81c11d15150671081c11cd514be14286e887c3070475141db847602cc0ed852f07c202e406d80d701ba363c6de815d0db60a0c0df80e70a820cac1b983851bb90f861f08ab90db736b417b8ddc88630574100821f1b850f8636d83e1044a10c439ac15d1e510f861c4822507c240cc0ac8431840208847a643e182fe0e24218820115720f8236dc73510da019c0c1828301121b6a39ac86d0112019c141808500c62ae436d90ef0e2b061c376c45b1dd91b6e06886d988aa1afa362c37306961a1235fc1bf010a42f22c5c067010a02248ad80d1049a11548c141db847606fc04280630166076c06d80d701ba36d46f38dbd1b1e0cc40ae86c50a8208f439a8197000a459434d91cf08f6025a0edc0b303b614be1508db485470e3c78342a1844a3c1a0edc23b037e021403180b305420a8c0ed852f1bce36f419886830d8a08f407581970dde459484891cf10f60552297c201044208947a643e184423b220edc08f037e05640ae89511b7a3cc40258331047a1bb488a86db0db23b144a9822102363c7c169804504a6076a151c1bf05460f8438a8de687c3080438b86be854706fc0ac83e11bce0cc411e86ed0dde44548f486d90e5640c46d642a1847606fc042806301660a8415187f31bce363c6de83310b160224362823d1b5a065c377916500d2152484891cf02aa115428a852f1be6061482680d11bd20a142338df68fe708ec05983e18e2e20b2151c2a1047606fc1518de71b1e0cc4341858b047a03946d686ef1b3205f48f4816b0e5606b2151c23b037e0a8c38a8e548547) (ReplayFast.packedGroup 6 0xe21cfc01f073d32ee02a80ae83ef022404585d903ee09ea65bc1e904e52f565ea807499673e4c72882511f5532be0468524995719448394ca789e61daa652c5d10cf5328e0f8857e99433a04739815d1c1d3276275865c9937023424c849d0a4e1e7a64cc5d31919325e07c8c80992707b41394c8f869e022404582b118b532161a880891909118e23184278bd21cb48624425884a109c86b4c8d811a02242294c8b8ac215d2643c23518a7022c6298c8702ba057c73e4c8798a602240458e0b02b638b2642c1a902ed3206275869a98fb13b46264c7b811a317a3a7cc7b18fa1d3c082875a98fb03fc07e87ba98f71d2c3bc81030f0531e624d84db096131de11a84291e8131ce2b0823518df10a42e74c67893a13b408184b098c702240bb4c5f8942149a627c353189d316e2ea827898a702240458e251dea058473842a388be0a8a627c1e904f51bae32386ea8e7700f403991c10e75254e1a78952989b12742584c4b82be38ca623d0c10251310602a80aa839f073c0e8863e987b164c1fa4c3b82fe034261bc44d0cf530ce06e8c3183020342617c27f04ba30b60e382429857013403f4ae78b7616dc5734adf8b6216d42d68ade984f15842bb4c2397f2413a610c29706f1070e0e183f0983f385c09f8e0084771164205823b07e9306e30080198b8e0062609c03d0892025a605c057024130260738150980f45242484c01915e1a7a04ad1c101292fe6045828901a12fa607180e71c0504ae030812a97cb016c01c4bd9837a094c8dd4bb98ad62a9632a863e952702f405d85f48dbb0a6436e91ba847306f4127823890db11ac4364a7d85820d5417349f786ca0cfa4d7c49b09aa12c24b2c55f0ae9254e1548398919307a417241258ca641ca08fc125003e047a44ec6530cc5220e29c843e90db0ea41fe485b864e40821eec5d10c210f4e1e9802307b91fce319867a8fc70154227872b87460f5238bc4a1097d1c56161904e8e1b02940bc470b856e182a378c0dd0aaa060481746ef8c7215fc02d83a507a91bb60f180388dd70d3433d46e985820ba2370c4d30aa91b6e2db865a8db3136425846cb83520e4a360c4f90cb91af62b480388d7719e430446ad856e0e62354c28906e51a6e25886150cb9159e2b4856700711a1e25085288d07193432e4599834e0684068458b831615622a0c11705d514fe26c865c8a5f07c4172451d86b60dea218c1c704890f86043808507350eb61548390873715842e7438580c61c448a390b1225a003c19743638742106482242ef80aa02a216fd17b0e150a8e1ce840f04d30fcc11dca7d00e908060218061040210ac881869a8403058404a41db86ee431429a835c838729f403940b3809202a200cc24f037a070a005c0b303b6002c7b286f11ba60064792814102763a547698f030106018c1008e3f007a03b48ee8f9d08b6301a100cf030106018c02880d701da47747ce845b0a9a494c89d87230d1e1b8403a848f0082111c7a082690155006600c8f8c838303741809130803307043788dd31e06080471f803d00323b4c4fb821f1e8206ec0ff918d0dbe42c48bd8697012e11e403a40198de2374c78181c1040238fc01e808301ce00640dd821f1e81080606e8083220e05ac13487f31e823b4c0dd804101ce00620e0c6f11ba63a5409b81451da63e6c78180dd071e05f40da87e31d2a00fc0418063180d052e0be83890369041e322867a8027188433d400b8026076c0a5810700163be40a08e7502763afc07691dd0735002e083814b0026076c00580b28313060c09940eb808201d2005c1bf00c602140758283001602e40c18187031204ec76d86ed1dda0e14862913b21c61c6411c824d057617ec77784150e81062604283e11e5244b44f5821f1e3e3cd40b8c041082a01d2005c17100160f9c0c4813b0dda1afa0c4c3e10d7d002e0b891e101d605c40df86bf0506002c22a81c102763b6c63e83ad070a116436283731dca0bbc827854703120b7c29384a1023d070622a82831d8a039c794838506e6151c19581c081d705c4031808501d608040c2871718ce3fa2100c7170475062601a80ef01e2100c0aac5950b3218fa075c3e7037e018c042823b0662062407586ed01ce04ec34383631e6503ae0df823b066208f4377909100c60624295820105460634341815501d61472151c1bf0662115476280e70d0e14542a3423b9e6204ec7714201837e0cc411e88e30ddd070628a868682e3018c0df82a304020bdc100823b031207040c2817102820f8622d8f3283831154100806907c205040e08e3108ba022406b8f37050a03421f0c455040201a40b8845d1d764774142802d19ca254a151cea302823ca211dcead02823cc2100c2011d8a05047354201826e04ec74141078296004c0ed80b3020e08ec73a82a307c2080478343e183020e6e3868f1484d70214877420181ba06b40ac816b043e38a41008efc8477037409b803f028a3c1c75f8f13071e05f40da85531e2a116c0318085225a27ac03a84151e2d041e05981db0026052c08380dd04d60e6c4b281bf00c6021411d81810e2e3fa422d90c521c608e412691071caa087c1298f56847703740d6815902d61c5c11d43ad88ba3bc21cdc1bf071e1aec7e04301871a0e3c883816b00a209b4134853f0c8a2efa150c2a1026e051477542a19cd6))) (q (ReplayFast.packedGroup 6 0x34661a3833a84d309a41974d098c7a0c42625c2c3068e0cf261bc46f0be70a2c2f9468b84d21a2a42fcfd51fc6171c7c94773a00e253a3afc85f18963bea3adc7730eb613643af4ba58c9e19345dd4adf8caa0ffa56ec5b90b6616f45d24ab995d617845774aa394e6416239bca730e6e37ea539c40b1a8129c62d585b90b6e2ba24d6cae115be2b72059c0d3016522be2508522903718fc37f876d8ada00e23a3c1cd154517c601f80708bdf17bc06785f08e8b180c80d448180aa029a23fc4db09c2139c59b444da09606b21c5c64b0cb50c4e2c9832e8037006c690840b08fd031e291814e80bb1264257401b94e6006c09a874508fe04d4457401b88fe102420584051a4601740638d1f1a9202dc033802b0036356c684831307ae19ec2ec80ab1b210c4e6ad8d4900ce19ec2288d90818f017423f8409081610146a48d2300ce11346ad80c71b221db422881a90e8d031e691840508fe10242058d4900ce00ac00d83d71b22356c05b801b0eda02ac0d485d90e8d017623f840b1a8629cc0718d2300860e2c1898d1f0aa60174204840b00ce37d468c8449099a206a02ec08f0102102422c840b018e01ac033805d0052114c2ed82451b9e37d46ea839d0902473a189c4051a9200ac00d8029089a356c69a8d09071e19ec53883d7088e176c4d68409081601ac0338dcf1bb20c4c6e24a718812102c03580670afa373c6fa8dd91b8a1124189444d8816347a1c5c405089a0e2c01580c9066611fc6a4867b0816342468f444d819200ac226843e871729cc23f8d231a86010c20584051a92038c06480670056347c2a98d19099a0e2c21f431383760c4c681438b805603241998447018a02dc61b838b035a056404b869f222a04ba457c45901c601748864337866e098a42fc16102b638aa3b8c4cd02591a0638b83d488ff29cc340847e86270c4c34f476d818a02dc00d81ad014e02a4228904a8d031a0409b868100da01ac20a90c31ef91a0603680690d011da614b837e8ec7087c2bf4747818a02dc55a81ac8d03105477444cf915e1b4a23fc06d00ce29cc267847f1b761d8c2a4806700da01a46d581351a9919860b08096890302140df868088ff1984033806d00d236ac23f842f1b6511fe684806700da2fb4538847f08ae12046f4885f1a4e19ea330c06700da01a46d580e30cc237ac2a98ded0e8e019c03680691b56116c33f466180ce01b40348dab02721d72267c06700da133c39b8dea899f019c036876314e601a46d58ddb17da29c4202802b0036133c09a8dbb0aa637b422d86610cf61da42ed85d907ad1da622d876d00d601b40338dc9018e0174014912d21ea1c043b4476d818e01b40338029010a1da61228dd08cc301ac03680671b92031c06280b700ba00a41c581ad02de0d2c1ab8d8d048602048778dd0899f134c033806d0ec615240348dab1bb6101402e802b00361d146b185531bda133c22d876d0cc2140c6f78d3d07b2111c68087690b66124a3b6c06b00da019c6e480691b56376c5f68a71018e031405b80290ee21db433d838b035a0d2c1ab82431b662ae46e8476d880a420c696876c9ac729cc033806d0ec615246dd8d4d80ce01b40348dab00ba35340cb86d3222a10aa6a6c06d00ce056c6d94d3d880a34ce015801b07a91d8e033806d080a1d8c6998dea87df04ec1f780709a07095404c4a739a46350c202802b004e006c69e84bd14e60f6409082e10afe18cc6814d3d9a7a019c205868d88123672249c68d092534f603680671a9a34f26b0c1bb03fd3536036806714e2350c2028d029a4735342058d229a9b019c0368d4d1bb5356e06480c700560ccc86480a09a8701b403387371a86102c6ad4d4380da019c6a14d5f837e1d0a6aec1d905b5356e0368d409a9300ac00d86450c860f62681c4bd1a0629ce25e8d4880ef01dc5394d55818a151a6a6c4151f9d3526015801b07b2175c1ea4d4587de48326a1d0591bf5185e30b82d89a83104c20a8ff49a7b365c20a8eb2801b1c3c8a3903f225a00340964d378aca15fa681c0270036048408e85a78c8e340a2d1c5a70c5a168a69ac0c5016e06d2699c3210a2134be0dd87429a5b00ac00d85d30ba20f5a693c0c90056349a694c39d0859349e2e9843e9a4701b40338ddb0812378a134c017000e09a2690c06d00d2019c6d884091b55347e03680671b8210246dd4d1d869605d268dc55f0ae50b7e16f80969a33102c2048dfe9a2f176433d483fa43a0a6a3b1c7631a2e20fc27b88069a2f1384272880e8ec71d8c3aa84dd0eb934566ef813d1b51344609a8da89a1b343409d81411ccd343674081371d85342606280b71a0f06d41a881ae86430c840924d0386aa19ea680c06d00d633fe2b285a499f71a54387840b07e20024039468b8d160cba679c349067933c60dd832e97e7123c5f9871c99df0124069807e99d7033405e81b499cb02f405d85f899bf03940af815299b70d2c33d4cd78a32055a669c0e7025d286603090c493ef0ec431f496980b20f5c1ed84bd084125161a289f69133251450c8899020625a250cc0fd020a23d24a2c8bd128a03fc50c4ccf80d2447a665c09302d1332633783450cf533162b085728aeb15d4661c6130cb52fe60bf8bf88f5f1ebc14885f0998319e40bb817500a202aa395c57f00b61caa65fc5e10ac6172265ec3b70792) (q (ReplayFast.packedGroup 6 0x48e3318e4a812301741d18e7b029d0176048805d0ba617442ea86791726048c12d8af712da27140498b3d03b2268c12c425b80ba17542e98b93012225cc091809100ba174c2e8842316860f840ec8afb0126096a1f0c5d51395048e510809180ba174c2e885d508462e4c0488123131225244bb893c8247174c2e885d5024626940828d5d020a273a091cb0714762784049810502d22da40c589af08710246211899f11263adc02e85d10baa174c5c981230122267c4c1842312e9048e4498091133e01742ea85d3172635941f086790126041472e84230a4634b41d782330e8e352421f886904b2048c22a8d2f1c11224e4cf809100ba17542e98b9313ca17442e9896303b20b6c081889293cb02444cf805d0ba617440828bd8933f267c02e86790846268c1cd499f933e017218fc2c9128a0d94329831f0e8e0c324d1c2331a59267e2e885d513c91dce15b860e81231dcc02e85d50ba62e4c02e85d508460cac2e885d31272268c048899e9727350c69a4773884601742e985d114223adc52046ed89c6197221cc5591725027e15c861080bb027c02e808d1cfa39741e0843910061bb435ec57f079e1af204fc42300ba027a30ac2b70721027e5a68e831685017673e86150782027c02e4663a39a184202ece7d0c2a0f04331805c8ec718248ef861080bb360c73e861500520f0402e898712c226742748c9d1a6e07543b9409f8ec61552014c34b1cba10dc75a85230c7a0cf4144844f079e09140bb809f00522fe202ece7d00ba155430a83c10ec7143c30885230c5e18e43b190728c331954188405d8c2a190c664805d020a186455589af1541186602e8d831cfa18541e084230c31198e32986628c3318645cd89df05923b1230ccaa3020a3a54258405d8cde39f402e86150782108c5288a371496282c5e884e90d76177c2e48619095d017602e81051cfa18541e08c810d36263e26c84ef1595017673e86150782190c3378a37141613ac164907f148e159432a805d0c7d1bb61e786ec8c2b185475f8d830cde3ab4769898f069637d24c7c949127a26540ec898e9da719bc5d4898906962f424c1c3211315185675f8e7d086e360c75689830aaa134c30a4b61856e35ba4c1ce5d13060d2c75a85230c7a0cf41448245004200a404f8bf902ea03e45b0498393063b2627586149d5b3afc2118ead1d062632756c66f06963ab26f8c2b90c1d027e04f8df09d8b041416d82d90c36173c119824f06f20d6c1a14ebf9d7e041430e4ebf9d7e292a1f6c2b907d93afe2118e8314813aee02980ae84b742bc12d85df052a183a4bbc1d912ee26544c7c5770c32157c257898f09a62a2a4bbc5770c3225dc2574c9d9326261c3258c9c92eb3aec75b89750c293aee4b18eb983b2309a75bc39b0896094c6134eb5869634b24fbc3af13ed273e259849b139d3ace69b85a30426183a758c1d51a6d3a5624c852297b3357458646e18dc21972179c46f0d7502461cd844b184e024c04881bd05e62f62741ce83215d350e6a18d491ac63a52756c5230c4e19ea74ac34b1be13a461a282c906ca0cf2745c65510453a1e04982589cfb148c1d78e7c9a8700cc01a8d42934b2694506809308952d865b0869a9d07177c30446158cba18542574e7d887e39ee23786089ce308c4059827c9cd739ec743815d1c393976254852292eb13644ba461d8c3a12ca72dc49b095d39661d4846b087d395602784209c9711bc2fc4e4583da09d271ec2910c1938d615886109b7b0d3c6de4e33811a0e8c01c4e2b863a0c2a710c1ad0ab1205600d88149bef03e42584de989e624c2015c02b1bd137d65e88bc09be70ab413e4df1824205e26f7c20d0b4537b601a8023024137a6064814e9bb306d40bb4b5989362d626dac10520a107460e88db496c313ac26c8b609baf14b42a8497789b225da6eac5b70cbd374e30b865a9ba3157c2d585729b230aa46c84dcf869219bc33d4dcb845e09741164d89820a040c4514aa389da362239bcaa30e6d37265c88bbb15ea2dec1f4852d1fe536ee24d8dba8db3126c36c4dc5819606d26e1c5e11691370626f86829b7b0aa413e4dbb820a1b62640c105190136d60e3857e9b6313643414d9d8c360b626ccc64b0cb936460f6827c9007006c4014d8f839a0a1c1254d8d89d213ac26a8ad09b1313a426a88d88cc7142c3314d8589be23c26c1c2ad0c2135ee258861d8c3a0b626bcc4e909d62822241c1ef09052ec60768bb08997018c2654d758b5a0e2a6b9c0632259052e06e814a9a0701146814c3d88ce30f2573c5ad15cd35be2e986108e7f00f439f4661808619826b5c17d0265359e2d58964885701842154d198586346219bc289066d07de1a981f6951f0a1c5474d658baa174c6b18d65017a02ac69a8023088535962ea85d31ac634d42204d639a4e35240554d5b80a607ea6a6c1c7048a0a2c13f860e9a9300840118d43848a033c21f4d418b261a2a69ec441087e0ebc2914d358cf234b6291863d209d349e05d80bd048a00dc21f4d238102021c0418e289a4311d414580d09a3f11b463cc3a3087d21a62b185ce8f9b11c41b143e18f9a0f840438081089520ae28085548ccb06a42ac43e187c2175c41543e190d231e41f085db0cc931e6042808103b20962411c2c906191e9e0818c7887c30f843d3466587c2208a328c6510cc9) (ReplayFast.packedGroup 6 0x277c14b8d4318952be66b2834b063e195c2e782c31af22be45c7848915fd2be60f3831f0cae173c57c8afb09122d4257cc4eb093a0b0c1a589a5896214be07c84e986320b9a18fc31f06422f0218fc31f1722285457c8a32863f0c7c5d08a1515f228da18fc4e9063e173c1618b0e863f0c7c274cd6509d20d2c29785cf111a2aec44489f5189626941ad8c21178514be50a81e706962d542978a2096ab285424e8af91422280c8074af9869614be16183270a5d13a66b284e895db0d2c16185d715d9292618d8a84946b135c278890089d30d2c0f38a1509d20b0c6e74a3189ba13dc47844e9946e28cc510849d09d2282a50ac2d3144927961a582cf03ce34b41648a1513c9289619082ce944712c46ce8550942f0eac2d2480f804200cc4074a1589522f64010880e8393175c1e78c8d0391283608182d8939f0d2c3768cc105a302f42a242cf9d220b444e78d6503ce173c1678bc309122c724e7c2d117410b3e1a582cf0052373c31e8d1f0a4d2186236843e85a30d2c2e78d6503ce190c3378029139e0b3c33d82d110c20d6c50a89cb153e30845a8486186961bb419f808b20ea41a2168c34b059e218455589df173e0a5c1bc835b06fe41a40c580bb19810b3e2e88aed07920edc31e82cf05a240ec21f8526939f173c1a58d65141a273c50ac4eb0d3603e4507cd8d00aa05e2014c0290a49273e4e78b0315b6121c5cf49cf869634b40f389ce941b079c75a8afb090a2b224e7c5d10e561bbc29345cf8b9e273c51881e7142a36c451149cf83ce173c4e78a1f1aca283c51a849d1492283480749cf8b9e079c4e78a2109d60b240f38d650b9e3ab451049cf83ce285c6d88a24934b174457682cf05a232f22e7cd650b9e2e444d289cf174213545bd49cf9da626960f38b3716962be421489ce8b9f173c4d28ec916a93afe0e38a9c96ab079c5974b2d89e625224d2c1e7165a36c45aa45cf9aca269475f85ce9da70b247564ebf859213ac75645cf85922e6c1a58b030852413c11985cf0c363afa762c5d11a6d3afe1a58bd900420b6475bc0f91b19269675b8eb503ce2d3421489a49d6f079c57d4eb583ce2ce2274c4e9095d3ab61a5849d096203e45ec80211b19373e58d8bd89b1b05d40bc80d5015535e62e88aec9637008401b83d4954b190c2b28aa483930d2c69685d70afe0eec0e48b1a940b2814403498f89d6263a502c4ed09e22b62409c4f911fd203e0908e7a9017202c5048a3509d2287a405c80b1af213d44ff480b940a13bc50b48079232239427488fc9003164c3a146ed817e373a012c0251c95122e2458d8d130623f423f8b2889171bb44c7848a8ddb2c7c59b84e31589122e56c84d716c9112e099830a83cf1bb41e883c5077a0f2c1a5844b0586045c57e82eb03ce2c6c00d88011026203c4058429200a201a225c3cb078a19bc1a586ed11de112c24546ed894222bc293846d0dd92bb65ec81d1209d28362968a2c93fb11b42a2448b946e293c506848b13f928365768a0c940728cc2968a2e93fb27f45008ac114053a2e27c84df117528ae515900b118139ee1a58aef067a05fc0ba4e4b867a0cfc0458b06994b22cc27089d0967b02d405f81b518c52c6e1a58b0717b12c5e58b84e709f62b2a58bc8dd09c62402583c2cf05a200e257ec08902f12bbe0ba817901aa06d2560c42920092a7613f824491df190c652444b8696112c2508c7b115e149c2368dcf0a891bb61e58c7888971bb422583cb078a23bc57f848515ad23be4778a9d078a0f2c1a5866f160e39ec57e852d093e13748078ac0953b0f1457784dd16e923be1e283cb069619bc54e88ef160e39ec57ecb1b07962bf2583cb1d090a2bd2477ce9111dd2a761e283cb069619bc5e08b171cf62bb2477c52d200a15442148a9d032623ba225ce8b07960f144c1844b078a260c1e58b07163712242428af2960f2c6c56085bd0cbd260e26f84f515a5112e1a58b3d160e112c7258982889710a4225808f02f12c1e2e88b071d62401a74ac4f912152c1e583865c9d1742244984aed89122bb2741c34b0c8619bc6524e7d8caa08342b285a08ddb0d2c33783cb078a2c0c56d8487173e39ec5d08b670c9a1bb273dc5d117a1392e16485d10e7a34da6fac5a50b4211cc8224dcf8196061c8344d9d81f2062c0ba4d658c86175c4d14d4386b60de2014ceb50052350a6a4c25505b52bb62428aec9a6b137c5ba4d2d8c7615a45ec405d80a2029a015c02b00ba2782015c05d0055336e2ea8dce805700ac2e98e7b029e00dc01a80231c6526264c4839a993b19542b6863e97f3014406b80a686771d1c19d4bd9a09e0cf41448244972719345ad4b698c9619345b94b3d81f2185a57bc0cd15ed0176457805c966715a40f1857e8c2f185c32e4b078c962c4a0f2c56903ca15fa45ec8bd2016289a57bc0bd1c41206e32a881a9477174430449e58c8219bc16486530c7d1a163428b3293c30e8c22149cfa00a2ca24e2c2c9068526968028b2a8d0b137c59140918ba6182202ec05d0122174c22184410baa033c01b82450cf21a124baca4b13de2f044ba8b9a934719bc66d499f80b60f624c4c233209d260e6cc8b8492ef0834745497589d625b60ec900692c713645b3494982061a6a49ec52d16d9224e6ce85c88873076464543e181aa029a12dc0ff1189096631086250b3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b45e5801d14a537660d090610426087c2254a97974a0adc60782951b92062c1bf8a969b93143c2ae472ba0c21744321867b0c66296c3958bb68b87170c32e4ba58ba2184460782b918822e92607c5d11a6e15941068dbf03e6303a5d2c5d1174a07cc2bd82210426087c1ea872b074214242458dc89b9f061c1b94dc99fb63f2c6ef8fd31ee2371622f840f0b121a2a5d2c2a7056e1744321857f0c6618ec3168bcb00b218245d285f89b7f19542d24c67960e319c01c4d9d8c6e0c326cdc0bb1b892e96675817294b7016409045c3974a170a0fcc1f914b534461aa817697730b045dc4d0d9ea639441298f9294d334346dc8d111b29298e845810883fb29a40fe8a629af7022c8274d799cae3d6c1298f9a9acb3e3c7d482511c99358e672860e9a7b0d54086817894d729ac7c48e4704a63d22535ca6b049e09547204a6b9c6e09447a14a658d7605da123c27f048d297613f82428eab339430541fda17607f41288a6489eb34f43aa44ef89ea29742778a6a89eb13ac27a4d3d9a7a3a146cd813b1cd9350e071812c9a7b34f46d781411d8d34f609a81371b7d0a26144824a86670ccc050418986220624186483b817220ea52dc35514b50fde19883f69a6b0a442fc4afb95f627d2696cf391fda0ddc7dd4d278952325e2918c7d90c2149a5bfc53d16fd319e0878e7a94b740541628a5a984319544ef863e962f12d45a94a5b821a0b9a4c1c983162d13d627a8a5a97a30c445e7c0f50c7d2cde05d80b906e52bee5e0823515292a8e20484151bb50b1e0868038858b0b14163803893bf0b2c57d49ab9e122a8c7c789ab1f8527664ef89d90a5a274a57dc2cd007111de0a38476940b14b45954807940a201c57d8b36976f028486a817483a307441254b9ba01200e408784be96ff37245d04b758c7a0c3254bcabb156241fc54b4aa39f863ea41bb8f2a86f32a8c1bc4b59922214b44854b55830a0c2a329c653164903be07780f10c7d2c96166830c961f06d40b94b03813a05da2e1c64b16e50d9e1b385c295f32de42718af295db11c421048f99bd223e2278c4f109b213cc4854a4b89ce23ea278c8ff09ce2caa26bca4b09ae13c426d8ad095972d3c49984db16ed10d622984c7086a40da553c4e316e92a7e2778a9e938300b44ba48a99382136427988a89383270427388a691f32c9427388f8953f13ec4784a4b965223f42728ac689af239426b8908949327244e884db1165290e2d685b7148528d60c5855c910700a41a584a117b200dc45788830a4d28c61038310944b0e841ff4a23845e30ac1144a158b5e2eda4fec49d16b127ee19186ac93df0e6c17249a58cba26263268b7892eb00740908afc907b27c40ec8a4c907702f42a347bf8b5617844fd476d89ce2d72211c5630b95095e6e08b6c8053108c12b802908732db480589228847095c4fe43f781ca475212bc2c904ae2e6c21c83f70846095c1a5898916ce193432d85bb077e2b6a2e7c56b0ed910e6190825717410fde1fb84390b9d0fde1fb85ce8ddb327401c452f89ce246a21cc25712c62ce21fbc2570d062d9a12bc257087234d41fb425788720fdc27c84df04ae3ae445443f784ae10e44b6868313a5095e748843904ae0fdc745425784ae0fdc28a87be89d30c7430a425784ae108c21c8dc116b50b5e0ec82d688c714ac2a842d785ae186c2bb44399d220c841a58a150679108e25086ec87ef095c1a5811709d10e6e0f081ef00710cee32a820d0ad60fdc2d242579d22173c1908257073613ac19d89750d5e276475c8a3286770e6c275834b0cbe16b4211833b093a269219dc911170a064c32a833a88472a9c469852f18f90e6e4e58a2514420764409900686770dec1ad833a84af173c1a5873d04ae13ac1cd89ef15f225b4525439b8b9e095c275834b209e08cc1cd84230a4e149424c852b1445095e1a5904f04661cf454f883d139620ec5a68af91442076412b8439073616b423187b893fb0c840148bae8b9f0c845d08e91064227f451885cf14a22e4463389368b9f173c31e86ec8b9f173c518c2c3144b0d2c39e8af8942b0d6c49b906d157527f61908b5293f7322c302824f0f710cee18c833a9047174c4d1433b85920cec411498996fe2c0c214898893cb015c35c480f8a5a203a18dc653063641ca4e7c4ed020635ea407c4e10aa11efe50189fb20e22312376c34b0a46149c37689fc8f7315842e545cf8696203c5ec436980da2f3a18fc1d905ad079e0ba817703930144090402983920c7c50a81e706d21ee4014437994622b0c27088d683930da450a8379063e1efc014c1c900510da65768369063d0e1e51a8acb09b623721b4c34b05861cf4542904f1896190c33783690cf60e1c37689cf05a206d21c3c5251a7a358c69380cd1bb10de61bc8a24805300a44f242cf93fa149a014c1e700520b3c337834b17a21bb42a280c3019e02f423690691982149c1c3862f20e50de62e78a4913ea2c3c524834b058635e439e82eb01f2312c1ad85cf06f20a5c4d78b76961f2bb418f85cf06960b0c39e8c4b209e2a143218369157629261a582c30e7a29222e7c34b0cae0b3c161873d0b9d0da61b483871992330405e8d2715ff15142924afb89ee2b1a57cc3191509173e64b82ea863f0d2c18f86570b9e0b0c6bc8af9063e195c2e782c3173e2bec5878aaa95f7) (ReplayFast.packedGroup 6 0x45ec04b847900be02041ba8549219d256e28a8e1e8d1b0fac30f818b0aba1404281817b0ab21f34346417b83161574269808f02f6256c341895e9c3f11b42204d9784a20a620cdc4cf0335364e1eb80350235298e192902091470e7422f83f2903700f403948018a06199a346c68d1b2d187e0c5855d097a05840ae831d1ce50f4630f83d11b251b7637c91f887d7062c3228ee30172036c1f58133063a0b340198399072e19cc1a6834f060e0c0c5e882290af63b221f5c31d07d506f60de824f0db9132e07184ca87d7062c771855d01a612f42a483eb06ea387c7748be918fd132e09a81610086298c0cd43eb809e3b8c06d818b0ab2157425b84bd073219cc33c8397016a019c3228eeb0746132c4ef80f7103618441f544cb9dc6034c06d818b0aba12dc25e804f0ab21f34775808107320d141a7839702f602d403384cb15322a3c0dc88a31db23b844008eca914702044518ea11d563a3c400c4591001132e1d1808113be03dc7198207099601844518e991d263a847688eaa899702042658e691cca398c73780651da3116412890f0899705840218ed51da2132c7654eeb83161564293883a914704d40b088a298ff31fc0944ee9826a383a772c085049e4292771c18b009e01fc20f855c9db703640be81b495df2bbc0be81749613012c584495980960482469c46b0752100a1c2c38507e6004400b87428323064455588d3031e25620c8c191130e063448d41918326064445144b9880e12e276bccef044d3b4e33c86109a3314e42aa4367868a0d9c68c8445072120fe41f807487f7016c1fd81fa9d93016c0fd4ec7868e0baa75ac1f10aca3ab617286790afd3a2e08b8a7c876318e42918527076221824e1c46d087922ae4e188ab09d6229a741c9c913ba13b445949c389f213cc4e14a49915229225dcc64717711ca6299815321ce1ca273dc0d9035d39b61b683969c7b0d3471e4e57869a07c471e4e47863a0d3c1c84e41862e41e271ec31712a938de22d90a49bf3016c7194df38b2616147e74ddb977e06b26ecc17f21a5369e14d84910e461bea529c15314a601ca6c8c45f073a0fc26bcc0e502a535561c1867a8c3f050409d8e6485ab0b5430f4d4983b2359a0cac195150e01ca680c5b10cb533ee31d862d0621328e2698682979702a413e4bb7869e36425bfc45919f527ee1a689fa83cb17640f24b0f81da35aa212c087084929d6030910c801b018400641c3827633ec205903f24de005400281c294cb35241bf498f80b2418408e48c983da34da411c04b00fd20561a988c890172ccc65e480386a619ea3f9c05907a91f8e11f833e8bdb0afc07e82d88b871274258c0ff0961144e1428c3289eb159465144ef859a0b2c32a8d011979122e7528ddf026e3b72179c0cb019a17d2085cfa9018b3d3c0858e4c80d3190c2e8806906aa07c43f940698ba203240348357014a07b46f94069819203141e58068818b006c40b40698ba203240348c990c220ae428785550aba0684817406981920f2c0648ba5079e144c179802700ce01a405b80c5024206d440188150036263c27a4437811a149a179c0c9174a0f3c2e88b33077617b417986390aca122c72e85270fc610dc2a280cb030217e4532448b87fe144c24585c316fd0bce41182f30192174459983cf174a0eec2f684a90a4e10dc72e86bb0ba215fc2a29077019604c42fc8b0e85fb3ff47f9840f1bf10bce2e8857f03aa208c27780c907761aec41185d11666092406483cf174a0eec2f685130c8614f41ff880b01ea03b407982f302622bbc339863f05fa0c1c1848f091fb63e3c7ec8fcb1f863f4c7b883310a32162453a480b81920eec41185d1166609242bf83cf174a17b4016864313be202c3178635162e2edc10f821317a12ede71e86c5019a17e43054b17a33a0c3a405c0f701f2201e2e18b1689df202c40389f309dd2c3e307821f1bb117b601c8a5b011202d405f8b0e85e71f8c1798178854f0a9c2f6860e85e70bcc0a74ba58ba24212411c0c90c86208a012c34b011602fc06086c5004903262e8864301920d5c59ec1ed0fe71fcc2bf472b8aca1aee32a820d1be915a606980aa87d30d440d486ac87a3050409a8da68193174430885d1019234dc109872b077a159432a8df481933a0c12380c90ad2078c10382cb03a5032615c85d11d06310439580c907a20ef4123864307d2043c25e84bb207631e435d816d0aae149c59e8d5500712cf659e888d10121dd259ecba50fd21f2c59e81d513e52e966cc8872967b1eb4414885710f210a46bc46bb8cf605dc86a80a087d3174474182b7054e032439583d1077a0ffc59e8ba509a61aec69389e1048e170c57a8bbb163a2f045c88b7b15f610a41f48f988d7740ec35d4ba5897e18bc31c863d0aba15fc0d08213043e0dcc1864b3d8ba2190c33d866d13c22eda064ce83048e0a9c15c82b70e560ef41e880c907fa1aec59e8bcb021e12f403f8737102e277c5d2803881930f441de80c30192277c5d280c9077a0f44061851117351aee2fc86ba9bb30c2c109857f1a6718ec316830e97970f446c64ba58ad2078c10381d29013139c27d8808952f23c427d8ac294a7439c348472b8ba21cac308459b8b3618fa0bdc351035205ea395cd33174a3a0c54b84d30e5619cc15382b9056e1744321855d03420dcc6ec857f0c76)) (q (ReplayFast.packedGroup 6 0x1eda064c33312ea062c05f80b51932032425981ad0d360a54435867d06fa0d2c40c837f10661fba40cc37f0f650df619984b30d36326405f80b5035a0324435867d052a25d40c5801d0116363407c837d067e206441988390f2920ce046808b06fe1fd43fb87990fa21fec0ec8c7686fb02fc05a84b3035a0ccc34d801d019221ac33e8c991b1a03e414a8efb06b6062c1be837b0f650df6419837d0f3119f6044808b0cf921ae00e802f1b051a6e05f80b5096606b40648333003a00bc34d81fb06ae316a34dc0bf016a12cc0d680c90666022404582730d3603e40b68efb10721e54828879690731f3c419c2d9057e0b6c0ec87de90331edc82887d48d373264045808904e602fc05a84b3035a00747698d8c8b97140425f44b3856e032400e802f0666323c0fd8f0e81932e942e880bf016a06b464c833312ea062c77686570192184414a83c506fe1d4c3fa87f1093b13cc35743338186030405f80b50062191c38a886b035a0d5441c849d0ba20dcc199867a893b25d405f80b510d606b41aa8afd022e20e464c80f91e263bb464d849d1066206441b85cb18e61e7224ec97510d602fc05a81ad06aa2bf407c8eed0d361d8424e84b28d3713cc34d483992ea21ac05f80b5035a0d5457e80f9022e3bb44428c9b0b6e1dbc42a91891071326e3b3884f231220d2442c975017e02d443581ad06aa2bf408b80f91dda22143a987f523121fc2442c86b017e02d40d6835515fa03e408b81f703163bb444288390ed21e72442cc9b0ed2221264dc74d19364602789c7151dda1f5c3a891890fb521f677687df0b6e1f9a435ce3d1cae07544358c2710f92bfe77688850b6e21aa3d1ceed0f5616dc3d14975817e02d4016801d18f625d40d6811d15fe3c461a68e409e1f030c060860f0dae17e257fc0bf016a25d40d6831d016a25d40468525005a31ec3a786ab003a047477687751d4a20c627384f3106125d663d80c1017e02340448031005a007429381330c5e18e431e8aff035200941b98f0f12ea19e42298b170afe0f6a787c0c1017e2bfc0d48031003a00941b9808d0a4e18f4317802d02660c641874f0798f60224016801d1e0b047468881209e0702246884f0186963bea6c1c2ad03f52bfe06180bf011a2bfa6bdc3451af532ae2ed90128b970ab46c18c5a864f0c9c65545638ac6178411a85ca98b702240458c5a9dfb0d2c6314c8d8bae3232429c7db046a214a77dc2c91af53bde1ab8c629de3022c1648340992702240458c928e0f1c1c3734eef855a09ca776c32111193bae0ae81969dd3022c77443ad869e0eb2774c345067d1c5604583470e293b8e3d58877046a1f9a76ac3310fd12a2e54588668d7b175c35e4d838cf2360a756c62d0c623ab2661c2ad16b3175430848f191e22fea54bc6410c8a191c5268b59169d290e06c8c2a945b102c5164a3d8c8219142874a398cea1842516cee31ad923c62058d6c9177290c51c85b114791bc68c985a087170e2c37888bb020623c4321890312cf330c2b948f18c82242245dc6410c8e28b4323889589e622ea1c5c6450c8e284c1c586410c8a225427c8b28912b1914478438b8c8a2c7c1c586410c8a2a5c594438b8c8a23c444a86f10c86189431086770c82191433a8139028605145948b211c4e22a41c58b231aa6320c6638bfb034e05f4112821d044609d46df85a107f20a2c667438b8c8a190459486f1071522563228647112a3b54279896701fa284a771c05b168d3b8622783da85bf364422482de9dab19043238ed49db311245f94ed5945a19043228b29020a25e2742c04f13352d1e321864513352d1632186410c8a20ba59dc5b1123d264646181d9124125c627584f3122925364b88103129920be5a08b4f0b562d1a409c6430c8a204c2d885b71675204e3218645167e16b45a2475d932216ac4cc46f18c82191432386f1145a3a1459446f1902613cc32186f1120616dc48346f1902613cc27584d30c821914480875b0eba1bc2409c4d30c8619145908831105e16dc59386f110262c7a378c6750de13b4628986088de31844378855c9d0b040c4844e7789e6240a5acc1031265225632286471176225408288f092372d6448d4e6f8caa0c52734c3230c2939963229012875f0ebc290814e9cc71914717c30d0622060c5e881329c4f07642ba424184820d02467c021119d379e02880ae9bbb07b46d9c5d90afd144e23a8512956b190c55a84510bb231026cfc03d2201350633c817696e31914464c66d0cf515a602485688b171764464450396e2140c2c54d1581e2148a66fc31912a92dd633b817496e305842c5492996e224a426d8b4692bf18bc5ba43858b120e123ddc4671a811b5e18e868d841a08a230fce171cee0574742458b9c5e056c713450382be3bda267c7bb0f3a076441a44cb852217d223ccd15028e04ec76e417b831605ec25e855c87d7039c0a9419d86a205da0ccc1cf048505ee0c5855d02f60fac30f8043095a15241ba84cb033a02042c587cd08f2133c0cc86d10dae439c8bd85351af2025c28a84471c3e140c2248ddc8a070bdc22483611bcd133e6d9806508b2433a23cc3750a92010c0cc86d121ce45ec04b8447089236b423684410a2a337c6cf419d8a920dd40bd80430c3e0504267819c82f7062c30f83750a921574280850302f61a3401e81990da2) (q (ReplayFast.packedGroup 6 0x1734016801d02b2053408d811d03ee0f2c83e816702c61d64049874c82c70f2c28a8163031e05ec72b849c82f707dc3d0817b0f31173619a8afe82c706340b145c9811205cc3c78ee318a50cd619a800b011234440058089066a05cc78380c9005a00743de8ef718c604843ca834b0f621f1c11a85c90f860f2c3db84290b9a21a42ef8e7d0f8917263e38eed0b7631cc3da83bf0f6d0cd619a80c90f9d0cd600583351e0e172430d86170cfa187c34d831920f11a6e1a9874d046a1daa30fc00b0112063430f83190a05187e0058f070c3d19f600587151e0e31ec3eb875101fe063430fc3191d01185e30b83348c37002c19a8f0718a6185e63d87831dda36c43c245c99e221df462987150fa2187c30b82350ff512763fd87f50fde133c3e843358016326419a849d0b92187c38a861713f61fec3fa87ef0fee31cc3e8461793f61e622e4c00b19320cd424e8715011a187c33e8617137e1ea43cf874d0b921e5a30bc6170d36186a30bc08b103a1f543ac8617029a063477a469b8112024c3a4869b0ed61f940c6814d1c451d26044808b0ec2214c0c68e2c8d37024c046808918e610a43a8818d1c6119f63c3877b0f121e043c68c730eed187e044808b0baa313a30dc08d109e1f7c3b388630b9305340c684291df1133e11a84ce893b3264064800b005a007424e433599320324005802d003a0cd424ec11b03ad0cd62e88c99001607dc24e87930e2a002c0468335137e1ea43a687970852053464f8ef9031a1bac3cc43358e2a002c04680890b92185c04983350ea21f942148e31184a063437587d0866b002c044814d046a0cd4711876b031a1bac3fd46178faa08d441245c98e2a022c26787d50eb205346488ef5031a1bac3f744cf811a022404580931c7e3894214814d0fc9127638a808901161d843c3881d0f3e024c4298e2d182e063437587f483af1ef43bc87b70f8e10a415e41018ebe187a064c2d300163bb4016801d03ae31ec064815902360af4080849d07960efc3b385bb0ead040606480fd1dda04040eb801d005a0b4c0ac811b00160af430b8c7b00163bb464c849d09f2133c426885d0852207a267c4d30ab912763b0875908521daa15ec08d0112254414b8ef902c238a2064c00b1dda022406482bd02e6318c07c834b093a41443a8449d9dda002c06482bd18c60d2c044817301f2134c27c855d20a21f7215ec74b09ce1e12064c10100163bb404482bd019205cc8038d9903aa3b143c542bd8202002c04482bd019205ca212c5010ab9032607c80c8857b3bb4044808b0f1225b4803877703aa3bba0ebc2d3003a00b409081d7001602240b9874f05b20afc30e87d705b63bc426741d783ae3bb4005810105a600740168121011205cc3a78425057a1d2c2798782884b329c41b42bd852e314c06180c10112171c73582db03aa3b142fc41d79dda002c0eb4297811a02244a88e748203002c77682970202075e169801d005a048404481730e9e185a080ceed020216f414b82bd03ae185c1be80fd078a1d5a1bec3c50efd0cce07e8616857b0a5c77681010b6e002c3b38617011203e407e81730f110a5e7768657052e20c43ad42979dda04042de85b7052e1d9c2738842852f0f14404875683af3bb408085b1001602246a0817318c603e41a582d9057e0b6c3f08eb110f90406776876f0cfa002c064808901f205cc34d40c98c2e3bb2005c0c900163bb43b7900b1089002e19980c9001603ec4ba8eed0b6e16f408087671022075c1df883483af2cb4776410187821d5c40683cb093a201207dceed0f9216dc2de87c307821ed2005c0c9066625d40c58eed011a0224016801d06fa002c3e487bd0f6e16dc2de85b10f861ed43e285650f8e3774214879501f606a408d8779078a024c3a78e1481f71ecc14b8818801703244ba818b1dda02fc05a82bd035a002c07c8afd06960d5c07d85b70b7a04043b487530fee1fb408183c50fe104063a687a30f36040c1e2879c81f70234044808b0e921ff43b78855104e1f9c3d5837f020203ec4f9824f04aa075c2128e3e8017032415e80bf016a06b400582d9057e3c0443e400b9dda032415e89750316002c2e4861b0fde209c2d888210aca37743b489be8c373bb421487fb10ee16c4437837f0aca0a5c6ee87a88b933bb43fa88550b6221442b28ddd0ed21e7a005c5c9057a3bb4064808d0116186c43b800b0b620834437461b9dda032430d86170cfb139c422461b9dda032405f80b5035a062c060808d011616c430d837f0ff215946ee82bb0f323a6c7c3816d046a3bec3e8461b8bfe224a2e4c0c9057a25d40c587530ede1d843ac876b08520b641bf861b0bfe172215ec37d03520af433e833301923bb43a783c50d3616f43ab80fd0efd1a6e3b780fd0f1d19f600e802d06660df40d4811b12ea0234045831d1ce63a4c751867d07120e3419f8e9f06621f6c3ea84290fc919f60448e0f011a3a8c0458e931d32324c12887a90f3e10a44df42bd803a00b4199837d0352046c064808d01120af43b788270f1e03f418e8ea30892383a15ec37d035225d40c58eed0b6e1d9c3c4884f01fa0b6483e82bd1af61f7a1bec0c915fe02fc05a81b506fa0224259c5d9176d0df60648eed017e02d40d781b506660df4259876520162102259c77506a2007427c8eb70c2d0df63e087c90912) (ReplayFast.packedGroup 6 0x11cc20e85170b02100228bc1bb065e42c43e68e1908b628640438594885f051c039400d801a0fc21cac42f08b638641ca87a11b150e5621784571c2a0e5470985171c2e1e9620e8a7e8a2f10bc22d8e19030e38440c28e01030238145f4854f027a1e9463f442f885e145a3d2c3770ef5145e28b8e09067245aa3d1c13d1c2d1e76391848e885f16041ca8e13085e362c20d83951c260334200442f8b020e5470980cd080210bc70b879d1c361e9400187a2885f0e5420c8e12872b145c70487a91b16102c22c868b0b2638742178e0102fa381470180830a2e382403181851c321ea46c5840b0efe17ec1ca47a98a2e382403184591c06020c89690f50f5211642178e011c06020c28b8e0900c605f4702912d228e061470c80cd019610143bf85fb083e385c26083f5187a16042fb8e1c885f116428b8e0900c61eac70b842f1c0a380c5f48083225a29d487a813b1b16107c3d4c5171c1202e461587a8885f11640c08e031c32133421747ab88b213142178e028f53358470347a58a2e382420b921513d635ca3d1c79d0a2e3824031833921f9073e0e7824a8f43145c70481850302380436ad2031c09145e28b8e05002e06046c58e031c32020c70782151c36381c020879e8a2f1e6428b813b0ecd145e36a8e070f12362c0208e0f05f2380428b8e028f3f105422d91008f3b385c60f814702fa38123cdc13b0f331e246c547978432383a3cac5ff053d1e4e239840284d3103c2c482688f1f0d4c83c478d81ba10ca3c5c21b0ed638323c4c21d1c1d005e53c8e17009e386c06c807f0836005c70947878cae14423c2c60117d51e0e0798bce8f03429c03a477f88b649423bec06701b603423bcc08522590f0e22c845708b611747098e151c32387404688d30a260f0c7064775a14e080a37fc6ff17c91d9e70782f91c011d0e2048e1a87e7162470d4017801603643b3806708b201941f98011002e0e7470a87790eea11bc3a185891c120a3c06881811c32152c3a2877a8e8703643b3845907ea1314700817d199e0a3c3a18e0887e70fcc3bcce1d0e661dea1f9c0d90ece11643ba83f307e2162426284c11c12380470c828f02fa11d46674775801603643b3806708b21c448a390b10e3a1df43bc8e0d0eea1dda3bed1470e3a1d9c22c84751c32152c3bb877b9c1a1de61128e0e8eef180c24a47758a9638640c080d105160a3c7058e09037e1624197476b8e66386a3b3c40b080e362c53c8e168ecb093c14d476185f2383a1d7c46d075d1d7e0428d5e8eb7414c10141b98bfe16140dc83398106380a0dcc0630e8634bc89e81b9037e381c1268e0b066e2a6419c8bd88eb3088c70747578e5a1c82373c2f71c1d1486001800f17a90f0e2c0818108e201b42ce8e091c36002c29080d101b2362c20a86e707863852373c08708ae338a290ce1b0b3a38242c0828b1c1602140df91670e861b9c39185210ea7115c2caca7f1c2914860c08471080a15142a4860308ae125c70a84ab888e39621e1c59d1c121f341d1846d180a300c25583c310c112ae39c8d8b083641121e1c3e50b2a01b41d1808d07860efc61080f50a4212aa39cce01183e430a399c5830812180422c873307e61c4439685e88e6718042c184590e661ce42f44733802e00243008733053609342c1840913d643d403a832f1b16382410b8e07049e1d1c70547338b06180422c86f30e6617a211dc40b0f76382411d86d5842a383a11dce0d1c36160c205860108b2381c020807504761a5c34c86d50e4616fc6e0849486270c4c709474f99a6478c604474d85ca41e402b811c8e97248c4c68b430b862e0a3a4c4f309f22cc2281c50319411a6e7958db9027e3b0a33ec8ab1d05187e0fb88fe8c37186c30f893b020624e230fc0fd01fe268230dc8a7111e0414452461794d626aa2e6c4590a9e101c24a45c99b0e35b42c98d0a8a13016c1ed44f580aa190c32283a31dc112762a4850886fb104c24a914900e50cd619a85850b1235c219acd0f0b0633f215ed1b109210a5e02a8b46825704ac006825b802a0fc211ac89b12d6040c4a341f79b12096c4a741d78dd60d4408f416781b6058e027807e829b0adc11840c9822e032207dc20d045d03261aa8afc80173bb4044800b01920cd42e680fb029a058c3de87c90f8e3c1c2d881730f8a1de42b28c531bba08d43ca416381f6173419a800b1dda0224016801d02c63c1c0b388550b7a16c440688511a6e35041e2811c82c717340fb814d065603ec19a800b1dda02240b98f110b9216c40b181f109ea19e42eb82eb0c7a10dc3c3879f0fea20740498748829b03ec005814d0e2a1f6c7838f031e221dec33e87d0829b03ec19a80c90016030c06080890f7a1ec43e38c7b1e0e34743a78779052e314c2e385f51cd503ee064800b005a007428a814d03ae1ec407d8efd0235075e0a685cd066a002c7768089005a007438a87e70fca16f42d887d30fc207c41e08d370faa35041e284290ef6047415e414d8a2a05341be80fb801602240b98335019203ec0eb437d8016053419585cd066a3bb40fb85c90b62058c27a867902f707c466f4163811205cc3c5886f190e1e920a6c3350192002c044814d02c61f24688878e82c705342e680c900163bb4044802d003a16f40b18f0482cf07c42e6416382c60f143da4163822e0df20a6c0f90656)))) (q (q (ReplayFast.packedGroup 6 0x440487a8006803306e414a80171b1600641478e1d00d608ec709406b80d600641478e1d03720a1c70580171b16386c20a82390416381c436826880d700641478e1d03720a1c7058085018201ac00b8d8b080a08e470381c50ed6384c70d81571c3208440ff4157802e362c097879f0076055a11cc08500be010403a868f0d2e45e437c82390eca178c89d4269838a005c6c58019050e382c1478e1d018201ac0978e150b8e016c01c83a11c26103c2c1820b15c9006603581b9052a005c6c583951c36002c20a80d10032384c3998e1d08ea11bc70c8e150ece13342cd8d91000a1c4c34c823c837306e4706423d881601d20dcc1b91c3506ee39a8074837308f40dc800b072a16142c48e1d1c260a141b441b98372005c6c5806d1c26103c0358e090376381c10f8e0e837733c40208780837306e470e83950376382413484450f5106ee106823d0372387400b8d8b072a09a42228e0b22ce43a4347827f1c26119c0dd427f8d92005c6c5921502aa307c1d0841907f909a600b8d8b08aa06ec709846b10b238520ddc40f0d1506e600580171b160e5414280d108aa11cc2378e131c2a339c38890b10546010470382131c12005c1348d8a82af0e8401c40178ef60a340978395002e055a058c459081216243bb871d228e43d423e40179c36005c709845908120e1200bc1bb002e38140318e1b0c0602c413f8e17083a1d4c86286f923f2384470781b90446387428b8e0684ff02c400b8e0500c6386c301800b00ce10443bf8e1907ca01f413f845d08ae387470a82370b2a384436e872084ff018c3a240b19c36021c058800f1c2a0ea4235827f1c2e10443bb871d21ea25f4197427f810e1e9470a41bb86721d6400b8e050a9e385c2a68e191c36381c0dd8be1039b1f3470940199c1a180c239846b1c3a385413f81c5039a381c00c8e0a84ff11ac70a812f0f3210540438455220200ec1d0903a83ff11c429841db93d643d40ff4157826638020aac7a1025f380c13f8e1308b2020c0978e0902aa055c2c0916a82ab0d7470e81551c02020c13f8e1301c2009c0168395050a076c068877d01ba362c702813b08b229d20edc35d1c3a0554700808304fe384c030845508de11d49298e151c321c4c1ce84cd0e860fc20abc27f1c26116470681571c220d7470e81551c02020c13f8e1301c2009c016867f099a3864672823682af055c01983130526076c3cd8e0a82af0d7470e812f1c1209fc70980e1006a033c148828b1c22382c19881570f860a4a1aec27f1c26119c0978e090b26020c8b5412f8626020c13f8e13025e1e2c70e412f8106055470080610626163481f827f1c2603845fe8e1908ea04ba189c27f0f69076e13f8e1302aa380404180e10cfe131470b84cd1c3201848628535239e439c0ed835d02a238141ba81590d4d0a4e13f8e1302aa380404180e10cfe131470b84cd1c3201848628535239e439c3728331243e05640ed83750d4e3812146c7891c110a0634a921484ff055470080e1006a09fc22a847108d6386470a80870cfe130c70b828108320ffa140c27f02aa380422a846b1c2a021c03090c50e5a11cc70e85811c3617f42f4427f806a41140aa840504fe40fc34a841b1b16485420c8c1e83ff01d4003c00703fd09fe20281551c02038401a80270252100c2c0827f1b1604ec70283c30502083470442818a4245aa13fc017083a1e8c702424b882a386a11ec7971c1106fe06e86d482af1c243634155806a055c70e81550f6e092c0ab8e1d051e38241458e0b037e08f41f9832e847b092c0ab8e1d051e38240318e03052238441458e0b0662033c04180e1006a1b7c87a90e70f8644b20aac24b02ae38741478e090516382c0df82911c22033c70180f501e63014601858102aa384c3e28293065d055e125828d1c1a09fc1408e0b1c12055c36f823d0b02459a11ec1570dbe092c1468e0d0502382413f8e0b037e0c4c12580cf006a100a0abce0304960a3470682831c2209fc7058331050238240df80cf01c200d48b290e7047a055c2e387c0851b0a3470985ff1c12092c06780350416100a146c5ff1c121b9c6c5805f1c06092c1468e11050e382c05d808301c20e5423390c517de1be40ac876106ea0ddc0d68e048ec31e5470d46e79c06092c2ff8e09051a38441438e0b0662384400b8e0506ee06f410b8e068bff11740318e030106431437c86e71c221d846c580171c0a47e42ff8e1a8ec3380c041824b019e00d43b08e130b2645aa3b0c403208a16042028ce28dcf06e470d424b84961b9c708424b9c0603cc070803306b61eac3d99091049611d423787bb1c31092e3d990910f56380c1ad87611c1203d40798033180a300c3de858102aa384c12587c581c200d4198875f0f87055c22f87c18a2a053c70a47bd8bf21eaa3ddce1519ae0cc412547b78f26384a3dac4591c251ece3d58e030ec23824031808301ea03cc6028c030b1a116422b8e131c2a0554469424b8496382a3d5ce1d0ec238243d587b18b0a386a3d5c35b0ec23824079803304961ea6705845d0ebd092e1258cf304891e2e3c58d8b0816425c2c18e1a8f370cac125412f872a2ff4094812f1c3213142a28e170aa61e6c702459b825e41046c84343859a0c0c1a145978b2e166a1a1ccf30e8e0d0a3d0c39502651656202854f1c36180c25584968a2f) (q (ReplayFast.packedGroup 6 0x6c405473580361cd2404c01b18cd201600d8e3283f3006c0fc480380362e6a162c01b05891ff600d89de8737006c1cd47fb80362c1a35ec01b0d791fe600d8c328fef006c61145998036166211bc01b046d1fd600d902e8fe3006c80a40d18036034201cc01b00711fbe00d90088fdb36c450047e79b6223620e6c5db03991f8621487e119890eae32382c107551f9621490ae8fc317f48574799803627ba381c7030f31075e33c81d68fbf11ac0b583bf023d0b1e00d8113058d1e0e3c1813280370c8400d47dd863a08ba3edc5d3020d1f5e1a88874837f045c0df863d097d1f5681f8b7e80db11641f840678bb2399200dc8891092328c00d806d00ce108440b44838d0a3fba013c035004e1e842418cde8f9317f43018fbe8257280c51b40118742106c05e9044801b04ac008800c8eaf02fc38a83728bd31f243ab845d0c0217a23e9c4570892123c8d880988563021404080871c7d09fe158827e8fa319b431f87cf8952129c01c47c988ba180424a47c78aba06042aa47c58c9634023e1cb350f832e745bb84d5169d07fe5a781ff14991ef626c8a4a8f7712a407b47b7811634823dac08322751ece2968ad28f63013c1ed47ab8672227c08288c08f0b11743c247a997762f0c2d58bae8f4b27a44f885ab13c501c601f814100e11c0e4c18ad909c22392157c2af0e0636423d1c61108a6035c24047a1863229f23cfc32307d11e6e31e84a3094a0e6c0df47999306242456884f716c9120624084528f2f02f406681ac8f2b11bc220478b88de10fa3c4c357133916a61d585a88efb081c116477b89da170a30fc2ad07b907de0fb861f12e603f4510476b805a046a3b3c3570cee19cc33c80d908991d9600b8fda81ff1d944a680ff01fa287a3b2c8fd1142041446142fb85f624ca31bc2bf1419073e31886290c6e18f40e7453788ba14da157c45f1a5107f615781fc8ec3204c5a24759807a01d23a9c2831bb11d0e0ad8d78804b00c4012446b82d611aa39cc62b0c6617bc2d284730cda416c26580a08e6b0d2c7254733859a2f42396c45d21e119fe00f8bb0804b007401244d78cfe135a389c2cb19391c4653f84528e13035417746ed80ae41ba373c05902351b961a5835714b91b7e02a83a3089e0f5a36ec3810cf50a2e14584308db318bc68446d58ba217ac1fc8eb2821f045408785ce8a0b141444e46cd8baa3992014c0290bb6268a365c351056a06941cc45318a6210822c7c1810b1d167e2b28cff0b3e0a3c364c4750be91b1e1068e2a8d7f190c68b44b1893612c2353c5d5209516be2d78d1a8d4303fc36c469b81fe332a349c5d9069e0aa4722423b869e08ea345cf951ca609447d6468597762f0c2f08bc08cff19fc2718a9e8cff19fc27384f3158519fe46b84d911b10e1e768861086f30de41c38ac511e6139458f462d8632047a303c0dd036917fe7908ecb0276371a2f1c2b50731167602b822c8b3711d469a41c388b2070a2cac13b1361164e303867a8a8b0b341658cbc8a830d742b790670042046a29ac0dd1bb50eae1d590448a430084019811c8a2f02ec349448b806600dc58d86bd07b111fe1708c0a846b08d423f80ff020a22fa23fc8f701fa286a0dec331037911f60bb805102e911e61608bb90dd911ae06a844580a202a2216c3ab07fd06460c881b11e55005e00b8add085a16ec2da8ba2885b2b745d6857115ba2852003c113000d0ff625186ba86a7175471a42eb86a60b1417543f3869a38f402b8e4087870d5c0ba43a98afe19e44aa43959f8e3e4c1988f0c870b38f45428b36862f0d4c0f48cde83eb0d341608e3d062e469c1c8400783ea001a1b4c63f1cde03d4099435d806a008c08d4339867203fc081894a867325bc07e8a1c865f27c44ee848913790ac623f82b109e613e458f432d92e21a12189c08d08da30c200cc0191c9238e41278e4285f7266407e8a4c85e319e41c842b188fe2d9423f84ed16510a4e2968b78851b0d141c9427f84fe246447e84d512110a1e24582871cce05146d44287827e04e46ca427f84fe258c479427f89d63612134c62f0c7a0c3a125c3510d9508ee158839084730204128913c841711e434d41ff820a12d20e6c64710050716337919906e506fe1aa85408373061c2a241578c7618b41864155852230ea097c11f14d1037e033841f173502de22d84490a32054c3669091065a1a842168009012d006600c8f8b04a63d2a00cc25504a23d1200bc9ad15ce29c4578400f80aa38ca001c00302aa380400c80171b16003c70481bf0006006405b80170786037a007c4591c26116c22e8e191c3a16740ff400785863b1a001c0031c120ce400b8d8b003202dc05a812f180a300c70782f105f6001c703804104964402003c1c50dfd000e0aa8e01002e362c8618155003202f400b8d8b183e0d8c709840b000e000c0078b7d00e901ae2c083f48033082c705808b02ae01ac709806d0032382400b8d8b00be0e541d081b9225a021c70a846b01a20a2c70e81cd0b021484108c40514fd073600c8e090f6221c20dcc06b1c26073482281cd00d6384c2358e15010e0ffc2c081b88417055c00c86bf1c11073600b8d8b0032382420281da8373055c00c916b1c11055e00c8e09002e362c0aa873902ae116c70c4157839a01ae00c8e09002e362c205845907e61a2a003c05f225a) (ReplayFast.packedGroup 6 0x6c41e789830afe059c51286391a6608241078317150a0e146e7807f014e148c105891b1e32397c17e8f3902ba2242107c10f0ba215fc31d8639041e195c03483cb023e03da2cbcddf1d4a050479544e9841e03b43744439877600e2107c00b07761af20c8c657021e002c32a8ec50aca016c288898303220ef46fa820f042e29dc2cb4191821e303c087856507761aea087c10f03222e9c5b6892309ce36620c8c7730f4610e408785ad09d2204c5b48869198620ac280852b032216ec32e84e71452273475c8b6e8b7723ac45f88ad120a24940ec89f3118e0b2444185e7121913a62dd85ad0f461dcc274810f08722da44278acf16c62382427c00b084a14043e3879707da109430785170bf11e8e08787a316d21974420c8551cee2c82091c1231646139c47b47a38b5a043c5b487a316462d8c47b47a396d216b432e812389e6136448240918122174c09187a2904324548058b5e8ee71dcc42088210c961dcc360892289d7244c27588f490431dcc0878ba68ee7043c2d6887112551a0e5b4865c8c6f13e426f89048b9f0ed440144e98872173c1a2836509d1173e21c810f001618dc410836b06da0c7415b835307d235bc3b986ad03560344307859b08de155429284d30b9e3c4425e810f0d05173e2aa84d30d06173c42785ad0b76257452f886f0bda281a341c74b0b5a1a0a3b9c2b71da518de21c810f0cae1dcc410836b056e18dc78889fb0c22174c2fc847508de4124292811704fe21d45b68bab17062e5c5608b0c90eb16b45b98e5b169118de21c8353056e20841b58773021e2da431b86110ba617e423a846f0d0e21d449186c1172d21d62d6886f10e31a0c27384f916bd1a0e3418b7290df231c456890d11d631cc49246378cae10e4087877310420c741a982b706d614343088ed30ba61ab42fc8ce508e6412431b8e55084202ac1cf895902f118de4348636904310e418e82b710411dce3b9843890d316b42dd88e110bb402c567484f95c616d45d3484b915e11b462f4847961e0c2a23ec47d01560672421c19f0725208676983908b9f002c21285cf105518ce29a831085a302e416845cf83560e2411b860e8b2f19143f7880c8ad715ac30743718cf2182a1b7c36f06e203422b5c8cd1472165a29ac2c105ee04cc07682e687fb18e42b584bf04af046442e41b380b212fa0c8c00b0ba615541c3855c821f10e432b81b304ae043c0c888690b9e138c4104191841a1954425410f85a6095c21c81b30322195c2e784d3021e135c32283fd097e0d7402c86bb07ae18cc2e98534821f134c106800b09ae0ff425f810f10dd1a8627d8ad28b9f095c341884687630ec445c84e714250ec626c889484af210c21c81b30322173c32a820d04ae213c1d888c5145e2884350894e909f10e410681b30322173c421800b054e095c2cc8425145e36c4510482781fa063441345359ade15743e38534908710e410682570366064415385cf0caa002c42184d3109e0ec4278484f8b321572421c439041a095c0d981910b9e19544278843076320ac21283b10d39213e21c820d04ae06cc0c882a70016166421288438d06242c5968b2a84af17ac1fc85a28367083432a800b063a0adc1a986d701f601340d98877148627ec0fd41b3809a0c7410686550676210c43b81fa8323195c12b81b30a22260c0c8484b85820c6443a41919096213c0c84869940216ec513484b941616ec52045cf841a195416083190b9e0c44438830c8367095c297884b1b8228bc42783190b9e06cc4bd484b946e213c18c85cf0366261a0c8c3190321095e12b8aa11b822aaa423cb6d0b762b4a12bc2570a5f14bc74a8b668a5f137c29742578872095c341890b16ce212c42385fb10d121de01982cb061a213418848758b9e0c341888b37030646f4511487183060a9c1b94869832621a23dbc7b701a121be35d83a11b7d10e621c886f0b6e2de2437c4390b6e1a0c273893490d711d414280d090d325b42a8837f08b644f2431d00b164d2176088803890b306ac18e82b5072d0a361b2828c90ab139c26c88f48c6f29045a189230c6e2a0a429c4e712450ec633686450a020efc38b86e7076203ba428c5390cc9095e12b8840909f19541aa82c10016009c18c820d031121361b6813290930d9418e89768b3b167408d45cf950a07bc18b83470c8e0b24337800b0caa0834188867f0f32173c50b41b38676083432a800b05820c5c1868311166e060c0d98373237a0a4407d82291bde456c20e839b01da0402421c2c11e22210c076831090870e6c71e484196ba402c48948398356178a41bc2c30646205241ac34d1cd120ce1ab80a502ed1e6e3cd84be90630aa476b8dbc87df01041f7482794ca05a2412cd150dcd0abe28c82ae9043282445b84e71401207e57088df09ce2b3240cc4e71579205e11688170451059e11681670451205e06d807e87fb18e41fe45a98c7218f42d44813822e1e822e2c2b50b891ede0d5855c815b035c056401b80361eda3e8c01b0fa11f3e00d87ce8ddb006c376479b80361e6a087c01b021d0e1e00d838687db006c1f6454580361512175c01b05d50c4e00d83128917006c24545cf8036173a23cc01b08f1003e00d800e8dff006c37f4811803637e20aac01b02a9203600d8c208acf006c2b345c5803617121b3c01b06cd144e00d85129017))) (q (ReplayFast.packedGroup 6 0xb161dc82c489bb1f9c27b84dd12111f9e48c84e516c91f662eb81068f931f2480086011f791ef66f1840b1f9d0a4e1498b9e8f5744ac4f347a38f46134c53184d68f470c8c83d850f091607d61a682c10caa07d41b6820d0c651e6e2ed844c8f3324dc5d0818f13391e3e2428b1885270a4c5c742e585ca0b9c02b81b689171a1424547879262265c2e18b8a8ea31f6427387508ee722d427389d28edb214c5b6475789f6138c481474d886a155239bc4a1087e0e8c29345358a6a1c5a105c20b097d0b1616282e68e5723a427188d486731eac19c88fa891717bc7ee402786aa009a017c02f091512e620284b883af19cc0eb42f389760bca155c0351a4d09ee339867104fa0aac13d44798c8e11e2370c2c10e99037e02780de86cf1c541b3448b8042122a25cc415145912d609189288933035455a446988b212e20fcc1f9096902ae064832308d202aa0e7c3230f1e046441b82a9039e363c24c45d58baa041a0e7c81503d2089c677807f196e02ec0e7443f98be212c21f46d580b20f6a24cc1e9093232da360c4d70a1e3f6a1cdc63d094a128c1cd82e888d30ee4234456ba09206bc06c856b045d16a628084250b3e15543cb869c8a6b0efc28843fd81821d5a171c3fd05c5132e16086550632083418683110306132a171c2c10caa0c64106830d0622060c03b82e309970d3429a42e38582195418c820d061a0c440c182e3068e14d2171c2c10caa0c64106830d0622060c0e28647237a2cdc1b980cf0522132c29a85a905c6197c32b84d30d7b12fc26b44cb86321ba44118226879b032426542c5879a0b121fec0770cae0ff41608655063208341868311030614d41a6834706aa2cdc1b991bd035a0a4407d8def083a3f6c31dc4d30aba09fa30bc27f0a1a3f6a1fec3fd06461954160820d1e220c3418881111099179e191834d0c7a129425187988b7b0f1c1da82570fde172a1fec07707fa197a2b6c0770cbd0ff626986550582083418c830d0622060c0e28e630ada04cc01683fc8b7701dc32d45b583da0aa411845b183520672055c355064606a43eb846905520ad401180ab02ed167e28083bf1a32317c1da843e89f31ef459384f3120d137e26f84f90ed9137e48184df122515fe1da80388a7f00840ef8bca89d716b448144e999ca37c226cc32d0b5a1d2427544cb822e1e6a234c4b503de078423444b78cae09fa25ac35517ba0bb408982c488d30d5416382c505cd109e2348426895f176c083449b9076156224cccef04610eae49e8b828753047c001420b8c8615ec105438582ae1e0a17ec0ef02390bd62b28cff074237d215cc23105ea08aa087c2b907b901de17e810f078a01dc1c285bd0b620bf408783bd0e56217203bc3850b6201dc08783a9055a24aa1d4c3850b7a239a1c2c077070a262432e84e716f10e1603b893485fb0eac17e8077021e0ea42d885bd070a126418c82c11d6a402c591449994360ab44ff43858756043c2798385075216c417e8a4707520bf42de810f00ee0ab43f643a980ee2d4403b83ab021e13cc24c83190582395c0f88a850dd22f741d48ead0c72016408e80ed1a660c441048dcf0a4627f4257449980ee0bf452743ab80ee0eac24c88fb0b6223da24cc3ab021e0bf424c85b1117e048c482831903e21ba424d8df687570bf403b810f0caa083473e82ad19fe1ce423983ab096a28742de89fe896b043c03b82ad096e01dc0878e7d0caa083467f84730e720eac46082fd899612d42d884d902460bf226cc4cb096a16f403b810f055a2cb456444cb899612d42d888f70b7a01dc08782ad11ad132e25a84b716d214fc2d88904896f01dc08784b7055b39f41068739001613bc15644b78b7a1f9a25ac4b500ee218c24c44b5965a126603b88fb00ee126426c8906893301dc4d244398f9e14a21c2c31903e21ba407c84b486d30c741a1c2a90fad0bf64a48b4883c707cc0f18038855b159432a864319fe16841fc82ac85e703c452d41318aba04c42ac42ad8caa0bcc265836882631f342cf41018ec611d457b4077821e174403b81010c22182400585450cc604c45b4876308ea1b82098c2b90ba2202c32a8ec50daa083410f813101a104060808657021e01a403b85d10c2218245d282b9055a033423a8e20855b17443b183bd0e55083e29d8558826304c41884101821e195c0808b6909ae1972080c6550aca083460783bb1be901de0878101078a01dc0c8c65704fe1a0a03bc101021e1744005880b003e2ccc32b83c10a8a190c32a8ec50aca1b5410687d103aa06440f8844100ee2a9424c827f095e401c510407780ee0f720c8c41b042e33fa080c1910202083c4738aeb15b6192c360420f8b6a2e642428b12841712dc31f41018322195c08780690ba21e1c4c183cb16660f3c5d281b1041e00d41ff820b0c5a0bf430882b9055a029c080873712c10bf603f82251ac5082e0c8810f0ba22ccc1e7820f0cae01a43c383cb174a06c44c1820b01da0d0c0f882fd0b2e30ac1108d628687043c2e88b33079e083c07683cb02ce13a41a1830305fa363c2cb8cef043609cc30b420b821e174459983cf041e0b3432b806903220f2c5d281b1041607c408f82fd14d2085c36c80f685fb0bf42da889b11ee22fc6dd890485fb224445b88d91b76235a107c00b0871082e32b810f00d206442e88787174a) (q (ReplayFast.packedGroup 6 0x13e617184f88db7081c114869d848a091c8de815703a51a6e03b864b96d2196a27cc56d0cae210427c84b50c961b6a25dc673077215bc25d863e8c671964325899315122e144958ab1031a41f2292c83b0a4918c60c9818d1309179e23a855485bb234416e89568bcb2acc3df89b485cb2dec49b8b5309b60b9449b45e3876a095a2eec4f9159513a649b899d13ea2aec0c684e88b8f013c04f807e8b7301f420f85248ad731f468a45258f8e06b42ae44cb897a410c2ae44b1995e1f3c29142a380820a8a241c0bb017a17da1d9c28505750e965a88dc316990d3659c8b2b200a2cba191c0170905073e58081ce85db0ee4293843b18f10b965bd8b530962267216ec18f031a2aa2163c5ab1265091606580b9057507d66458d67176507a6497890f119624844768c73116505362d589e8822f22c449f89c713b61dec4ea4113977a322c5d640af8d0a3f82050c2ed052500c61a68031064602bc41c80a107d22d8415b86ad0c2a2d641ee866b0316183c71e81d5022e1b8401682370aaa134c83c80f10a460534089892f184e2482089c1e9184e044a0f4c9ed132a2d2c34d8b14829b01dc3c38c8b0e95045e0578323069a028430a8031056e183c71e81e10bbe19ac1ee8b610a0220ac08b859f0b360b8c545887910ae1f9441440a19e220d3419180af107200c43238e3d03c207a416e80a1021a092c3eb81a9190a0b1c1b6821302660c4431583b319824042050d07b1c7a0b740f881e903c207541a68323015e20e42f3824501421b84172802d0a4a0db41b580d103ea15742aa83890d9211c46f7814d05cd07d619180a120f603e426981f5100d05361d28682814302bc71e81e103e207a401881170996023400580a10dd60efc2ee40a1829a0282292c39104260c2a274cb1d16a61a6c4ce43a5896a13e46b3884085cf0e944fa41178b7a00c2057cf111c7a07a40f0834d00620c8c83d80af0bf60adc3568615220e0d941b6836b15320b9c0d7810d022e143413f81331fb6002c03b80d10c1e115423784750a4a0b147d18ef31cbe3eec030823888f32f046138bae85cf01f407d84e8815f02bc08b907b0a1a09fc173807708f10f3629e83cc88f30c8c0fa8307a0f6122a173c0af064641ec08b861683fb211c1cb414d8bde17941108a58815f38f4057832320f609fc28681f503e20fcc42640af80620efc01884bd0cce044419181f51c7a07bc0f881e1015e0ed401c88730a5e22046e88866815f12f471e81f10cce0c8c0fa83f3022212f471e81e903de02bc0a6862b0c5e0c8c0fa81f1069a191c0fe836d060e0b3c23c41fd8cce0b9a0a6c32303ea38f416e8031029a0db409983110426085c0fe856b018614c22b5c1e10c8e1bfa23cc479073217746aa447986ea08841c4847885cf1924246830b04260e5c2f783bb0b1e0fcc173448d961e0e4a173c65905cd11e629e8325123639846ff8f3b091a3c6a0a6c14d161e0c3a1f9c0770f510f5e20f822e859f0b3c29143cd858a3f621d5c3ab13e90eee2c788ae875726743cc8ccb16390e96342868a864b378c797813b1dbd0bb617683250b560eaa192cb850a5a2dca176cb990b562e5a173c68520060b165d08b910a5a2dea0dfc9e30b7227c20a6c30d04260e5a089c98b1702170c5a040c9846e1832055c03507b100c6055832300620d3443182ec81570c8c018814d069a044c82185e300fd00c683d80ab14c60534173832300620eec64681f880630d340a682e70646032483584dd14ee38f402d81bf07b200c401a83a508f21d92064c0c9022e0b12173c14d1cae0f341e941cf95e22afc2448ad8837f05340df80ab07ae0c9417341bf94c605341a6806907e6045c0df81cf097d0fce0a6806909ae0f4c53b85d30dd50f5e3cf850a8157053428780ab0a210d9e7fb8fff0b8e3e8a0a6c3230299073e31a84a300b61f6c1eb414d829a0d340e787bd056a03641cc42e7869a41cc8108631097a0b9a0e7c1cf1c790bf617e8dc6839f0d9c0a6856b039e0d343238f1107e60b0408885e7097612f4319869d07ae20d415b83a703fa18fc182822e8d3b23bc1de8a5900161fc2319c5d316e21d321b3c14d1e2204441b3857d077a1fc4375800b14b10d9e0a68f11097604440e7856b00b60d9c42d81e11022149c0fa801714b21bac2ee83b90aba155481d869c86cf12f47884245848a092405d80cb019e0d9a2f3d1ab233515ae71e814d0c6641ec28889fb106a0adc409904902fe06bc05a85e70c1e12fc2fc82dd0ad518ce319886f20f613740f880171bf621a45128a728c6703ec109863289bb137438141cf839e0532437d07b0a2121a638185ef0fce400226ec98309b9218e1108a43073121767b8813f1d95215642a85850b123f4242acf6d0b063dda3d1ce4f1ea2094c7c842fd88163db20a6c34d0f460bf40a689fb0646410c176414d85fa1e8c191814c85fb1e8c1a682fd0446290c35642fd8646215453184d714ee1e8c1a68647106a0adc0f881ef045e3c4437080fb060a419c17e4855a0f6143a429c265209d213e79e8e3b04a63d8a3c3c78716991e8e3d1865709ae143c03b884d86463f6a41bc03500460472409c0bb019606ba12ec25d1d7d18ce1a682c10caa0c341b682c10caa18ca3d9cad70f662b6a3f6c03f007a000a3f3cab915e51ef6615807f02320bb227bcaa30f79) (ReplayFast.packedGroup 6 0x41608280771c7a044c0e88e27128622d43b9833283a30c742808cbb1352231451781d109ce3932089c077022e197a082c0771c7a041415486d716d213c432c4105820a044a172c2b70dad07a61d688390a7e07a2089ca2102262312082ce271ba6272c0828942852b22646ea8338851322a44208e270761091e25f81b31b25072e01381ca81bf0ed406f41f1904a1c5a086c035021a0baa0e8c94f0126284200cc69b0b161a6c32a8ec50aca00640e8820d1cfa1694549841b076608aa0e8c2890d3506f68ee855683230b2419e417b84560be411841318c3e0d6208bc11709ce138c47341178d42242a015c02b06b10066013817b022e00642b283c91a6e36cc33883b7078a15941a88643138220341798a0e803305ec1e28018824712841674019822e05ec18e80190bb21a4c0e8812303e1006608b8077174a006414a82b5052204c432f401983220d94855831d022e01dc32b82310fae15a400c867d0cbd064608b831d04960642098c32d166a04c4302411782f60f142b68117096d04c61d285e11bd1045e0bd83c50ada06f45d2836500ee045c2b28655026236cc65d83892156006445441178ada2e9408b41bd82f60f140de82a9004e06f403b80ad05d2091c18e811f1a1a0b920dece47004e047c1ba8077063a32ec11487470032186c74e8e971cf23a340de8eae85d3251454e874700660c74715828d02fa112a172c61b1d5105ee17282950ada01dc15b828902f62be430284870fcd0b9603b82c1863a1a34325429183520d4423e42898caa083417a424982fa0c2a0f8cd8f1b660794144815683a30dac1b281d083d30d9414441c58a7a3f647e58ddf08161eca0c1c19f1cd905ee39584fb1031048e1e483b70e6904661ae843e822f046427981168233048c3e28934822f048c3e28b50822715cc27986130cb10446533842914f504065858b8108522ea2048c1e11055009e0488027068e0b0c18c86550201009e0488327004d0406106861920f200c60768188804f024418c8101004e083416086190caa0c340c1813309520b3a013c1010632024408b80310a7a0b141608655041a1864186818903060ff48de8035004e03b407a83730d52033c14880c702220e6c13f8367049104461eb851082030404048865505820c641068117031200b401382e4820300c4048865505820c64106830d0c32060c0e286471c5e06241f38639003e1ba42e591bd03d203ea048c31b022204040488355022e05ec66f81d50226174c3d0810d06aa337c16083190b4e07c43158188812304640808317012107c61098d6e8233046408b82e4823304640ea81010796045c089411983e204041df8cdf02020f2c08c81170d0a17bc1608319062e191c00b88171e3a081c54784bb1f4a0c141918ed5077107c618c81170dd207540f88113975e0fcc0894257a3561842124c99517122d2c2e1892e83eb171c1154101864204020f4c2170b5201fa0f0caed0a610406080811706aa05ec66f81d508f1074e12889b682030404088c34706322a1416188150e79040619081170c8e040433682c1022207a418b803109d1044608081f50c5e325c41b81f50202045c18b80f90222167c1d5416994d224da088c11107a6044418c82c103e2263c17441118e6e04061908031022e0c5c2748117062e133c1e880f90202078408885bd0755044608b810103e205a2080c3d1022e0c5c07c803119be044408083aa82d32ebc57a85af1775044618c83d1022e0c5c018811101f205a425e8524822300c466f86790232044408b8317099e03e4160880b0ace12f412b8525040e074c162853d03621374124869d215634b21e8c32103eb0c6437481f103aa045c27c8bae822707d408942bb96d62d044d78b9483d310fc4fb8c5e82d307a415d863109da0f440b4809316322c4453385631629133e43c87910fd21eb441484cf10ad148626d8b4089f315dc613855f176513b63188979130a203c4bf43d193a2275c4ee8ca51bad0b8e5a084ed17290b76235855c85772adc55685e5155d09264da895715360b746654117862e045a0f7c3d11cfe36dc09b8ec0822f0b8c0f7811700ee195c18c83cb07821b0208bc1ef03e20c64374805905822f746f3817b0cf22a1403b8657006213e441b898f0a42047412480f101da15ac756830f06222cdc1048373019a17e43b182bb046200642dc841f0cfa1f2408b44f983de07c418c86e9150a03e41608bdd00620ef425e83c5087e01dc27c85258a4a155212bc3bd04ad07be17181ee8b532cdc18643b98772095a1cdc39b097d137e06b875483df1a0c18c81ef00623a2c26f85a90db601dc68d8cc5154e2b9226fc6830c6e35d426f41ef80ee07bc0ea8b690cb223e46458840820319e408041ef99be19e4160831917ba01dc0f7803102022da425b865882030404304457980ee185a27cc9830c65132e20f84be830b061445741ef85c615b403b8319006207bc04587150ea20ff41ca41ef899607bc0f081d50ada13e426980770fde12fc2f185790db7195c3ab881e899715b4018831909f2134c16086e9150a046408886eb0db6132c05f80c30dc2151c2aa84df1ba221ca265c3190ada134c27c86e90232044437580310bc6260c40b84cb041208c415d883b0aa91bae25085270746201421f8207077e205a31bc63710411b8642284e70edd))))) (q (q (q (ReplayFast.packedGroup 6 0x17140cd8cfb0ab211d4159419b863a008404f8953041a03141b680c9070204cc00f867f102d032618e80fa813f008410680c500e20c740d5838914450086062836506da01c483d831d03a2254c0648cef013e0adc15a8221002e01fc7978e510042007c0258a9902663aa468682011dbd027e064809f063a254c1b283991da633bc00b8a231eea08a47d580bd09060cdc2008fe31f2632cc6f986010f5645a2064c09f06ca0db418e822f056e171400b84551eea08b40318c2f04d63e4a04fc31d06d60dd4181819b19de086c10b844b03d6027c06441eb802e394411e8fab1dbe3d4c030835e83370c74181854903d60dd415b8213002e3cbc6f183251ea601040cd41eb86ca0c744a98a8f0606081c22581eb0eaa03220f5c01704620c946ad8cb3116907460628071063a06ac1c48a2300e206ac0b18071018a0db41b581ab01a20c7483d81a907120e0c10381d103d6179c30741eb8eca135c118810b03d612bc12341d1818a0c0c18282ff07060e24038907b063a154c51e842d03e21b0c35381d1046107c600b82311fbe13dc76f8fcf03aa1334566857515a1031603880c50aba01c418e81a303e2195410686c7164a04ca0f8c0710346031442c907b063a07c4821807f003e04cc18582690412086c25f80d105e2135c2f3870b0ec907c603881a3063a0eb483d81f1063a0eb4089830b044f089c099828d8066007c0fd4113863a081c085cec904610316038907b018a042c32a81130ab1098e7b684651ee5042e18e8397054a0adc1c9828d075a216400b823d021630ac10d816682170c747e382a506ea042c1168f7504c63c341028f92847b115420085f71f9e119c7f140c5a0f6143c3228071063a068c2a98a79018a195410683850d8d031603881a3063a0eb483d80c503e30adc2e2838d002e11540f88e91021507c6185822d038b19fc099410b9bc6017c54782131f263d4c3bc804113d608f45128fce818b01c418e83ad0496216483d837507220d1476980171f56288c1188fdf1bc62a3c029845b00be3e4c6598085214901c683d831d0a221374038815906a207141b68365018a1d942c08655041a0624085831d1ee207c41548a5d0b8a3e3c22a875e83e30d441cc410b863a3dc41b2836b06ea0e2410190f50dee07c46778a43021507c67d48227053209346168d5b1ac903161b6836b06a2056418e8375056e1ab43658fa901a207c46ef8cef148603120f8c4551f5217ec6a7837503e23e3c18d86cd19560f4a18dc365215507c602f808521460a7a0e2c31d064618543b24071a0f61374288831d06ea01c46778e4d038a0dac1b683651cf63cac0f885810caa08340c48f71068e0934154831b1f510d1e18e837504863e3c8b390f50dee365c7d482211e9e3f6c1298077031d07c628884dd1cf61d9415b81f0838b0c7426e851106461d942fd82b7068d01c683d84dd0a220c740388765056e07140f8c44b2109071628884dd2092163c20081c503e2047c0fb8ea4868f3ea41ba8fc3053e1bcc37e836080e30c7432a820d1092062419180711f1e372c54c407186460db418e820d1ee2377c1ba870121ea43a437b868f09da3cac0388ea5068e1b9a276cc6b035e03547d48d971c990c8e18e820d1ee219540c488490b020dd47e1832304060aa452e86e31e12238c7c744e98a7a29a448d8de11e5a3c2c5ab8ea689cf134c835827e89c746dc002859482032ea40808cbe83d317641a782a903d21a4a268c5d903da190c34988312392412a267c23716aa1fd2064c0c90ab112ee4698686874b0d441258321074912de1e280ad0d960f0414843ab8c860eaa056d07b01fe047c1e089f5133a2c74049800322b602b475d823088471e9c5a743a5874a1a143d787d8879314b426843ab8caa13bc10685651cfa1ce471742ad878a09fc28684230c8619541e484ef055a15940c487d10755108e748868517822bec2118bba80a7014c1f041e38aca39f41068dbf08e6078c15285f483c708342b286550c8639f439c87331b7e1a341d081e289530f9c0ba449b900a114a018c65500611236246830a859718f416582cd036612fc2e7811a829b05344f8447d8f06419c0994371856e0c8c30a8397102641242fc837086ab0adc1a9860f0bbe2bec1aa44798aa22e820c7c9dd1166063c4a0443f858a10fa225c679073110fe5d0899d126e2dec270908083970f1c32281cb04510ff632282a9056a0e2466086dc87af194c22543d183f608a21dcc639059d0ede0d5849a87671f5c1d888510b890ec61a8836d10850eae29e82c51ff90e963658290873718e431e8e2e830b06140914373884a0e1c4154347859a03b41a34367949a16ac52241cf839e2e743c78af086ab1ee45e04347841a1862199c7170a220f1c1da841f0efa00e202bc05703f500c60188618865b081c0ef8228864f068c7364323841a19541cb86c7164a35aa123c7ef048d0c6e3ad82988197032c06685f8831300cc165820703110c668a49214862f30bc116428985123f6a009c62b00250bd607681e685d7015c35c811a83a3233c7644019804e00640e882e980ee259a082c56d020a14ba139c2a9069e39c4118822905e202cc13983651b1d0b0615b860f105618442cd82f0820b041471e801903a322f44c689230eda0cca089c31d041a1b1c59291dc820b01dc08282a90581) (q (ReplayFast.packedGroup 6 0x7dc7544091860602441c4816881231f5c0488cc30215024607f8e991d52180c49b8a4d08462dda042c31d075a021404880770511024618e83ad04960834104907b01fe3a9425a8091056e084c5658ea91d1216ac089852116d5024618e8ea520f60c9c1788e990f6e18442f38acb0c023aaa042c4d30ada0c74125820d20f603fc6ca8085056e0fcc754408580be0c7462183ad10b208242a48405064e0bc474c80d1199211545478e93010a1d147544031863a011c2a4802120f61014322850120d60b2c04f809100f200c40d982c1023603b4185836b06da10943db83891056179c23880c50d0a01dc7ba8fab1be617a2062cfad1eee3f8c0588fd081230c7401080470a0241ac04f907b0412083416080910436085c1df83271d220b7413981050f6e2a3c2f382e68123011c010820d0a02024204fc5cb0c5e12941e381890afd011e83d831d008e027c13f850d018a256408f80f101da03bc185836d0191045609183cc81df0c7410d818301933f6c03b82cf0799031618e802120f6027c286827f1d4a011c03d80ef018a0aa415b82211e9e3f6c03b80c9175d03be18e907b04fe14340778d4f0caa0cec19181890ffa0db41dc87d0818b0c7404f80c5022a2d841a983fb0451045683d827f063a143408a812380ee3f6a08ac31d04fe143424540ef8a7a3f6448d812b02062cbc5028b38818b0c74010907b013e143413f8d4f008e01ec1038fdb00ee031417f830506060f343dd87d1074e00e2062c27f063a0e5c0c584790a5612c4162409f8042011c03d831d013e0cec10687fd006201c204fc021008e01ec83d831d00e2027c154821b1d220314185818507120db4110811b0ffe00cc0918a99087e01dc7868e511e5e34340ae8942818b2c3c584819d077e15a204fc31d0042011c83d807d00e2027c74881fd06d60db4068822901de03145b086cd0c1e15a461684750246045403b8fdf1966276208ac355175d031618e8021008e01c4077807b022a0cb40624115813e0c74010804720f6191403c807103fa0db40e58649024616ec08a40ef813e0c74010804720f6191403881fd06da0f9c67d807b023603bc09186490b7610fa04fc31d0042011c038864500f6081c3f7809f05fe0c1431f80df0a81028634d8684813f081c06f831d072e2c3c03d82070fde082483d835d0b1e4124291809f047617dc08a80771fbe3f8c7d586010525027e748831d041241ec54783711d22100c18e85f7013d01c6322807b00e2081c03c84ca80e31fbc2654047804241ec202831d008e195410680fb03120aa415b822d00ae07ec1e3814c808f008483d8405063a0dd403882a9056e011c050827f0a1a377c0a6811f02b2053c1b6838907ce3cac2718edc829f075c246414d84fe14346ef8e9106ea3a9401f814d07123cac2cb819502b20a5407f414d9ee20c2c7e18f09040a2d5c7c78f2b14ba05f45da40a1863a011c03882a9004202840a6814f030b0efc1fe414f85d608b20a6c31d06160f9c07683b1063a1672050c2a9063a0dd4050836d07020e2411681c5024613a2050c2b7055241ec18e830b030a02840be819a814304cc0198ec90459011e03882b7055241ec18e8213008e03e4050827f0a1a3f6c7a78077057603260a681d906cd0286748804700e2084c10382a900422a3c06482b5055241ec18e805d029e0db4050414f856a0aa402e907b056e053c34d831d07e63cbc686818e8143171442580a10a7a0b143d189f4829f0d7415b831d2092163c58783bb2032100c04fc11500ee053c04f404780e2084c15282a920f60c741ba804704fe14346a78fdb1e9e3a9403b80ff02b2044c2cb82870712067c18481331f863c2407a83f71d2206647c74113932222ca023ce9100e20aa45478213056e008483d8405063a044c1a88175033e17140918455015e01dc6f18f931ea63aa404280472201044e0388213056e008483d831d0226066c0c2833309420b3407b419b863a14f408a80771e5e378c7ef8ea90282246a08ac31d015d044e15b907b063a0eec05780a1877e0412038c31d00e208ba03cc62f073501c6038836d06d6008483d831d06ea0c0c03c827f0a1a377c76e80a1023e056408984e31e55044e20287df034a3c2472680d1010600f422a910081930454062c4bd0b9d02be2f7853d058a02ba03cc0710c8a0c1417f820700420f1c3f7863f076a15ba038c31d045e0c741cb802120f61014104807100f209fc2868ddf0142047c0d28f09030603443ef808308aa367c72640a19dba377c1438ea50be2038c623409f9f9e3f7c76f839510be1334537407982260d3c18e82f1020d01c618e839720f61014587817d026603d4167853d00e209fc2868fd91bbe3c24752891b0256020c01f8103220211841a64071863a0e5c0be813301ea0b3c29e8035003e2c3c103907b06ea12fc26983bf046207ec126834f047601c40ac817904ca01e40508f911f8a3c2c1fb8ea680f33f1c7c98ea907ee3c32038c53d03164124384843d1a4601c403b80a108f101c67d58de31fbe017c71b4021863a03141b68021041a032403882b500fe007c011813319f61aea038c0c9018a0c740108071013e08341b6907b0336186436c8dc9063a288c03c83b705da1ff20cdc31d12a619540c48133003e07ec36b40c9818a0c74010865500e2027c106836d0192) (ReplayFast.packedGroup 6 0x206dc14f1eea1d643018c06800300047b9854d1e42036406e822e80033dcc0008f6d02d238ec06d8f2101b2048c0b38f6e824703646e3803d08b6053c5f980bd088e31e206dc08100ca116c0a7877f225a048c6e380db031f063c7b34199888e06561d1878a824701bc0c5814f017227ac091418f8c063dd20b4c0d701a608ba000cf7308b6053c0008e3b01a6035c7b381691b8e017c22d8719030b1ed477f40019ee6116c0a780bd0102000476580612276494c38c872f091e111c2248f6f202e145429984c306c63dc2000cf7308b6053c05e80bb016a000479080d90f1a371c7b3803d00ea1a6439181698eee3dd20b3cdc7007a116c0a78ed8800302047b9845b029e02ec0b3887b00be00046e380db1ece05a47b787d30307093412a82511e7a10c47b1416980be371c03e8a7e82cf053c05e868f0e32123c2248f6f06c629fc7b8841b1b8e00f4217414f817a10140a78f71080e1ac47b6414f817a0d8c7b684091ee905360ae8efe825f1cec681824d04a23cf41458f62825717fc0a091e11d1d048e40d85ff02820f9c747411998ae315433d4115863a078a07bc7970a2e10cc07b4113804e162c30f83c102460c8408983cb023e143c26b811502323af208ac07717761e2408a85b303fd048e32185d91679046619c80ff0f8a08d208ac3490f1228245638db514c1044e01381ed022600cc052864306ae09ec4dd4113814a0f2c1ab8a5b02f1043600382c3069634f4429810c8217057c02180e501060194233858d239e42448bd8153012e1454223843c820f12f452d410586ce28fa077c1ef1b42093c6d240c58da2439c07381530a2a14f2056c0390ffa28c2055cfd50892394204fc0270025024632d864d15a5021620587ed00e501ee032808708be44b202bc1c7004e07ea029c3c100d100c688190df099a119412d87708043007c0554013863a004c0108031174a0eac02b869b00a5015e18e8343078207a2029c31d096d00c61e28ba5063a41ec30b80770a1a09fc1d5848a8043004c5d2831d0042004c0f1869a8043004c5d2831d00260084029907b00ae00c42a481e302ce30ac11080bd0906100434280c480af143c26b906b023e03fc7524053a0f6144426e8ba520f60c740f1848a80630c74009802120f600c4268822f045a0adc15a81f303c60e9405383cb133a014c1ae83ff023217bc34284431bca3ddc7f18fd11b8a3f5a029c6430afa2efc281402180260c7410680210436014c1e0869b078a015c3eb81e90159015e106907b063a09fc286805706a6122a02bcba500f5014e1068cef09661d1c18e84b31d2241ec34d8ba50bde1a1457d8f948043004c83d8643063a008402985b5078a047c0eb805700ee185c41c89bb0521015e18e84b720f6139c2868ba500ad01ee83d831d0559014e010801320f60c74029850f09ae047c83580690af2015e18e820d060d014e106869b041a004c83d831d0062134402980690749014e18e801309a23a44547907b0042083402982b704262fe42f786851f2a3d54729825313e9014e00980530ba23b4c0834053863a13447488a8f20f608341e58cbb0bde0b9a018d07b07962e940e74021841a004c18e80210b6a00c4029820d0d35014e18e84b720f60c7413f850d174a122a018c013078a0086009907b063a008428784d71d4a00c418e8122806341ec26b850f041a0c7407f806909150086106869b063a004c01084d1041a00c41f483a480630c7400984d11d222a3c10683bd07fe081c83d805300620bfc182823103e61fbc1054053856e084c1e58cbb0bde1a146f28fe31eaa3f447298f95081e094c4db4031863a004c2688e91151e08341de83ff20f60e5c018823100a60f7427b82fb0bde26dc55c868a80630c742688e91151e08341de83ff20f636547508e931d3208c47548053081e074c0014021a0f60c7428884dd0e2e0452009c31d008e00c402b8021023e075c1a181a907621b2c14884a90b620724166831108a2004a010c031008e0084042807d00f60dac1b680d101220e241c0817500f60084023831d0062015c042836b06da01f4068809107120aa4748907b013e01f406880ff18863aa403c80ef0caa066457d8e9281df107c752855b096a08dc23888548123115418e854920f610143eb809f01fe0c741ba80ee80f7021418e80571d2200c4023802120f60dd412583ad00f60adc0fb895f18863aa40858a5d0e260fca03dc07b063a0eb41858327026600cc1e84085863a015c018804720f602141b6810507120e042e2809109ce1994254847508e229a46f78683126d024601080470062015c042836d020a17141c0838905520c74748907b0122027e03b809e8123115420280ff1b2a044c0978090822704cc33f8e731d12020c0209100820b015c3ee4085863a0dd41258085020a07dc085ce8f1d3e39cc1028e92820b0c747488316810b0c741d6830b064e089a02bc031008e1524010831d040e0834042811f1bda075c0ac834307661f5c0d4824b0762015c815821b09520bfc18285b10392419c31f8cd917ce32e41f78c74810b082418e8549080a0dd4042807d04360c9c3eb80d108aa07dc077ce991d52180c064c7770e421be414f409181fe232c82888c2810b021418e8303040e152483d8375012201dc06483891d523b7c5348f2f01c631fa064c7d7013f))) (q (ReplayFast.packedGroup 6 0xf8c7b940cd88223dd2063c4bd1ee2101c03580c715a501ae7ba84bd1ee201141e280c90836036c03583f9019a153c2a58f210b223dca066c077123101ae7ba8f71008a14c40f0806b019a3dcc1f384c31d95036e334807103c212ea064cf75097a3dc40228f6d018e408403b8908818f13042628f7301674784765408381062cec49040838b5a0b1a040ce591edd01c6022853d12363dca035c90509d62422022c00100e2036c790806b008a06b2035c0db1e4205fc124404580d601c402280db1e42000467a8cf70346020c6e38081220e0f84747801f026e04cc765408199ee33d400080db1e420114038806b03460dd40408f6d08b20194138844d1e7a099c13680c6810702cc3cd915a80d701c40408f6d00ca011406d8f21000206bc0d8818106ea3bfc7b9808300d6456c3ff824d1c6e3d9a035c0811eda036c790800100e206bc0be8ecb03023dcc2668eff010605fc82481b110261164032804519ee371c17e81371d1e11ac8838301088e08ec7b387851eee44b42fb914700d5031e7b38ee51ec501c602280db1e423bfc0b58e8f00e2371c01f808105fa020c8888f6c80e3011406d8f2102d63a3c00080711d9604e40a3407181b63c840be8133006a011404480db1e4233bc0b58cf700e233d405bc16f0cf6126422887b081030114040841b19dd02066e3804501b63c840008cf519ee0e840408e8f028a3dc420c87cd00f229fc56f8f731dfe14a47b785191eea01dc20a907315a90206235816b220e114422680cd02fa0d8c42e4045816e037c06680451b8e21741b18e3b01b63c8406f8eff03023dcc7b6804505fa02dc76584cd024a3dbc6e3885d026e3a3c25e805901ce05fc7b580c9017e042c0668061010233d467b8f750236031c0ac816d033e2fbc2c982451b963d8a063c11d106e03c4063404581b63c8406f81811ee63bfc06680b71d96032471d800114f2013c110807f1ee2009c79e8405083604e42618f6d1d1e0bcc022811f077e22bc2208f6f024b11241574045808a03340ac852305be131c7b740df816e037c064411b9eee21542fe842681bf000406d8f2106160e240d681591d961d4c19580df1ee2217409c8dc71d1e410c20d8eff1eda13143a740df8002036c7908389035a1d4c1a58cf5004e0a0c67b812b1b8e19ec09b8e8f020e1b140198261153902de064814b1b8e052405b82fd01b63c8471d817d026600b408580011eea01dc08d8f6f01be21542d1812515d1052e06d8f2102fa04cc016803319ea33dc03c8b0f000229e41108f71004e227400981ad097e05e43b386e5109e29220a4c405016e036c7908e3b019205f4099802d021600047ba807702363dbc06f88550b462eec335814b07ad046e2248166816f036c7908b0f1d1e38ec77f815f02fa04cc07080b70832106c08d8f70816f0f9453f8f73016e3dba08dc1451b8d037e142846f086503267b38e3b0102036c7908001004e05741178a79009e3dc47ba8a230452180c20d8f6d00ca11640648ecb02723a3c06f811b023e00cc1e281491d91037e06d8f2114f23dc409c8e8f08363db4262845900ca3dd4301800b004e38ec0ac82391ec6071c06f8ded031e1ec4223901d02d1063e2bd8ddd1a9a060c33585dc83072cd481087c0819308bc0008a231ece3dd430180db1e4229e47b880c9078a060c81083dd0f85060e1e2866b07ba1772064c0db1e4205f411780011446106c7b684591ece3dd4301815d030606bc0d6854906ea03220c1ce3b01b63c84117800114463dd40058b0f1d1e010c0be841b1eda11647b3860302ba05640b48447026600cc06f839e82d30af404b4167807a01d4348917b012e2fcc0ac8549035d057600084051445053e6b58eca8217117422d8f770a263dca06dc00101b6371c0858ecb027a051a085c0db1b8e00040858e8f0286051e7b8812b883e013c40b82211445042e07691dd01b6371c000804b00fe009c076895908363db40c58f73083e3dd47b8855b0a9a1304282807716c9036e037818b028e3dc40a08e8f016a17fa05ec027023d02d6013800981da041a002c027024100060b3810b016a02f400080bb01b63c843fc8f670012371c0a7800503061cea091c4571edd042e0008447033500160048dc7000a3dc442e81451d1e02e41f340db8012371c01e80051ee2053c2a7842f028e034e34a80118d120672004c00900223db2004c0d31c76020406c8f210002002422384491ede387c28a8eff02ba036c0a980e101ce477476540db88b2019486d400988b2036479080d31c7600147b8814f017211a438e871b228e45ec3308e8f01b600241f884c507ce3b2a06dc0d31c7603640c78f20800b036c0b48e3b02463db405e804f083e001422384491ede0e8c1ea8eff097a3a3c08581991eed001606d81691c76048c7b6800101b23c8422c814f05a220ec2a48515091e1c6c873917b031e00140a681531dfd036e0b48e3b02463db422c8001017a02ec05a8dc702563c843fc8f6701b6111c00081691c76066e2248d1f1edd04ae71d8dc7029e062c095881b03361a3a0ceceeb1dfd066e040845900ca44ea0c7c14d012d05a6000814f01a603546e3812b242a00040918f6d01aa3c8406b8f6708b2053c05e86970d321be43918169092a15248fc81b91ed505a606b818e82573c840958dc682cf05a471d41238f9a) (q (ReplayFast.packedGroup 6 0x1ae68f8059089e38ea02cc0091d1e012e77f815f0019010e0048e8f02c20032008cf711b8e104c22d804500123a3c01f80730d1e017c0c2400d80123a3c01880091d1e010c022800d1ee201641d1806b0022371c416881b088e1a443598109095a012c116805b08420f52025c0091d1e010c022800d1ee2016403580111b8e12ac416401180b2012c008408187461a0480b4011801a3dc402c806b00123a3c02180451eda0204223801102121adc3938d1f1ee613042a584fc802302042238f6d001a3dc402c83a3002213044308f728023004400680590746020422380851eea023c2fe878b1eed023e7b68459001a3dc402c806b008a125438e872500ee13fa042c4ad1ee21524244818281033db422c800d1ee2016403580091d1e010c0228001012e05a434f86a5228e1ad43918109091e11a42a584d51e423dcc1fa83131eea180c42a82851ecd01ae20382111ed901660068f7100123a3c02180451ede112404b869f0d6a0424066804500123a3c0218f711ede112402c8dc7009e12b404b86a50e46115c047848f09aa0b7c7b683a108360f645c383d480b3104c416400d80123a3c0218045017a371c0068f6f1802304a006c0bd1b8e134c0048e8f0086023c02280b31eda0bf4042882d0d1e1a4434c84472206150c3598723021201ac7908059001a3dcc3b88ecb1ad603d429189e0801b0024022808f01663db404286990e4611641d18081001901660598f6d09a6122402c855080d7002474786af0e863bfa018c0e51dfd00460358f710bf60024747804300223dbc2248457019a05a2008c011074201ac7b885fb00123a3c0218045042200c47b9854b08b605a41be84471b8e405c027841b0d0100c6008821100d63dc40188f210a9e034c6e3804b883629fa018c0110422000418980311b8e106c153886c806300247478043008a206c41684470102405a008c06b1ee217ec0048e8f00863db4203845902d2111c2248f6f011a0e8c0088f2110c23db422c8f71080e17ec0228cf71ee6152c1be84951b8e1c640188ecb0aaa012a008c0450a9e1734008871e80d701ac05ec001025501ae2fd80091d1e010c0228dc700d6206c416868f0d32111c22487231ede02cc7b680591ee6387c040ceff0a2a020202cc459092a01143a080311e42016476540b3883229fa035c06b1b8d02060048e8f02be0394347854302a501662248f6f011a111c0048e8f1dfe057c0228cf70a9212140258dc70e7e09340be8009000204cc68381af003e3632025c09f1db50056027804a8013002406480b2801b49cc4e1400980b2000406f800d1c76002422384490101002602280151ee2104c40d86990e461a54344869122f600242a4848f08ba115c7bb8f6f011a04bc77f8f671dd6042c790400d802a3dc402280bd1b8e104c18c800c817b0164000804a801b00340008445002a3dc400485490826031a02ec045080a106c08e8dc6802b005402e80bd00b212f41d0899b0fe6175c388405d897a0004006844500ba33dc0e6811e802b0004004800d002a371c2a48f6d017a0bf422c84bd01b6111c24780b50e39036e00680090a92011400082ef0fe638ec1d1881b1ede1a64224879c817b002428080b3801a02f200ac8230a0202f2006c00d1c7605ac79081590012152402281970da627ac06d80151b8e0bf490a401581b63db422c800d1c7605ac79080090a9201140ac800102563dc42ad8407002a02ca06dc00d1c76014400080db01bf012c6e340db801a38ec0b58f21001215240228159032e1b4c4f5806b2429031e223844f0246123a035c4151ee900360048549001a371c0358f2101a615742ac87cd05f901ae006815900123bfc08d8dc70a9201ac7ba40c5808a161a035c03d008a1054416881b088e112434786991ede150c39183eb0a2a11043ca84551eee17f424a400d808a00040958f7100d63c84821840508363db422c8b0f1d961314006406b801200040958a34802b065c26280150d9d012e20d807e801300247b880db018e03142a78f2101be3dcc0c0806b0002012c21040f188ea034206dc0c500123dc42a78f2101be03c47b940c5818a2c3c76580df1ee603140048f7101b613147b680f188e21642062c0df1ee601ac79080f1000a03147654015a1be440c1f88015025903c679080c7080a371c083812501e238ea092c0450002111408ec447089e3dbc22b81dc820f041c79040d3808a034c40d410782b2371c00484771ee1037e0048f7100d6041c0ac80df1d9600146e3811d08ee3c8208ec0df02372c3c76540df8012037c7b8410780123dc42a5805900d601140db8ecb09862402078c045029a225a06fc4c30a96036e0228900809739ec0da866709cd0016076804b000903160048f7100d60114013811f02b21fac0628efe816b371c0228a548013002479080db01be02d476540df818e10647b6841f1b8e101402281c3099a3dcc140853d0a2a056484883eb1dfd036e03580bc8013031c202806b008a000402c841f0832371c7b680090d5604740db8f7301c23b2c26687d50ee100267ba800b1b8e3db4022815902d638ec77f803d10361a3c348854322f6025c60984471ede0e8c4b481f9020e00240708ecb0062054c4ad8f72818f031c03583791ee1031e285806b808a12f47b8806b019a23740638f6d074212f47b8806b0a96) (ReplayFast.packedGroup 6 0x12841e389e110061e0c5c6820708520a846d68ecd08361c12038c01700f201a40058bbb16ee193c03885cb034218bc31a84a3094a0f1c23e80ac80e32ddc5ce806d171a14d439b406d89c214b4802851f0a360f22023c0270352011c33680ae806301a401380110206012407e80f9028604d40a0807700f22eec00b818b00e201a401880731b5e3b7410e806c80e7005c20f83c3002e2eec534831d001610641da83bf078e36ac2c4832f1b46081c10482150432202412180ee8063005c0c58027006205cc1e1841f077e310405c80d7026600cc764817a8063062c1df8073006205ca03cc75d131501ce5dd8ddf05f2373425f85850b12128c6fe87931bd501c600585cb078e140425287ef00ee081c5dd81bd00db36bc767841b0b123b9a035c017077e0122034c083124e24742db8bba80cf040c30e402d805a0432032ca2b1499018e3a482e280b30c8402c405d80821e046b0405995ea01dc0484055863a0eb2025c077002201240258bba80a722cc4d381031391012e0818082809301dc417404580ee2eea00cc447003100de2838666805700ac01b83dd0aba015476285650832011431782130b490116015804507ba156429c820f086e0fb201bcba5008a174401b804b00a6190c464866d00920b245528055808a00ac2e885590a721d8a029c053064201a2029c053008a00dc15585d11015014e022802b01123c1c0b9404b89421bba022c04500561562024c027026101162e8860907ba043c23a82850bf23b14109821f008a02fc2674045808a030c2a3404590761fd201bc32100a600dc76285d1008a137c08983cf014d011601b802b0ab21744762845308da1d8a01bc02b0ab232642e88643006e19cc022845307460ebc236857b00b620343b140458ba2095a01bc02b0ab2174432188c904ae10d2015c5d10096184406e80450aa60c84013821f056e187c110829d11de00dc029802a806f17443048195008a07cc2e88b3300aa012c2a984390ba21844022821f04420a74477825d0c3e0adc013805501ba01241ac80370ba2184415b879680930154022804b0ba2184410f8221053a23bc1378213056e097430486630aa6134c19086430ae217ec4d181a10b321b1403484730bd6055c20285451c5e192432e82b10002018c0248bbb0b821624398887b1f9901562e8804b0c22154c0228c99195e087c005808d01123f7c7ea8f0d0156146440e404b808a17442aa83870c22022c044800b043e084c1108de31fb639447c9800108260032024c3951faa0444546404586420112015c02b090101160138a3b0ba20f745d280dd1d8a032c02181ad00d20dcc34d893716a629443d38b7a8087030406185f8806f0dbc4e2403581fe0ea2011ccef02ed007e1ab870c802b00dc01181fa802322ec082400f8a1a09fc6be400d94ae1d62004c0bb050a1bc2000c0431e420054223800d0022003c7b784491c761c2467b83a100aa01140008dc7080a0024747803f00e61a4435981591dfe039408484ad09320f6a00ac0450002371c008840500123a3c01f80730d321c8c0078f6f08ae3dd400a8f7100863c8424784910a963dcc0c0804a802b004420c800c802300341d0904508e23dcc0008dc7001e3dbc0228cf519ee01e477f85290a323dd420a88da800300340008014801b00340218f21009200240008cf71ad600b407a80f3013e03da006c0431e4201240be800f1ede0024747804502b200346e3803f003e35ac00880f51dfe00d42a98f7305fa1464529401f9ee2002467a8cf7003e01e481086bc806b0b3c038401f884200360ac80431e4201240be8009000233d467b813300f229f4016801f006a01fc0098edb0b96003405b8e3a80933b2c77f8f6d001e3dbc024911500f501260048e8f1eda010c79080451a8613147b88a791b8e0bf401f8073018a1a3a021c0431c760174024805f00cd012602c854d001e3dbc230808700123a3c0228049122d01760368f6d080a010c71d80590a9a002474780010832106c7b88dc700ca0174035406d880a010c71d80590a9a003c7b7804500020e740428f71098201b438791470d121c7404087ea810b10140218e3b00b215340228001083e02d4369871d0102065a035c15905dd019e6778dc680cb00fc2178a87137101660078f6f08ae01647b88065080a019c7b9406580b23dc40078f6f010e00247478085011e3dcc032806b1ed9023e02c8f7100123a3c024800f1ede021c89d86cf008a1faa042cdc700be00fc84f842e8103056406382ee80d7106c1f24067880e0f947b640599ee6000402c87cd1eda04ac2058dc680b33dcc3e68f6d008a002474780bd1b8e00fc039868f001e3dbc22f8065010e44ea025c00b0002180c2fe8f6710d63dda024c15b1dfd00c61e185688023002474780e101c6053a007c0091d1e003c0258e3a801f0e8c0048e8f008a00042278055015205640088dc7007e012420280730d221acc00783db095a00c4084400f8002113c62081e5001e0164227846d1cba278202cc44f18f1012602a8001089e02a462083a319ee0f5403386de80230004095800900b238ec008804900d6113c20d808080d7016471d801100920004035844f015101ae0358f731ee23db4260826300123a3c77f80e500b238ec0228159089e152c39485151eea1e5442a85a31209004603580111ee5)))) (q (q (ReplayFast.packedGroup 6 0x17c69f8ce9008202346c38c37015635dc2028457011d022e03d8001041a19dc33a8275011234fc6748d250116101447880ab10da361c60d8d768117000410686770cea01ec13a80891a7e01bc6748041107e18042f78d868113190c32080770f49020603d8001046101ee10682151aa6190403b80b880df01bc10a8be680df08345fd80770c82190c0008be30c062eb443f8647002219dc33a8bd7107a076413e84f517e2115c042406d8002020460c8c0d049e3052022c001045500ce19a85c8805f16245dd40219892162461c4019808e331c0a0893680131dd403a400180020114010802f000200645f6822100660022010c021005f00bc00080458cea0114027c2970e210116321864500020f4a017c00100b2190432280451ada103401740458c8a000402c8641082e103c2878d688067000414b82251a8e089400080590812354a004c0590c86191433a841500122fb2017c50f1af90066000805907be0064037840f11e1006600c802197f608946a9401980020036204805880130f4c010802f009e126a000c0090002002c6a940098002022c0058089080a08641128d0b17f634940068c288003101432086450c8e00240008219043e089400c806d0066047c0398c35187201745e440338002089410c803317b600245e9801900da189431086290cee1904322864716ea05dc6f6807b01ae2f3409e8bf50a1a156402285a1046e0c52022c64104ee01145f6403382b20024000821f0432101433b86450c8e029c6548cad16ea01ec6308c8903ce05dc01980ac808b162402240ad81ce0104075868f0a8605441958bf71962097c52e40a7801219dc0ba80090002006409d821f0432101403d8c65008203ac347854318d2056431086290cee191432381e702ee317401980e102a20cac18a8bf7050631b412f824280f719dc322864705e901b633b86450cea191c6638bfb01760504641807b02310066112821f0c82191c20286430cee191433a8937015e02b46638bfb001e48542a486990e4601b40ac811f003204642ae889909a6375424b406d801e15246a24001801219046a98001014e2f9c65c86770c8a19d432380b3028201b403dc0ed00f500063208d530c4a188410d8001016a351c2c485a5008902d63208645083a18ec6a740af8c82029e03b89368013189431080dd0012354c05380af016a16041fc8d470b4a0964109821b08de33645f382a31a9502d606e80090c82029c6a98077015e115449b8405177602d40008213043633645f380b7056e06d42a48171229202fa05bc6430cee188c32086450cea191c018876100da0704587811f183a325463a81590eb204fc3478543189a0faa05ac5890b0a351c2398d56815f03448c980b6814f1884314817f02fa0c3a004c219071e002406e86210c52181c6cd80a702fe0c52004c219017a189431081a1015e00242d283f90b3102be32080471776086405e81a10a9224dc112821f080a02d406180c117b616242c280af17fe0fb480c40c3999a16242c28ce1018633b2060c1710d1e1a6487487230181030e14284730bf1030605f845508ba0fb480c8d611a1d02fe3208bbb0c86191c24a85fb0b5600443b087a716d502d620280ad17f602d402085fb07da11540dd40bd871e0374310862913021a8c18a400f8c82191400740b3816631d205dc13b044a2fea004c6250c42033c00440b98bde1a146ab40b78c4218a4141830c816b19042f786851b0d02ce5f3813b197102be5f6847317fd02b6674821f1aa502ae02c8bc711e102a654081d913f1029e67584328123011c5dd404d809a21ea047c04d22010236026872c810f01342494085809a44f2041c0871722021456b80830a0a2cba043c0771726196a042c321172215b448884e516b5020e04180271465020e48887a716b50206040825304aa344a040ccd104a2335203fc47f0c8a1bb203dc1e7023d01e623f82e113c9018e03487c309b2018c2d58bba80e701dc07f40718bfa180c7d6401f81f2007a026c0470642222a024c31d0fad0076009801d0ed5010e0218071174a0d4c172804d0caa0122038c043056e03ea021c2b70c22183c3388043002500e601c87fb048101b66218c450cf501ae0c080f0808f15b427882e9008d01260fd831d0311011e3b683c5022d00c603b80f900d2009c0088103006203f403c804700922eb40ba83c3069620f44f98a90809301245dd85ab16d601a40358b9509c201c2035cbbb0b56012400b806b0b9612840804047802e03e403480270022040c02480fd00ee01e45dd8031001601b4093813900e616ac0238aad00f6172c280862f0c7a128c1e3807f100501ee5dd85ab16d62e54038c07b0a6a01c203dc07b172901ce03480f9004e004407e8103006201dc0368139024e01e40398b9d17762ddc3278bad0abe009c0408010808f0c7402340818aa215dc26482d480e7012400b800b0b9614040d4862f0c7a128c1e3880300fe2ada036c017009201e43b0800b00da01cc5ca85cb0a0206840d4862f0c6a18e431e84a3078e200c3c18aad00ff081c28e831480f7375c5c04073802e2eb41df807189122c12036c017009201e45dd876100d216ac5bb864f00e20c740398b9d19d613840368b8d077e31e4231868680e72ef400b804917761d84034800b00d6172c28081a1160a18bc31a86390946) (q (ReplayFast.packedGroup 6 0x20a00bc01706f500664578082802f0d6c0c840158cde1afa009c01f20a100060008cda8023000433d400f94a20afc54a400b800200a2004c027063a004c336853d058a3542002c5b300b1000e24380588003002400580030836096400086750c16001432086450bba12d4019821d00e2354a005c04f0006000433a860d00b20014321864104b2005c2038d6c800b000c00086750c16003c00180090c86189431086410c8a00440058d7d000a353c628821d0b4200c2008c6410c8a143c00180090c86189431086410031003e00180090c86189431086410022005400780199afa005c2d0821d1a9d00560088009083635f40018d7f0c8235a412c801880230024008841f0029006603b8583177500560018259000219d430586430c82191400b8d87190634fc22e80610c020f4c223849d010d004600486410c8a1074287400b883e0022001c0090016088c00a8009083e0054004841b0006006c1c58019002a011c00480010c8619dc32086450cea191c49b80ff04fe050c26d8a1f168201f46748011198e07640d0807b00a5006e6be80198006006400580010c86189431086410cea184400d85a50061006e10e80088033005420d800880070054023800b0012000c10e8019083634146be86250c4219046b485a5005d0066004841f0029000e26980150012000433b86410c8a19d4323801904fa000c08f817700fa09fc52481a100da006c2aa40038cea000433b801904fa190432280031491006600a86770c82191433a8647003204643ef863a80330024005821d09a6005402380010c86189431086410c8a19d4323841b0c2216940318bbb0aba1f7c0104003800230d461f82550005005600a8059008e002c00480010c8619dc32086450cea191c1118cef004609f407f8069006a30d461f8255043a04640fa81be802b002406c8162802336046be8d6d09820e2a005c6410c8a002c2868d4f0c82191413f400b8012190c322800b00b2354c2048e851a8d002e6a98009083e002c00486210c5215742aa80d9046e01ac147830c80130024007c0011471002600a80570096002400786410c060062007c009002a015c0258011008a19dc32286750c8e180c66381191a16302c07692031905002600a805700de016402580110002189431086770c8a19d43238603007a16042d085a507f2003c1158d0b0012046408f89c1034e055401d4009807e002201ec04b002a1804301805700de004433b86450cea191c6858d87007a1a3c3ac8075185200fc0398118807b017c01e804d1b0100f687484750e0217cc692403b8c4218a43228647181603b458b401580020044117804b002201bc02b80150076017402386410c8e019454b82da807732b401d80750d1e1a5c88186f923f233e4320864700ca0bdc634813b085604a407482d88077190c3228647007600fc0208c39199a048408f807910660e7a00ac001002208ac02d80110c86191400a8d0b007a093403c8077152e30e201ec011002a342c02b806f0c8a191c03b8a971872047c0ac816b182200f404a8758802b015c037804b002a0a6c0ed86f6802b012c02d86410c8e019402b806f0c86188431186450c4e093400a828d0102002c03b8b4f00fe24dc54b89cf0162312404485bf0e0e080a044c5810b0a1e4c62c40818c86191c126828d002a190403281d50c4219dc31186450cea189c0408e27167e219403f891f02060462040c6410c8e01943218bad0102002401f8d5c8103190c32089651759016e0008011045d015e02580570c062fea02bc04b008a016c0408bc500ae01bc321864505361bd437d917b0e4602240ef808b088e11241cf881117e1022e33b80010cea0204037804b008a2f1402d805700222f6c14d86f522f61bec391808904f2369c04c853708ae415c5ff8bf10b0230da044c6410c8e0194321864507f6271c4f884470136320424b40578c860934128805717bd02065fd808109ea2fc422b8045009600445ed806f0c8619143018da70536111c37b8509228e0e845f685891145020602286430c8e0934146804b0c8a191c6058bc917f6180c03b8a9680f7006c13a406f8022000411584050c861914037899f07422fb42048bfa80e705ac08f406f897201160088044809f191432183d30cea013a034c6450c8e047a025c00117c6012c3208051808e24da025c04b0d2245ec347805f000219dc6958051187e05140a081371a7232d4638806901aa013469d86ab0aa60c745774069800230fc33b86410c8a191c0bc80731a7d014600086430c8a191c6f6811f02b2014460c803d012e111c36a40518c8a191c08f8001039205ac0768cb5027631c2025c0010c861914323804b01d61d6403a8cd5183200fc61f8d2b00f237b408f80a50da9012e00086430c8a19d4202840b07a6013c6984011800201bc10686290cee01ec0408089049a004454782b906790046126806d0116004432186410c8a191c0348031186a441c0288121195203b409d8c64802301dc32386430c82004432281d9175a180c17c804b014e01a2045c0011a7e33a41278d248113020418e808100f60004037820d0c8619dc32086450cea191c04582b905f2023403b8089009601a413e80a70c06023c55b8c3519ba0ddc316816b1951029e0008645187e31c4316816b027632d2047c041082a180c41f408d8002) (ReplayFast.packedGroup 5 0x5c0128045004e008428080190099009601180470026013c02c802506fe122423d806b05ae0212012c0690045005e00b801f99860076014803100d63ae402340118022008a00bc013003a013a009c01f004e008400280130002005a011c00500ad007e01380510026011c010802900fe3572009c06b000e0b4c023804d001e004c18f8028803b000c029401980f6414200bc07d00650046013803300a206343b4882700c90026014804703b201aa002c00500b60022005c041004e002c010400d80ea218403b40018002015c019834900a2063400b400b80ce0142003c0270042011c16b8029000319bc1a580010bb60042000c00d0002011c1648341006208cc2b08c6f009d00060008369004a0d2c003801d02f2002c00f801914b5002e0008369004a0d2c00e81770046069c005402386960cfc19e823f0c7a16640388076803b00041b480250696028c04e801d00e2008c037802e804700041b4802501460074038809d06dd007600f807700da00e2005c07106dd001e1a582c31896001c0168341007208fc036807500ee01cc0c3859916061fda000c0010016013c00ac05309120112006c34b0029001600680270042003400280270046020418e8043006a02842f78eab1ab2007201ace91004e020416d9051007e00d408a805e800b00140244023801a01541b2802700420204828804c800b009c0068021001a008c15482b7000a0a940409051006e1b2473e4037808e3574424803e80471564013800d063a0e240028023041a19546ce809e8047020402e8ee920a200d2002c00d004e0144011803d000a0204748802120a2019c01d400581220adc0138081078a00140329051006d00f600682b70bde028418e8fe2806f3a4401e4023801a0aa415b80270122008402380291a92014a006c037065200340d48351190a008c14e809e801b00dc40086510652009c040811f1d5228940068ea08103020c040802703ed020607c8080810703e440080510102009c03f4081835224b203fc02101fa00ca03ec061009901ee07c801b097d01e6022852d009501de291808280eb149c04140738876020a038c539010501be29d808280db129c0414043804e010a035c027004101a60c9805080c7127c807804e80c317b40284047808e2eba007c047001d0026023800880bf011c054405d808e1f2a02dc04711190166023888680af011c55d4053808e2f0a027c047163901360238a948097011c5bd4045808e2e82020c04716a500fe02389b2807b011c548403b808e29b201ac0470fd100ce023899c8063011c5e0402f8fc60342014c04713e900860238a50803f3974041401b8942))) (q (ReplayFast.packedGroup 2 0x4c02780170046002c212818b001e01341bd8001005200240498e8706620592000ccc3000e00cc002801100520004013804d00c20082008c0070021003e00280010039001e00c80070016005c0098025008a009c0078021009a011c02782d913e603e400485cb06ae18d42ea80310fc2014a00cc0070016) (q (ReplayFast.packedGroup 1 0x6c002800c8007001402580010016001c2958079009e00ac029882b0005001e0318030800b00041e5800a8003004c0278001003e0052000c0070066) (ReplayFast.packedGroup 0 0x321001600041de800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39241 : (runProg 6 (evenMask 217) (s39241,get4 s39241 0) p39241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h23 h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h98 h104 h107 h110 h116 h117 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4470,(R Z7851 u116 116),(R u1 Z3 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5354 u107 107),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R Z1816 u107 107),Z6028,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u40 Z2888 40),Z6884,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4724,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5575,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2036 40),Z6224,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3319,(R Z7072 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z454,(R (R Z4869 u76 76) u107 107),Z454,Z454⟩,⟨(R u91 Z1379 91),Z5736,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2279,Z6426,Z2279,Z2279⟩,⟨Z3609,(R Z7326 u77 77),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5035 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1634,Z5826,Z1634,Z1634⟩,⟨Z2613,(R Z6702 u116 116),Z2613,Z2613⟩,⟨Z4080,Z7620,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R (R Z5381 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6068,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),Z6911,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z289,(R Z4749 u76 76),Z289,Z289⟩,⟨(R u84 Z1209 84),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2115 121),(R Z6280 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,(R Z7130 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z490 u76 76),(R Z4892 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5755 u107 107),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2332,Z6480,Z2332,Z2332⟩,⟨Z3694,(R Z7413 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z788,Z5198,Z788,Z788⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5852 u63 63) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2661 u116 116),Z6750,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4228,Z7677,Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4596 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R (R Z5407 u63 63) u127 127),Z1054,Z1054⟩,⟨(R Z1921 u117 117),Z6128,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6978,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4796 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5662 u63 63) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2194,Z6326,Z2194,Z2194⟩,⟨Z3430,Z7191,Z3430,Z3430⟩⟩,⟨⟨Z557,Z4935,Z557,Z557⟩,⟨(R Z1498 u77 77),Z5777,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6528 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3866,Z7506,Z3866,Z3866⟩⟩,⟨⟨(R u1 Z825 1),(R Z5268 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1750 98),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2692 u20 20),(R Z6791 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4288,(R Z7735 u28 28),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4672 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,Z5530,Z1106,Z1106⟩,⟨(R u7 Z1992 7),Z6174,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3107,(R Z7034 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z387,(R Z4844 u76 76),Z387,Z387⟩,⟨Z1328,Z5696,Z1328,Z1328⟩,⟨Z2249,Z6374,Z2249,Z2249⟩,⟨Z3501,(R Z7256 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z663,(R (R Z5001 u63 63) u127 127),Z663,Z663⟩,⟨(R (R (R (R Z1578 u15 15) u23 23) u27 27) u63 63),(R (R Z5798 u107 107) u117 117),(R (R (R (R Z1578 u15 15) u23 23) u27 27) u63 63),(R (R (R (R Z1578 u15 15) u23 23) u27 27) u63 63)⟩,⟨(R u57 Z2512 57),Z6592,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4020 u76 76),Z7556,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R u84 Z892 84),(R Z5299 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1766,Z5984,Z1766,Z1766⟩,⟨Z2826,(R Z6845 u28 28),Z2826,Z2826⟩,⟨Z4404,(R Z7767 u28 28),Z4404,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4480 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5361,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u40 Z1824 40),(R Z6040 u77 77),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6888,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4730 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5580 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2044 40),(R Z6234 u77 77),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3325,(R Z7085 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z462,(R (R Z4874 u76 76) u107 107),Z462,Z462⟩,⟨(R u91 Z1387 91),Z5740,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2289 u107 107),Z6440,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3642,(R (R Z7358 u28 28) u77 77),Z3642,Z3642⟩⟩,⟨⟨(R Z754 u77 77),(R Z5043 u117 117),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1640,(R Z5833 u117 117),Z1640,Z1640⟩,⟨Z2623,(R Z6712 u116 116),Z2623,Z2623⟩,⟨Z4100,Z7639,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5385 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,(R Z6094 u116 116),Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R Z6926 u77 77),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z295,(R (R Z4775 u76 76) u107 107),Z295,Z295⟩,⟨(R u84 Z1219 84),Z5636,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R (R Z7135 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4896 u76 76),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u84 Z1438 84),(R Z5759 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2347 u77 77),Z6492,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3752,(R Z7447 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z800,(R (R Z5207 u63 63) u127 127),Z800,Z800⟩,⟨(R u65 Z1698 65),(R Z5858 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z6754 u28 28),Z2665,Z2665⟩,⟨(R Z4240 u117 117),(R Z7693 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),(R Z5413 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u40 Z1928 40),Z6142,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3018,(R Z6990 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4822 u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5671 u63 63) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2202,(R Z6344 u116 116),Z2202,Z2202⟩,⟨Z3446,Z7209,Z3446,Z3446⟩⟩,⟨⟨Z605,(R Z4948 u117 117),Z605,Z605⟩,⟨(R u126 Z1535 126),(R (R Z5782 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,(R Z6544 u28 28),Z2454,Z2454⟩,⟨Z3962,Z7518,Z3962,Z3962⟩⟩,⟨⟨(R u65 Z845 65),Z5275,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1754 98),Z5958,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6811,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4304,(R Z7748 u28 28),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4691 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5541 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z6182,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u116 116),Z7046,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4850 u76 76) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1338,Z5700,Z1338,Z1338⟩,⟨Z2253,(R Z6394 u116 116),Z2253,Z2253⟩,⟨Z3517,(R Z7276 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5015,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1582,(R (R Z5803 u107 107) u117 117),Z1582,Z1582⟩,⟨(R u121 Z2542 121),Z6638,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4030 u76 76),Z7582,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u84 Z901 84),Z5305,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1773,(R Z5992 u28 28),Z1773,Z1773⟩,⟨(R (R Z2850 u23 23) u63 63),Z6863,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,⟨Z4416,Z7784,Z4416,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4492,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),(R (R Z5372 u63 63) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u40 Z1835 40),Z6050,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6892,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z265,(R Z4739 u76 76),Z265,Z265⟩,⟨(R u71 Z1175 71),Z5584,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 (R Z2053 u8 8) 40),(R Z6248 u77 77),(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨Z3352,Z7101,Z3352,Z3352⟩⟩,⟨⟨Z476,(R (R (R Z4882 u63 63) u76 76) u127 127),Z476,Z476⟩,⟨(R u91 Z1391 91),Z5745,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6448,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3649,(R Z7377 u77 77),Z3649,Z3649⟩⟩,⟨⟨Z774,Z5049,Z774,Z774⟩,⟨(R Z1654 u128 128),(R (R Z5837 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2631,(R Z6729 u116 116),Z2631,Z2631⟩,⟨Z4116,(R Z7649 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4556 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5395,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1895,(R Z6108 u77 77),Z1895,Z1895⟩,⟨(R u121 Z2957 121),Z6940,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4781 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1223,(R (R Z5646 u63 63) u127 127),Z1223,Z1223⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6302,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3390,Z7152,Z3390,Z3390⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1461,Z5768,Z1461,Z1461⟩,⟨Z2412,Z6506,Z2412,Z2412⟩,⟨Z3793,Z7455,Z3793,Z3793⟩⟩,⟨⟨(R Z807 u76 76),Z5227,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5863 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R Z6762 u116 116),Z2671,Z2671⟩,⟨Z4260,Z7712,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5417 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u98 Z1969 98),Z6154,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z3046 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4836 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R Z5678 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u171 171),Z6354,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3470,(R Z7228 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z620 u15 15),Z4968,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u126 Z1542 126),(R (R Z5787 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6560 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z3996 u76 76),(R Z7528 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5283 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1758 98),(R Z5968 u77 77),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u126 Z2809 126),Z6822,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4372,(R Z7753 u28 28),Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4707 u63 63) u127 127),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1121,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z6190,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3197 126),(R Z7056 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4859 u76 76) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1369 91),Z5705,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2257,Z6404,Z2257,Z2257⟩,⟨Z3524,Z7282,Z3524,Z3524⟩⟩,⟨⟨Z695,Z5019,Z695,Z695⟩,⟨(R u91 Z1591 91),(R Z5809 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z6650,Z2560,Z2560⟩,⟨(R Z4042 u76 76),(R Z7593 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u84 Z905 84),Z5310,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨(R (R Z2873 u117 117) u127 127),Z6870,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4432,(R Z7821 u116 116),Z4432,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4516,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),Z5376,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u98 Z1846 98),Z6058,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4745 u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5601,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2083,(R Z6260 u77 77),Z2083,Z2083⟩,⟨Z3359,(R Z7118 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z486,(R Z4887 u76 76),Z486,Z486⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5750,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2310,Z6460,Z2310,Z2310⟩,⟨Z3689,(R Z7392 u77 77),Z3689,Z3689⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z5054,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R Z1658 u128 128),(R (R Z5846 u63 63) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2656,Z6742,Z2656,Z2656⟩,⟨Z4204,Z7667,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4580,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u23 23),Z5403,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1902,Z6118,Z1902,Z1902⟩,⟨(R u121 Z2961 121),(R Z6957 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4789 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1227 84),(R (R Z5651 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2166,(R Z6310 u28 28),Z2166,Z2166⟩,⟨Z3422,(R Z7161 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z550,Z4921,Z550,Z550⟩,⟨Z1484,(R (R Z5773 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2429,Z6518,Z2429,Z2429⟩,⟨Z3821,Z7483,Z3821,Z3821⟩⟩,⟨⟨Z811,Z5260,Z811,Z811⟩,⟨(R u98 Z1743 98),(R (R Z5867 u63 63) u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2678,(R Z6783 u28 28),Z2678,Z2678⟩,⟨Z4274,Z7722,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4646 u63 63) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5520 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6166,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7024,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4840 u76 76) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5691,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2245,(R Z6362 u28 28),Z2245,Z2245⟩,⟨Z3488,(R Z7250 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z652,(R (R Z4990 u63 63) u127 127),Z652,Z652⟩,⟨Z1547,(R Z5793 u107 107),Z1547,Z1547⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6568 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨(R Z4008 u76 76),Z7546,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z882,(R (R Z5291 u63 63) u127 127),Z882,Z882⟩,⟨(R u98 Z1762 98),Z5976,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u126 Z2816 126),(R Z6837 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4388 u107 107),(R Z7763 u28 28),(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4716 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1126,Z5563,Z1126,Z1126⟩,⟨(R u40 Z2031 40),Z6200,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 Z3208 126),(R (R Z7066 u77 77) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,(R (R Z4864 u76 76) u117 117),Z440,Z440⟩,⟨(R u91 Z1375 91),Z5715,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2261,Z6414,Z2261,Z2261⟩,⟨Z3550,(R Z7301 u77 77),Z3550,Z3550⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R Z5027 u107 107),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5815 u63 63) u107 107) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z6668 u116 116),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4060,Z7599,Z4060,Z4060⟩⟩,⟨⟨Z910,Z5338,Z910,Z910⟩,⟨Z1797,Z6020,Z1797,Z1797⟩,⟨(R (R Z2877 u117 117) u127 127),Z6878,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4452,(R Z7838 u116 116),Z4452,Z4452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4474,(R Z7852 u116 116),(R u1 Z4 1)⟩,⟨(R (R (R Z942 u20 20) u23 23) u27 27),Z5355,(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨(R Z1817 u107 107),Z6030,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u40 Z2897 40),(R Z6885 u77 77),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4725 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2038 40),(R Z6226 u116 116),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3320,Z7076,Z3320,Z3320⟩⟩,⟨⟨Z456,(R (R Z4870 u76 76) u107 107),Z456,Z456⟩,⟨(R u91 Z1384 91),(R (R Z5737 u63 63) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2280,Z6428,Z2280,Z2280⟩,⟨Z3610,(R Z7337 u77 77),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R Z5038 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1635,(R (R Z5827 u63 63) u127 127),Z1635,Z1635⟩,⟨Z2619,(R Z6704 u116 116),Z2619,Z2619⟩,⟨Z4084,(R Z7621 u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4539 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R Z5382 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,Z6076,Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z6917 u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z290,(R (R (R Z4750 u63 63) u76 76) u127 127),Z290,Z290⟩,⟨Z1210,Z5625,Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z6284 u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,(R Z7131 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z491,(R (R (R Z4893 u63 63) u76 76) u127 127),Z491,Z491⟩,⟨(R u84 Z1431 84),(R Z5756 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6484,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3696,Z7417,Z3696,Z3696⟩⟩,⟨⟨Z794,Z5202,Z794,Z794⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5854,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2662 u116 116),Z6751,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4232,Z7682,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4600 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z5409,Z1070,Z1070⟩,⟨(R Z1922 u117 117),(R Z6130 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4797 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1268 121),(R Z5663 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6328,Z2196,Z2196⟩,⟨Z3441,(R Z7192 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z559,(R (R Z4936 u63 63) u127 127),Z559,Z559⟩,⟨(R Z1499 u77 77),(R (R Z5778 u63 63) u127 127),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2451 u127 127),Z6532,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3868,Z7508,Z3868,Z3868⟩⟩,⟨⟨(R u1 Z827 1),Z5270,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1751 98),(R (R Z5872 u63 63) u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2731,Z6800,Z2731,Z2731⟩,⟨Z4292,(R Z7737 u28 28),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4680 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,Z5534,Z1107,Z1107⟩,⟨(R u7 Z1993 7),Z6176,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7041,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4845 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R (R Z5697 u63 63) u127 127),Z1331,Z1331⟩,⟨Z2250,Z6376,Z2250,Z2250⟩,⟨Z3503,Z7259,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5006,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1579 u15 15) u23 23) u27 27) u63 63),(R Z5799 u107 107),(R (R (R (R Z1579 u15 15) u23 23) u27 27) u63 63),(R (R (R (R Z1579 u15 15) u23 23) u27 27) u63 63)⟩,⟨(R u57 Z2518 57),(R Z6596 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4022 u76 76),(R Z7568 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨(R u84 Z894 84),Z5301,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1768,Z5986,Z1768,Z1768⟩,⟨Z2828,(R (R Z6846 u28 28) u116 116),Z2828,Z2828⟩,⟨(R Z4405 u117 117),(R (R Z7768 u28 28) u116 116),(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4482,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z950 84),(R (R Z5362 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1825 40),Z6044,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6889,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4731 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5581 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2047 40),(R Z6236 u77 77),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨Z465,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z465,Z465⟩,⟨(R u91 Z1388 91),Z5741,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6442 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3644,(R (R Z7359 u28 28) u77 77),Z3644,Z3644⟩⟩,⟨⟨Z758,Z5045,Z758,Z758⟩,⟨Z1644,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1644,Z1644⟩,⟨Z2625,Z6713,Z2625,Z2625⟩,⟨Z4104,(R Z7641 u116 116),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4551 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5387 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1888,(R Z6096 u116 116),Z1888,Z1888⟩,⟨(R u121 Z2954 121),(R Z6928 u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,(R Z4777 u76 76),Z296,Z296⟩,⟨(R u84 Z1220 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2131 u107 107),Z6296,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3385,(R Z7136 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1447,Z1447⟩,⟨Z2401,(R Z6494 u28 28),Z2401,Z2401⟩,⟨Z3754,(R Z7449 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z804,Z5222,Z804,Z804⟩,⟨(R u65 Z1700 65),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6757,Z2667,Z2667⟩,⟨Z4244,(R (R Z7695 u28 28) u116 116),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z5414 u63 63) u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6144,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),(R Z6995 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4824 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5673 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2206,Z6348,Z2206,Z2206⟩,⟨Z3447,(R Z7217 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z606,Z4949,Z606,Z606⟩,⟨(R u126 Z1536 126),(R Z5784 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u40 Z2459 40),(R Z6546 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨(R Z3976 u76 76),(R Z7520 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5276 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1755 98),Z5960,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6812,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4308,(R Z7750 u28 28),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4692 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,Z5544,Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z6184,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7047,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4854 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1339,(R (R Z5701 u63 63) u127 127),Z1339,Z1339⟩,⟨Z2254,(R Z6396 u116 116),Z2254,Z2254⟩,⟨Z3519,Z7279,Z3519,Z3519⟩⟩,⟨⟨Z689,Z5016,Z689,Z689⟩,⟨(R u91 Z1584 91),(R Z5805 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2547 121),Z6644,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7588 u28 28),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5306 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1777,Z5996,Z1777,Z1777⟩,⟨Z2857,Z6865,Z2857,Z2857⟩,⟨(R (R Z4420 u63 63) u127 127),(R Z7785 u116 116),(R (R Z4420 u63 63) u127 127),(R (R Z4420 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4498 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z997 84),(R Z5373 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1836 40),Z6052,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R Z4740 u76 76),Z267,Z267⟩,⟨Z1177,(R (R Z5585 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u40 (R Z2054 u8 8) 40),(R Z6252 u77 77),(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨Z3353,(R Z7108 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z483,(R Z4883 u76 76),Z483,Z483⟩,⟨(R u91 Z1392 91),(R (R Z5746 u63 63) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2294 u76 76),Z6450,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3651,(R Z7384 u77 77),Z3651,Z3651⟩⟩,⟨⟨Z777,(R (R Z5050 u63 63) u127 127),Z777,Z777⟩,⟨(R Z1655 u128 128),(R Z5839 u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2632,Z6737,Z2632,Z2632⟩,⟨(R (R Z4120 u63 63) u127 127),(R (R Z7650 u28 28) u116 116),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4560,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5396 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1897,Z6112,Z1897,Z1897⟩,⟨(R u121 Z2958 121),Z6942,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R Z4782 u76 76),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨Z1224,(R Z5648 u117 117),Z1224,Z1224⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z6304,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3413,(R Z7156 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4901 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1464,Z5769,Z1464,Z1464⟩,⟨(R Z2423 u15 15),Z6508,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3799,Z7476,Z3799,Z3799⟩⟩,⟨⟨Z808,Z5233,Z808,Z808⟩,⟨(R u98 Z1739 98),(R Z5864 u117 117),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2672,(R Z6772 u77 77),Z2672,Z2672⟩,⟨Z4264,Z7719,Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4636 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5513,Z1082,Z1082⟩,⟨(R (R Z1974 u104 104) u110 110),Z6160,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7000 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1288,Z1288⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,⟨Z3471,Z7232,Z3471,Z3471⟩⟩,⟨⟨(R Z621 u15 15),Z4971,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1544 126),(R (R Z5788 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2487,(R (R Z6562 u28 28) u116 116),Z2487,Z2487⟩,⟨(R Z4000 u76 76),(R (R Z7529 u28 28) u116 116),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z859,(R (R (R Z5284 u63 63) u107 107) u127 127),Z859,Z859⟩,⟨(R u98 Z1759 98),Z5970,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u126 Z2812 126),Z6823,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4376,(R Z7755 u28 28),Z4376,Z4376⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4708 u63 63) u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1123,Z5559,Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z6192,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3199 126),(R (R Z7058 u28 28) u77 77),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4861 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R (R Z5706 u63 63) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2258,Z6408,Z2258,Z2258⟩,⟨Z3545,Z7287,Z3545,Z3545⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R (R Z5020 u63 63) u127 127),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R Z1603 u127 127),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z6652,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,⟨(R Z4044 u76 76),(R Z7594 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5311 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z6008,Z1788,Z1788⟩,⟨(R Z2874 u117 117),Z6871,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4437,Z7827,Z4437,Z4437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4518 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),Z5377,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u98 Z1848 98),Z6060,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2946 57),(R Z6899 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4746 u76 76),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5606,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2086 57),(R Z6268 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z7122,Z3372,Z3372⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4888 u63 63) u76 76) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1424 91),(R (R Z5751 u63 63) u127 127),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2313,Z6468,Z2313,Z2313⟩,⟨Z3690,(R (R Z7395 u77 77) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R Z5055 u63 63) u127 127),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1659,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1659,Z1659⟩,⟨Z2657,Z6744,Z2657,Z2657⟩,⟨Z4208,Z7674,Z4208,Z4208⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4585 u63 63) u127 127),Z35,Z35⟩,⟨(R Z1047 u23 23),(R Z5404 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1908,Z6120,Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4790 u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1232,(R (R Z5652 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u98 Z2171 98),(R Z6312 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3425,Z7162,Z3425,Z3425⟩⟩,⟨⟨Z551,Z4927,Z551,Z551⟩,⟨Z1495,Z5774,Z1495,Z1495⟩,⟨Z2431,Z6522,Z2431,Z2431⟩,⟨Z3823,(R Z7486 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z814 1),Z5261,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1744 98),(R (R Z5868 u63 63) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2680,Z6786,Z2680,Z2680⟩,⟨Z4276,Z7727,Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4648 u63 63) u127 127),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5522,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6168,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7025 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4841 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5692 u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2246,(R Z6364 u28 28),Z2246,Z2246⟩,⟨Z3491,(R Z7251 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z653,(R Z4993 u107 107),Z653,Z653⟩,⟨Z1553,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u128 128),Z6576,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨(R Z4012 u76 76),Z7553,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R Z885 u20 20),Z5295,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u98 Z1763 98),Z5978,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u126 Z2818 126),(R Z6841 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4392,(R (R Z7764 u28 28) u116 116),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1127,Z5564,Z1127,Z1127⟩,⟨(R u40 Z2032 40),Z6208,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7067 u77 77),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z443,(R Z4865 u76 76),Z443,Z443⟩,⟨(R u91 Z1376 91),(R (R Z5716 u63 63) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2262,Z6416,Z2262,Z2262⟩,⟨Z3551,(R Z7303 u77 77),Z3551,Z3551⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u98 Z2596 98),Z6672,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z4068,Z7612,Z4068,Z4068⟩⟩,⟨⟨Z915,(R (R Z5351 u63 63) u127 127),Z915,Z915⟩,⟨(R Z1813 u107 107),(R Z6022 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2878,(R Z6879 u116 116),Z2878,Z2878⟩,⟨(R Z4456 u117 117),Z7839,(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4476,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z943 u23 23) u27 27),Z5356,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z1818,Z6032,Z1818,Z1818⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6886,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4728 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5577 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2041 40),(R Z6228 u116 116),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3321,Z7078,Z3321,Z3321⟩⟩,⟨⟨Z459,(R (R Z4871 u76 76) u107 107),Z459,Z459⟩,⟨(R u91 Z1385 91),Z5738,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2282,Z6434,Z2282,Z2282⟩,⟨Z3611,(R Z7347 u77 77),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),Z5040,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,(R (R Z5831 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2620,Z6708,Z2620,Z2620⟩,⟨(R Z4088 u107 107),Z7622,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4540 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1013 84),(R Z5383 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,Z6080,Z1873,Z1873⟩,⟨(R u121 Z2951 121),(R Z6920 u77 77),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,(R Z4768 u76 76),Z293,Z293⟩,⟨(R u84 Z1213 84),(R Z5628 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2119 121),(R (R Z6288 u77 77) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,(R Z7133 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4894 u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1433,(R (R Z5757 u107 107) u117 117),Z1433,Z1433⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6486 u116 116),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3727,Z7428,Z3727,Z3727⟩⟩,⟨⟨Z798,(R Z5204 u117 117),Z798,Z798⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5855,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2663 u116 116),Z6752,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4236,(R Z7687 u116 116),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4612 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),Z5410,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),(R Z6132 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6986,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),Z5665,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6340,Z2198,Z2198⟩,⟨Z3443,Z7196,Z3443,Z3443⟩⟩,⟨⟨Z561,Z4946,Z561,Z561⟩,⟨(R u126 Z1530 126),Z5780,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6536 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z3895 u76 76),(R Z7510 u116 116),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5273 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1752 98),Z5954,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2732,(R Z6804 u116 116),Z2732,Z2732⟩,⟨Z4296,(R Z7738 u28 28),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4684,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5535,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6178,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7042,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4847 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5698 u117 117),Z1336,Z1336⟩,⟨Z2251,Z6380,Z2251,Z2251⟩,⟨Z3505,Z7272,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5007,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1580 91),(R Z5800 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2535 121),Z6600,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4024 u76 76),Z7572,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨Z897,(R (R Z5302 u63 63) u127 127),Z897,Z897⟩,⟨Z1770,Z5988,Z1770,Z1770⟩,⟨(R Z2848 u23 23),(R Z6847 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨(R Z4408 u117 117),Z7776,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4484,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5369 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1827,Z6046,Z1827,Z1827⟩,⟨(R (R Z2928 u104 104) u128 128),Z6890,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4732 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5582 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 Z2051 40),(R Z6240 u77 77),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z3328,(R Z7093 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z472,(R Z4878 u76 76),Z472,Z472⟩,⟨(R u91 Z1389 91),(R (R Z5742 u63 63) u127 127),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6444 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3645,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z770,(R (R Z5046 u63 63) u127 127),Z770,Z770⟩,⟨Z1646,Z5835,Z1646,Z1646⟩,⟨Z2626,Z6724,Z2626,Z2626⟩,⟨(R Z4108 u117 117),(R Z7646 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4552 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5388 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1893,Z6100,Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z6934,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,(R Z4779 u76 76),Z297,Z297⟩,⟨(R u84 Z1221 84),Z5641,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2136,Z6298,Z2136,Z2136⟩,⟨Z3386,Z7139,Z3386,Z3386⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4898 u76 76) u117 117),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1458,Z5761,Z1458,Z1458⟩,⟨Z2402,(R Z6496 u28 28),Z2402,Z2402⟩,⟨Z3756,(R Z7450 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z805 u76 76),Z5223,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1701 65),Z5860,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z6758,Z2668,Z2668⟩,⟨Z4248,(R Z7696 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4624,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5415,Z1076,Z1076⟩,⟨(R u98 Z1956 98),Z6146,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u57 Z3021 57),(R Z6997 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5674 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨Z3449,Z7221,Z3449,Z3449⟩⟩,⟨⟨Z609,Z4950,Z609,Z609⟩,⟨(R u126 Z1539 126),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u40 Z2463 40),(R Z6548 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨(R Z3984 u76 76),(R Z7525 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5280 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1756 98),Z5962,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6814,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4311 u63 63) u127 127),(R Z7751 u28 28),(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,Z5549,Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6186,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7049,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4857 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,(R Z5702 u117 117),Z1340,Z1340⟩,⟨Z2255,Z6398,Z2255,Z2255⟩,⟨Z3521,Z7280,Z3521,Z3521⟩⟩,⟨⟨Z690,(R Z5017 u117 117),Z690,Z690⟩,⟨(R u91 Z1585 91),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2548 121),(R Z6646 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4038 u76 76),(R Z7590 u28 28),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨(R u84 Z903 84),(R Z5308 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,Z6002,Z1779,Z1779⟩,⟨Z2858,Z6866,Z2858,Z2858⟩,⟨Z4424,Z7791,Z4424,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4506,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z998 84),Z5374,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1837 40),Z6054,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4742 u76 76) u107 107),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1182,(R (R Z5586 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u40 (R Z2055 u8 8) 40),(R (R Z6254 u28 28) u77 77),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z3355,Z7112,Z3355,Z3355⟩⟩,⟨⟨Z484,(R Z4884 u76 76),Z484,Z484⟩,⟨(R u91 Z1393 91),(R Z5748 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,Z6452,Z2295,Z2295⟩,⟨Z3663,(R Z7385 u77 77),Z3663,Z3663⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5052 u117 117),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R Z1656 u128 128),Z5841,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2651,(R Z6738 u28 28),Z2651,Z2651⟩,⟨Z4192,(R Z7651 u28 28),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z5401,Z1032,Z1032⟩,⟨Z1898,Z6114,Z1898,Z1898⟩,⟨(R u121 Z2959 121),Z6953,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z6306,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3415,Z7159,Z3415,Z3415⟩⟩,⟨⟨Z547,(R (R (R Z4902 u63 63) u76 76) u127 127),Z547,Z547⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5771,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6510,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3800,(R Z7477 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R Z809 u76 76),Z5245,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u98 Z1740 98),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2674,(R Z6773 u77 77),Z2674,Z2674⟩,⟨Z4268,Z7720,Z4268,Z4268⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4640,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1088,(R Z5517 u117 117),Z1088,Z1088⟩,⟨Z1977,(R Z6162 u116 116),Z1977,Z1977⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7003,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4838 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1296,Z5685,Z1296,Z1296⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,⟨Z3472,(R Z7238 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z623 u15 15),Z4983,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u126 Z1545 126),(R Z5789 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z6564 u28 28) u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R Z4002 u76 76),(R Z7530 u28 28),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z864,Z5289,Z864,Z864⟩,⟨(R u98 Z1760 98),Z5972,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u126 Z2813 126),(R Z6827 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4380,(R (R Z7757 u28 28) u116 116),Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4709 u117 117),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1124,Z5561,Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R Z6194 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),(R Z7062 u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4862 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),(R (R Z5707 u63 63) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2259,(R Z6410 u28 28),Z2259,Z2259⟩,⟨Z3546,(R Z7295 u77 77),Z3546,Z3546⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),(R Z5023 u107 107),(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨Z1606,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6664,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R Z7595 u28 28) u116 116),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨Z907,(R (R Z5312 u63 63) u127 127),Z907,Z907⟩,⟨Z1790,Z6014,Z1790,Z1790⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6872 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4440,(R Z7828 u116 116),Z4440,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1004 84),Z5379,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1853,(R Z6062 u28 28),Z1853,Z1853⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,(R (R Z4747 u76 76) u117 117),Z287,Z287⟩,⟨(R (R Z1206 u8 8) u23 23),(R (R Z5607 u63 63) u127 127),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u57 Z2089 57),(R Z6270 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R Z7126 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R Z4889 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R (R Z5752 u63 63) u127 127),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6470,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3691,(R (R Z7397 u77 77) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R Z784 u8 8),(R (R Z5056 u63 63) u127 127),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u1 Z1672 1),Z5850,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,(R Z6746 u116 116),Z2658,Z2658⟩,⟨Z4216,Z7675,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4587 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u23 23),Z5405,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1919,Z6124,Z1919,Z1919⟩,⟨(R u121 Z2963 121),Z6965,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4793 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R Z5654 u107 107),Z1235,Z1235⟩,⟨(R u98 Z2177 98),Z6316,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3427,(R Z7168 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z553,(R Z4933 u117 117),Z553,Z553⟩,⟨(R Z1496 u77 77),(R Z5775 u117 117),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6524,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3824,(R Z7491 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z817 1),Z5266,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1746 98),(R Z5869 u117 117),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2683,Z6787,Z2683,Z2683⟩,⟨Z4284,(R Z7728 u116 116),Z4284,Z4284⟩⟩⟩,⟨⟨⟨Z88,(R Z4660 u117 117),Z88,Z88⟩,⟨Z1103,Z5525,Z1103,Z1103⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6170 u77 77),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7026,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4842 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,Z5693,Z1322,Z1322⟩,⟨Z2247,Z6366,Z2247,Z2247⟩,⟨Z3498,(R Z7253 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z654,Z4997,Z654,Z654⟩,⟨(R (R (R Z1574 u15 15) u23 23) u27 27),(R Z5796 u107 107),(R (R (R Z1574 u15 15) u23 23) u27 27),(R (R (R Z1574 u15 15) u23 23) u27 27)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6578,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7554,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R Z887 u20 20),Z5296,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u98 Z1764 98),Z5980,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R Z2821 u117 117),(R Z6842 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4396,(R Z7765 u28 28),Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1128,(R (R Z5565 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u40 Z2033 40),Z6210,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3317,Z7070,Z3317,Z3317⟩⟩,⟨⟨Z452,(R Z4866 u76 76),Z452,Z452⟩,⟨(R u91 Z1377 91),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2264,Z6422,Z2264,Z2264⟩,⟨Z3606,(R Z7314 u77 77),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z736 71),Z5031,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5818,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u98 Z2605 98),(R Z6694 u116 116),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z4072,(R Z7616 u116 116),Z4072,Z4072⟩⟩,⟨⟨Z917,Z5352,Z917,Z917⟩,⟨Z1814,(R Z6024 u116 116),Z1814,Z1814⟩,⟨(R u40 Z2884 40),Z6880,(R u40 Z2884 40),(R u40 Z2884 40)⟩,⟨Z4460,(R Z7849 u116 116),Z4460,Z4460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4478 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5358,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u40 Z1823 40),Z6036,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2908,Z6887,Z2908,Z2908⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4729 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5578,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2042 40),Z6232,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3322,Z7081,Z3322,Z3322⟩⟩,⟨⟨Z461,(R (R Z4873 u76 76) u107 107),Z461,Z461⟩,⟨(R u91 Z1386 91),(R Z5739 u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2285,Z6436,Z2285,Z2285⟩,⟨Z3613,(R (R Z7356 u28 28) u77 77),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5041 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1638,(R Z5832 u117 117),Z1638,Z1638⟩,⟨Z2622,(R Z6710 u116 116),Z2622,Z2622⟩,⟨Z4092,Z7637,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4544,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R Z5384 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1876,Z6092,Z1876,Z1876⟩,⟨(R u121 Z2952 121),(R (R Z6922 u28 28) u77 77),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,(R Z4774 u76 76),Z294,Z294⟩,⟨(R u84 Z1215 84),(R (R Z5631 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2126 121),(R Z6292 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R Z7134 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z4895 u76 76),Z493,Z493⟩,⟨(R u84 Z1435 84),(R Z5758 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6488 u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3732,Z7438,Z3732,Z3732⟩⟩,⟨⟨Z799,Z5206,Z799,Z799⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5856 u63 63) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2664 u116 116),Z6753,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4239 u117 117),(R Z7691 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1073 u117 117),(R (R Z5411 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6988,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4821 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),Z5670,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,(R Z6342 u116 116),Z2200,Z2200⟩,⟨Z3445,Z7198,Z3445,Z3445⟩⟩,⟨⟨Z564,Z4947,Z564,Z564⟩,⟨(R u126 Z1533 126),Z5781,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6542 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z3939 u107 107),Z7516,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u65 Z843 65),Z5274,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1753 98),Z5956,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2735,(R Z6808 u28 28),Z2735,Z2735⟩,⟨(R Z4300 u117 117),(R (R Z7739 u28 28) u116 116),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4688,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,Z5540,Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z6180,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3120 u128 128),(R Z7043 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z5699,Z1337,Z1337⟩,⟨Z2252,Z6392,Z2252,Z2252⟩,⟨Z3506,Z7274,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5012 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1581,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1581,Z1581⟩,⟨(R u121 Z2541 121),Z6632,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4028 u76 76),(R Z7578 u28 28),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨Z899,Z5304,Z899,Z899⟩,⟨Z1771,(R Z5990 u28 28),Z1771,Z1771⟩,⟨(R (R Z2849 u23 23) u63 63),Z6850,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩,⟨Z4412,Z7783,Z4412,Z4412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4486,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),Z5371,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1828,Z6048,Z1828,Z1828⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6891 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z247,(R Z4734 u76 76),Z247,Z247⟩,⟨(R u71 Z1174 71),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 (R Z2052 u8 8) 40),(R Z6244 u77 77),(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z473,(R Z4881 u76 76),Z473,Z473⟩,⟨(R u91 Z1390 91),Z5744,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6446,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3647,(R Z7364 u77 77),Z3647,Z3647⟩⟩,⟨⟨Z771,(R Z5047 u117 117),Z771,Z771⟩,⟨Z1649,(R (R Z5836 u63 63) u127 127),Z1649,Z1649⟩,⟨Z2630,Z6725,Z2630,Z2630⟩,⟨Z4112,(R Z7648 u28 28),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4554 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5389 u63 63) u107 107) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1894,Z6104,Z1894,Z1894⟩,⟨(R u121 Z2956 121),(R Z6936 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R (R Z4780 u76 76) u117 117),Z298,Z298⟩,⟨Z1222,Z5645,Z1222,Z1222⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z6300,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3388,(R Z7143 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4899 u76 76) u117 117),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1459,(R (R Z5767 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2403,Z6500,Z2403,Z2403⟩,⟨Z3757,(R (R Z7451 u28 28) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R Z806 u76 76),Z5224,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z6760,Z2669,Z2669⟩,⟨(R (R Z4249 u63 63) u127 127),Z7699,(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4628,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1077,(R (R Z5416 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u98 Z1957 98),Z6148,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3032 57),(R Z6998 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4834 u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R Z5675 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2208,Z6352,Z2208,Z2208⟩,⟨Z3469,Z7223,Z3469,Z3469⟩⟩,⟨⟨Z618,(R (R Z4951 u63 63) u127 127),Z618,Z618⟩,⟨(R u126 Z1541 126),Z5786,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u40 Z2472 40),(R Z6554 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨(R Z3988 u76 76),(R Z7527 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5281 u107 107) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1757 98),Z5964,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6816 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4312 u63 63) u127 127),(R (R Z7752 u28 28) u116 116),(R (R Z4312 u63 63) u127 127),(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R Z4696 u117 117),Z141,Z141⟩,⟨Z1119,(R (R Z5555 u107 107) u117 117),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z6188,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7052,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1368 91),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2256,Z6400,Z2256,Z2256⟩,⟨Z3522,(R Z7281 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z692,Z5018,Z692,Z692⟩,⟨(R u91 Z1590 91),(R (R Z5807 u107 107) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2556 u117 117),(R Z6648 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4040 u76 76),(R Z7591 u28 28),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1782,Z6004,Z1782,Z1782⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6867 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4428,(R Z7796 u116 116),Z4428,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4510 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),Z5375,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1838,Z6056,Z1838,Z1838⟩,⟨(R u57 Z2941 57),Z6897,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4744 u76 76),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1197,(R (R Z5597 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u40 (R Z2056 u8 8) 40),(R (R Z6256 u28 28) u77 77),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z3357,(R Z7116 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z485,(R Z4886 u76 76),Z485,Z485⟩,⟨(R u91 Z1421 91),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2308,(R Z6456 u28 28),Z2308,Z2308⟩,⟨Z3670,(R (R Z7386 u77 77) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R Z1657 u128 128),(R (R Z5842 u63 63) u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2652,Z6741,Z2652,Z2652⟩,⟨Z4200,Z7654,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4576 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u23 23),(R (R Z5402 u63 63) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1899,Z6116,Z1899,Z1899⟩,⟨(R u121 Z2960 121),Z6955,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4787 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1226 84),Z5650,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u98 Z2164 98),Z6308,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3420,Z7160,Z3420,Z3420⟩⟩,⟨⟨Z548,(R (R (R Z4903 u63 63) u76 76) u127 127),Z548,Z548⟩,⟨Z1475,Z5772,Z1475,Z1475⟩,⟨(R (R Z2427 u15 15) u63 63),Z6512,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3818,Z7478,Z3818,Z3818⟩⟩,⟨⟨(R Z810 u76 76),Z5256,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u98 Z1741 98),Z5866,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2677,Z6782,Z2677,Z2677⟩,⟨Z4272,(R Z7721 u116 116),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5518,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6164 u116 116),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R Z4839 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5686 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2244,Z6360,Z2244,Z2244⟩,⟨Z3473,Z7242,Z3473,Z3473⟩⟩,⟨⟨(R Z625 u15 15),Z4989,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 Z1546 126),(R (R Z5792 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6566 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z4004 u76 76),Z7533,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z869,Z5290,Z869,Z869⟩,⟨(R u98 Z1761 98),Z5974,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u126 Z2815 126),Z6833,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4384,(R Z7758 u28 28),Z4384,Z4384⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4712 u117 117),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1125,(R Z5562 u117 117),Z1125,Z1125⟩,⟨(R Z2024 u104 104),(R Z6196 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3206 126),(R Z7064 u77 77),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4863 u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 Z1373 91),(R Z5713 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2260,(R Z6412 u28 28),Z2260,Z2260⟩,⟨Z3547,(R (R Z7297 u28 28) u77 77),Z3547,Z3547⟩⟩,⟨⟨(R (R Z702 u77 77) u110 110),(R (R Z5025 u107 107) u117 117),(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨Z1614,(R Z5814 u107 107),Z1614,Z1614⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z6666 u116 116),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4056,(R Z7596 u28 28),Z4056,Z4056⟩⟩,⟨⟨Z908,(R Z5336 u117 117),Z908,Z908⟩,⟨Z1794,Z6016,Z1794,Z1794⟩,⟨(R Z2876 u127 127),Z6873,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4448,Z7837,Z4448,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),Z5380,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u98 Z1859 98),(R Z6064 u28 28),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6907 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z288,(R Z4748 u76 76),Z288,Z288⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5616 u63 63) u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2095 57),(R Z6272 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R Z7128 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z489 u76 76),(R Z4891 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1427 91),(R Z5754 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6472,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3692,Z7405,Z3692,Z3692⟩⟩,⟨⟨Z787,Z5197,Z787,Z787⟩,⟨(R u1 Z1675 1),(R (R Z5851 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2660 u116 116),(R Z6748 u77 77),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4224,(R Z7676 u116 116),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4594 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,Z5406,Z1051,Z1051⟩,⟨(R Z1920 u117 117),Z6126,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2964 121),Z6976,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4794 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z5661,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u110 110),Z6324,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3428,(R Z7182 u77 77),Z3428,Z3428⟩⟩,⟨⟨Z555,Z4934,Z555,Z555⟩,⟨(R Z1497 u77 77),Z5776,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2449 u107 107),(R Z6526 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3854,Z7495,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5267 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1749 98),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2691 u20 20),Z6789,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4286,Z7729,Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4662,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z5527,Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6172 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7031,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4843 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1326,Z5695,Z1326,Z1326⟩,⟨Z2248,Z6368,Z2248,Z2248⟩,⟨Z3500,(R (R Z7255 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z657,Z5000,Z657,Z657⟩,⟨(R (R (R Z1577 u15 15) u23 23) u63 63),(R Z5797 u107 107),(R (R (R Z1577 u15 15) u23 23) u63 63),(R (R (R Z1577 u15 15) u23 23) u63 63)⟩,⟨(R u57 Z2509 57),Z6580,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7555 u116 116),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5297 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨Z2825,(R Z6844 u28 28),Z2825,Z2825⟩,⟨Z4400,(R (R Z7766 u28 28) u116 116),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4721,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R (R Z5571 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2035 40),Z6212,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3318,Z7071,Z3318,Z3318⟩⟩,⟨⟨Z453,(R (R (R Z4867 u63 63) u76 76) u127 127),Z453,Z453⟩,⟨(R u91 Z1378 91),(R (R Z5731 u63 63) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2267,Z6424,Z2267,Z2267⟩,⟨Z3608,(R (R Z7322 u28 28) u77 77),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z739 71),Z5034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5822 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),Z6698,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4076,Z7619,Z4076,Z4076⟩⟩,⟨⟨(R (R (R Z938 u20 20) u23 23) u27 27),Z5353,(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨(R Z1815 u107 107),Z6026,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2885,(R Z6881 u116 116),Z2885,Z2885⟩,⟨(R (R Z4467 u63 63) u127 127),Z7850,(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39241 ok39241)
