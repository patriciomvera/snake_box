import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s33208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1138794) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 819749697295401004) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 1130485979774369812) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712130791) (lf 6272559594774731063308) (lf 16712130791) (lf 16712130791))) (node (node (lf 221195) (lf 105560230330375) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 100062672371766) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1103475377931894816) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 7305604288900155785236) (lf 3277079) (lf 3277079))) (node (node (lf 12013756563) (lf 7379472334386467536924) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 9150593972437638709312) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269373646) (lf 134702926594110) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260743) (lf 122060287508512) (lf 3260743) (lf 3260743))) (node (node (lf 8043618171440365453450) (lf 119858981978166) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935583414) (lf 1117015860944126048) (lf 105565935583414) (lf 105565935583414)) (node (lf 61030211084363) (lf 5903624711100845686792) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473789) (lf 104465953521726) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597575) (lf 94565113888779) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 8043735273822407524396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1103512760522489876) (lf 14564270277) (lf 14564270277)) (node (lf 3113068) (lf 7453178237092054122508) (lf 3113068) (lf 3113068))) (node (node (lf 774704907278172292) (lf 1035944471588290644) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243495) (lf 1116992771199942710) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 1130494776941264932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178789) (lf 122055723646996) (lf 3178789) (lf 3178789))) (node (node (lf 954848892909928580) (lf 8486340029205837201436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 1026930673317609544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272225) (lf 134704671473726) (lf 15101272225) (lf 15101272225)) (node (lf 3490135) (lf 972885282657959972) (lf 3490135) (lf 3490135))) (node (node (lf 103914386186389) (lf 116561118134336) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171377) (lf 1130494775062216712) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 7010483398720960593928) (lf 1957999) (lf 1957999)) (node (lf 837755301926486044) (lf 14899675240) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 4630683653) (lf 1008906381418037302) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1026915280154820652) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5033730061) (lf 1130514567211335702) (lf 5033730061) (lf 5033730061)) (node (lf 3252619) (lf 7010510422517748121612) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 1035947770123173978) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 8412697184591615311930) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272265) (lf 134702523793446) (lf 15101272265) (lf 15101272265)) (node (lf 3178801) (lf 6272613645666841002010) (lf 3178801) (lf 3178801))) (node (node (lf 14564139159) (lf 981870486714236956) (lf 14564139159) (lf 14564139159)) (node (lf 1414164371814563866) (lf 8486529211176512684116) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 59930162520101) (lf 138001997692998) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457381) (lf 972886382303821862) (lf 3457381) (lf 3457381))) (node (node (lf 4228128799) (lf 14227783764) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 134705073684488) (lf 13624729795) (lf 13624729795)) (node (lf 679987) (lf 7010528434717234380808) (lf 679987) (lf 679987)) (node (lf 1116978477548142603) (lf 122058944872516) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 319495) (lf 1026922978950807610) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 8043645207327418089526) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 138001058578458) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 7453340366678639755276) (lf 3326217) (lf 3326217))) (node (node (lf 11879587985) (lf 1117019160754192486) (lf 11879587985) (lf 11879587985)) (node (lf 417811) (lf 8412670166292385923136) (lf 417811) (lf 417811)) (node (lf 122610245066907) (lf 1130512369530224682) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 101165405372442) (lf 3391803) (lf 3391803))) (node (node (lf 972878685320413320) (lf 102266124582956) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559197) (lf 1117018059967332438) (lf 12953559197) (lf 12953559197)) (node (lf 65428391780391) (lf 16846143592) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424627) (lf 7453340383171314171946) (lf 3424627) (lf 3424627))) (node (node (lf 106113677893777) (lf 136354072559706) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377215173) (lf 1130496974353940492) (lf 125908377215173) (lf 125908377215173)) (node (lf 1728691) (lf 999903580008202248) (lf 1728691) (lf 1728691)) (lf 14227767307)))) (node (node (node (node (lf 286731) (lf 819749693805658123) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 8486340038001930223660) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1130491477332590612) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2039929) (lf 972858892767887372) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 954873081225707592) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 8486484158687564480566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 981901281160872082) (lf 138001058627616) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277083) (lf 7010483405318030360596) (lf 3277083) (lf 3277083))) (node (node (lf 1946329107) (lf 774704904928591900) (lf 1946329107) (lf 1946329107)) (node (lf 105015777091751) (lf 1035933474525855808) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967062734) (lf 138001998348358) (lf 14967062734) (lf 14967062734)) (node (lf 3195211) (lf 7453250307880231714852) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236557) (lf 12214681654) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1103458883646619656) (lf 1581121) (lf 1581121)) (node (lf 58830516477995) (lf 7305586267904576503816) (lf 58830516477995) (lf 58830516477995)) (node (lf 3383707) (lf 118760410644548) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 837769590141796363) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 981879282807259180) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 1130491477466808342) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007229) (lf 6272613637970259607564) (lf 2007229) (lf 2007229))) (node (node (lf 385035) (lf 119852807929867) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 8043645209526441345082) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 1130507971080994852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211559) (lf 7010510428015306260502) (lf 3211559) (lf 3211559))) (node (node (lf 84023517546408279781031942) (lf 864776896133988380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1008922871206690900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 138001460822078) (lf 7181475939) (lf 7181475939)) (node (lf 3473755) (lf 7453250308979743342630) (lf 3473755) (lf 3473755))) (node (node (lf 88521223348365) (lf 125357211287616) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118368) (lf 134702523547656) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927727) (lf 6125057697579801018376) (lf 7449927727) (lf 7449927727)) (node (lf 954848891969896476) (lf 882809987549134910) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 11074084997) (lf 1035927979182309430) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 7379535399074901999670) (lf 58827831877675) (lf 58827831877675)) (node (lf 182526178525196) (lf 134700241584150) (lf 182526178525196) (lf 182526178525196)) (node (lf 3318163) (lf 972870987395973132) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 1117012562409111563) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 9150593969139103825978) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 1130514568285077542) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 7305631313796454940698) (lf 3309873) (lf 3309873))) (node (node (lf 12416360585) (lf 8412697168098940895260) (lf 12416360585) (lf 12416360585)) (node (lf 105015911276715) (lf 9150621005030519259220) (lf 105015911276715) (lf 105015911276715)) (node (lf 13134568226422340206628) (lf 138003206455370) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3228009) (lf 122060287557670) (lf 3228009) (lf 3228009))) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1103512759717183496) (lf 15235375299) (lf 15235375299)) (node (lf 2007267) (lf 7010555456314998652936) (lf 2007267) (lf 2007267)) (node (lf 11543863340) (lf 118760544206918) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1368199) (lf 102263641948218) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 864791191127326774) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695945) (lf 1130511268944838682) (lf 1695945) (lf 1695945)) (node (lf 3260685) (lf 891789699013197836) (lf 3260685) (lf 3260685))) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 981890277923536960) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 134701583761450) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522875) (lf 118757591416858) (lf 3522875) (lf 3522875))) (node (node (lf 50031738740763) (lf 11543429164) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 8486511200076538052698) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846534) (lf 5460866824533992112136) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408249) (lf 882806693846089776) (lf 3408249) (lf 3408249))) (node (node (lf 123708011454609) (lf 136354475212896) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276696404162) (lf 1130507969470382092) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2007253) (lf 7453367386077380771848) (lf 2007253) (lf 2007253)) (lf 14630871130)))) (node (node (node (node (lf 1106053) (lf 864785690750451723) (lf 1106053) (lf 1106053)) (node (lf 3020201989) (lf 7822284272944942678060) (lf 3020201989) (lf 3020201989)) (node (lf 57729259986953) (lf 134702523645972) (lf 57729259986953) (lf 57729259986953)) (node (lf 25233924200) (lf 6051225687487578062860) (lf 25233924200) (lf 25233924200))) (node (node (lf 3020136461) (lf 1026930675263766600) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 8486511180285328752694) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 1103490771094913056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3440925) (lf 7231862348601457147924) (lf 3440925) (lf 3440925))) (node (node (lf 10182981046450943836164) (lf 7379517370382741323804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 954873079279550536) (lf 135802102669479) (lf 135802102669479)) (node (lf 23623114784) (lf 16846143672) (lf 23623114784) (lf 23623114784)) (node (lf 3391829) (lf 7453277329477995986980) (lf 3391829) (lf 3391829))) (node (node (lf 1279039888305635340) (lf 12482953274) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1441187619047604256) (lf 1130485978969063432) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13355929156955920744490) (lf 5903651732698609958920) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539327) (lf 122059079745606) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1089541) (lf 954863185621057590) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 8412697176895033917484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979639883) (lf 1103475377260806166) (lf 58829979639883) (lf 58829979639883)) (node (lf 25636552814) (lf 7305631306099873546252) (lf 25636552814) (lf 25636552814))) (node (node (lf 1187979) (lf 123154631229526) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 864793390150582330) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419007622332438) (lf 134704671260708) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326247) (lf 101165136936982) (lf 3326247) (lf 3326247))) (node (node (lf 10134659209) (lf 9150449837458353291292) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 1117009263874195540) (lf 16711622839) (lf 16711622839)) (node (lf 6913024067) (lf 134704671522884) (lf 6913024067) (lf 6913024067)) (node (lf 3375457) (lf 122058140074022) (lf 3375457) (lf 3375457))) (node (node (lf 6936696433977169445004) (lf 116561655005256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1103489669972656136) (lf 1597507) (lf 1597507)) (node (lf 131407076245678) (lf 6494001586253917896712) (lf 131407076245678) (lf 131407076245678)) (node (lf 981870490002604060) (lf 972888582937722942) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 13221601413) (lf 900822189115768890) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 8264979114614571089974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1103472078994309146) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 7305703363693911605260) (lf 3514795) (lf 3514795))) (node (node (lf 3288604689) (lf 123152416636939) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 9150620990736868098106) (lf 12953460909) (lf 12953460909)) (node (lf 190221619118106) (lf 1103512761730449446) (lf 190221619118106) (lf 190221619118106)) (node (lf 3473717) (lf 6272640667264605274138) (lf 3473717) (lf 3473717))) (node (node (lf 14563942537) (lf 1008892085552283676) (lf 14563942537) (lf 14563942537)) (node (lf 9224227824150620029082) (lf 1035947767908483158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134155788370084) (lf 1130534361910591562) (lf 134155788370084) (lf 134155788370084)) (node (lf 3441003) (lf 828759099868315690) (lf 3441003) (lf 3441003))) (node (node (lf 53330676293649) (lf 15033172054) (lf 53330676293649) (lf 53330676293649)) (node (lf 5704851525) (lf 1103466580496564236) (lf 5704851525) (lf 5704851525)) (node (lf 2023651) (lf 882806691161735176) (lf 2023651) (lf 2023651)) (node (lf 12483354682) (lf 122060287852618) (lf 12483354682) (lf 12483354682)))) (node (node (node (lf 9740205138888510980100) (lf 1116994971498381370) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416805) (lf 8412616117599299239990) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843345) (lf 134704671178778) (lf 1843345) (lf 1843345)) (node (lf 3244303) (lf 118756651892748) (lf 3244303) (lf 3244303))) (node (node (lf 3422773267) (lf 116558702215196) (lf 3422773267) (lf 3422773267)) (node (lf 20669939748) (lf 8265123235300205346880) (lf 20669939748) (lf 20669939748)) (node (lf 15101305051) (lf 138001058758704) (lf 15101305051) (lf 15101305051)) (node (lf 3408193) (lf 7305703374689027883040) (lf 3408193) (lf 3408193))) (node (node (lf 85232590957989897410068490) (lf 126455380754476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592287) (lf 9150612001129799385178) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365720617126) (lf 6493884492663606050824) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506553) (lf 972886382974910512) (lf 3506553) (lf 3506553))) (node (node (lf 2885984291) (lf 15435907174) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 1103492968776024076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147479) (lf 972886380290555912) (lf 8121147479) (lf 8121147479)) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 981879286095626284) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 864785693569187884) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 1130514567077117972) (lf 119310502125765) (lf 119310502125765)) (node (lf 1121531563521802424) (lf 828747003226963980) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6346382602072256233604) (lf 116557561380948) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1026920777712959542) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 138003608764448) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 7453367392674450538516) (lf 3178785) (lf 3178785))) (node (node (lf 10537312389) (lf 9150404801462079504412) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 8486484168583169130568) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025179297) (lf 138004682702958) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539285) (lf 122058140057636) (lf 3539285) (lf 3539285))) (node (node (lf 88521223397517) (lf 126456320278586) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421857) (lf 1130491476527284232) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315742765) (lf 6051252706886319079432) (lf 7315742765) (lf 7315742765)) (node (lf 10470121500) (lf 122059348181066) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 4630585349) (lf 981884780365135883) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 8412724198492798189612) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263322349706) (lf 138001058545686) (lf 113263322349706) (lf 113263322349706)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 136347495612427) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 954865382698156090) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026697) (lf 1103512761596231716) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260715) (lf 122060287426582) (lf 3260715) (lf 3260715))) (node (node (lf 12416458903) (lf 954848888681562140) (lf 12416458903) (lf 12416458903)) (node (lf 34638576115739) (lf 981901274113589332) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789603) (lf 1130514570432561222) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 7453340380972290916390) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 125357748158536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 1103492968507588616) (lf 13356277955) (lf 13356277955)) (node (lf 974931) (lf 7453232278088559411208) (lf 974931) (lf 974931)) (node (lf 1035913685262712860) (lf 1071961172301643838) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 7231862348606289805445) (lf 102260353220619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 9150422830154240180278) (lf 102815948431523) (lf 102815948431523)) (node (lf 1958095) (lf 1103475377529241626) (lf 1958095) (lf 1958095)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529))) (node (node (lf 1187981) (lf 1117018059967332363) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 8043681241621995257920) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 138001058709546) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408183) (lf 7453250302382673575962) (lf 3408183) (lf 3408183))) (node (node (lf 972865490509791368) (lf 9150611967044938924060) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559227) (lf 1035951066443415638) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616135) (lf 16846094440) (lf 61029942616135) (lf 61029942616135)) (node (lf 3285391) (lf 909828291207708714) (lf 3285391) (lf 3285391))) (node (node (lf 10625756967207516225552) (lf 16643981398) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021381) (lf 1103472078054785036) (lf 55531042021381) (lf 55531042021381)) (node (lf 2056403) (lf 7231979435594699227144) (lf 2056403) (lf 2056403)) (node (lf 12886040640) (lf 130856380121192) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 13490004101) (lf 981890277923356683) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292621) (lf 954863183674900534) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1130534358689366042) (lf 6107603027) (lf 6107603027)) (node (lf 3195157) (lf 6272586620770541846548) (lf 3195157) (lf 3195157))) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 9150566950839874437184) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 134704671359024) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 7305793446681575456800) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 105565330604086) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 1026943867457142880) (lf 106115691405487) (lf 106115691405487)) (node (lf 66527500755017) (lf 972854494452875272) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375485) (lf 891817192172601406) (lf 3375485) (lf 3375485))) (node (node (lf 11208532131) (lf 819749695953223724) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 134699570495500) (lf 56630687899719) (lf 56630687899719)) (node (lf 974903) (lf 999910177078067208) (lf 974903) (lf 974903)) (lf 15436144742))))) (node (node (node (node (node (lf 286725) (lf 16644104312) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 9150404810258172526636) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 1103466581033435156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712130743) (lf 828743704692031500) (lf 16712130743) (lf 16712130743))) (node (node (lf 352267) (lf 105560230330379) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 1116992771199778870) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 1130496975696117792) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 972862191839690772) (lf 3293463) (lf 3293463))) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 8486529200181396406336) (lf 105015777091763) (lf 105015777091763)) (node (lf 15034212570) (lf 138001461477438) (lf 15034212570) (lf 15034212570)) (node (lf 3293511) (lf 118757994070048) (lf 3293511) (lf 3293511))) (node (node (lf 981886983751221386) (lf 123157516910646) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105565935583406) (lf 1035953265735155812) (lf 105565935583406) (lf 105565935583406)) (node (lf 61030211084331) (lf 828743704423596040) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506557) (lf 1071961177267748926) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1204363) (lf 94567328989228) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 8412670155297269645356) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490495625) (lf 1130534358286712852) (lf 13490495625) (lf 13490495625)) (node (lf 2056413) (lf 972862191302819852) (lf 2056413) (lf 2056413))) (node (node (lf 139271) (lf 116555346771979) (lf 139271) (lf 139271)) (node (lf 7449468967) (lf 7379562422871689527354) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 1130496975964553252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195173) (lf 5903651740395191353366) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 837755299711893532) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9150611991234194735176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1013431976714764448) (lf 138003206357054) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359067) (lf 972886382169604132) (lf 3359067) (lf 3359067))) (node (node (lf 121506572230805) (lf 12885606464) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557171361) (lf 1103475376321282056) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449960551) (lf 7231844327605877866504) (lf 7449960551) (lf 7449960551)) (node (lf 864776894657298443) (lf 130856783380590) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 4630814725) (lf 1026920777309929483) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9150611975841031946284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182526178574404) (lf 134704671146006) (lf 182526178574404) (lf 182526178574404)) (node (lf 3260675) (lf 999890386136907788) (lf 3260675) (lf 3260675))) (node (node (lf 927837190414745734) (lf 1035947770391609434) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1369121227842879504) (lf 8486484160886587736122) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711950553) (lf 138001058676774) (lf 16711950553) (lf 16711950553)) (node (lf 3211569) (lf 828750302701420570) (lf 3211569) (lf 3211569))) (node (node (lf 10805747849) (lf 1026906483659030556) (lf 10805747849) (lf 10805747849)) (node (lf 1414162721943142426) (lf 1026937270387376212) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 1103512763877933126) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506533) (lf 999907980068044838) (lf 3506533) (lf 3506533))) (node (node (lf 2080595991) (lf 119860995244116) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 138003608567816) (lf 14161600707) (lf 14161600707)) (node (lf 1666396739890462770) (lf 7305676339897124077576) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1116978478823964700) (lf 909835983359918150) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 581639) (lf 1035930177937129530) (lf 581639) (lf 581639)) (node (lf 837765199679471754) (lf 8265006136212335362102) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 1103486372645683226) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 7453367388276404027404) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 136347495776267) (lf 1319057) (lf 1319057)) (node (lf 3959873587) (lf 8486457142587358347328) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1130514568553513002) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440955) (lf 7453340374375221149722) (lf 3440955) (lf 3440955))) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1117019159478976598) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 138004683014254) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506547) (lf 999903582289903658) (lf 3506547) (lf 3506547))) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111478853765) (lf 1130500272888872972) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224480056518695862450) (lf 855758702970912776) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14228217940)))) (node (node (node (node (lf 286739) (lf 819749699509993516) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 837764095804915756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1103473178103300116) (lf 1646665) (lf 1646665)) (node (lf 206716307161192) (lf 999880490532110348) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1400971) (lf 981894675969933323) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 981884781439172662) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1744981) (lf 1103486373048336416) (lf 1744981) (lf 1744981)) (node (lf 3293467) (lf 7231844334202947633172) (lf 3293467) (lf 3293467))) (node (node (lf 5704425491) (lf 9150359765465805717532) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091735) (lf 9150620994035402981440) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 138002266783818) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 972870989006585892) (lf 3457357) (lf 3457357))) (node (node (lf 15944730714125) (lf 136351656640566) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 1103463281693196296) (lf 35738356162593) (lf 35738356162593)) (node (lf 13355938164705535475786) (lf 7453160220494521352200) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408255) (lf 122058945527876) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597587) (lf 837769595577647158) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 1026915279752052780) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 1103472078725873686) (lf 1663051) (lf 1663051)) (node (lf 1810621) (lf 828750301761896460) (lf 1810621) (lf 1810621))) (node (node (lf 385055) (lf 119856096297046) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 8265006138411358617658) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 1103489671851704356) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227943) (lf 7453250300183650320406) (lf 3227943) (lf 3227943))) (node (node (lf 12282159251) (lf 8043645193033766928412) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1026937269984608340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778806339) (lf 1130534361105285182) (lf 6778806339) (lf 6778806339)) (node (lf 3490139) (lf 855785095410728998) (lf 3490139) (lf 3490139))) (node (node (lf 103914654638221) (lf 126456722931776) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305052832) (lf 138001058430984) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13503516619794991923246) (lf 6493992579054663139336) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 954848888546885643) (lf 972886383914434622) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 13221568645) (lf 100064887128118) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 7822257256844736544822) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1130534358420930582) (lf 1695823) (lf 1695823)) (node (lf 3350935) (lf 999892585160196108) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 1117012563684425818) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 8486529196882861523002) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 134704671277094) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375413) (lf 972865490777276442) (lf 3375413) (lf 3375413))) (node (node (lf 14563844233) (lf 8486484144393913319452) (lf 14563844233) (lf 14563844233)) (node (lf 105015911276699) (lf 1117009263874359380) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134568224772871192612) (lf 138003609108554) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342697) (lf 118758396723238) (lf 3342697) (lf 3342697))) (node (node (lf 53328528793629) (lf 14227947604) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 1130534357481406472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007251) (lf 7231916385199915925512) (lf 2007251) (lf 2007251)) (node (lf 12214919222) (lf 1071975471858434118) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 1630343) (lf 102261695397899) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 9150449851752004452406) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843407) (lf 1130512368456482842) (lf 1843407) (lf 1843407)) (node (lf 3293453) (lf 999910177346502668) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1026926274868330560) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 138000118644778) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244351) (lf 7305649331493499338784) (lf 3244351) (lf 3244351))) (node (node (lf 50031738707987) (lf 119858310889516) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592315) (lf 1008926170412744794) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720846502) (lf 5682227753418909384712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424633) (lf 122058140155952) (lf 3424633) (lf 3424633))) (node (node (lf 1008911880453062800) (lf 126459138850916) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 954873085387358340) (lf 1103489670241091596) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2023543) (lf 972885280778911752) (lf 2023543) (lf 2023543)) (lf 15033491552)))) (node (node (node (node (lf 1138821) (lf 954857688331354156) (lf 1138821) (lf 1138821)) (node (lf 6778363941) (lf 8043645201829859950636) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 1103486372243030036) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775325369) (lf 6125012663782550487052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 80999653353768227677749252) (lf 1117002667811340360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1008906379203444790) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 1130514567882424352) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3473693) (lf 7010528441314304147476) (lf 3473693) (lf 3473693))) (node (node (lf 10537312403) (lf 8412535038512355262492) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 9150539933640156676168) (lf 135802102669463) (lf 135802102669463)) (node (lf 23623114784) (lf 16443179112) (lf 23623114784) (lf 23623114784)) (node (lf 3424597) (lf 972874287541518372) (lf 3424597) (lf 3424597))) (node (node (lf 1279038238836817932) (lf 119859250413626) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 1103466580228128776) (lf 175926222913568) (lf 175926222913568)) (node (lf 13355938164155175485482) (lf 7305604282303086018568) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 116557292929035) (lf 108864000032838) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 872488965) (lf 954863185889493046) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 8486484153190006341676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 1130496975025029142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 210014640652350) (lf 972865489837752332) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1187975) (lf 126452897726550) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 9150449853951027707962) (lf 16040452267) (lf 16040452267)) (node (lf 123709622493385) (lf 134705073913892) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162411) (lf 972886381230080022) (lf 3162411) (lf 3162411))) (node (node (lf 12416376981) (lf 8486403079600620503068) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 8265123246295321624660) (lf 16711688377) (lf 16711688377)) (node (lf 6913024035) (lf 134705074176068) (lf 6913024035) (lf 6913024035)) (node (lf 3408225) (lf 1071957877524906022) (lf 3408225) (lf 3408225))) (node (node (lf 8117288054694580748428) (lf 13422477384) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 1130511267736879112) (lf 4765294659) (lf 4765294659)) (node (lf 1958065) (lf 7010510420318724866056) (lf 1958065) (lf 1958065)) (node (lf 1008892084880637963) (lf 122060287754302) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 11074183301) (lf 900822184887795723) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 8412553067204515938358) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695947) (lf 1130493676758532122) (lf 1695947) (lf 1695947)) (node (lf 3547567) (lf 972874285930905612) (lf 3547567) (lf 3547567))) (node (node (lf 9731940489) (lf 1117015860944044043) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1116994970223198266) (lf 11879686289) (lf 11879686289)) (node (lf 1558295504352788506) (lf 1130534359494672422) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 7010510430214329516058) (lf 3506485) (lf 3506485))) (node (node (lf 14564139169) (lf 9150593952646429409308) (lf 14564139169) (lf 14564139169)) (node (lf 9224227824150619963546) (lf 119853881704534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099004218327990436) (lf 16443490520) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457387) (lf 972874287944171562) (lf 3457387) (lf 3457387))) (node (node (lf 10625612834976808796176) (lf 15301640278) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778593349) (lf 1130488178260787212) (lf 6778593349) (lf 6778593349)) (node (lf 2023635) (lf 118759604944904) (lf 2023635) (lf 2023635)) (node (lf 12482723851) (lf 118760812642378) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 9740205138888510980100) (lf 900825487650652224) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403915789) (lf 900819988146356278) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159128375440) (lf 138003206062106) (lf 123159128375440) (lf 123159128375440)) (node (lf 3260687) (lf 1071978766501003276) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 10469687324) (lf 10134659219) (lf 10134659219)) (node (lf 20669939732) (lf 8412697187890150195264) (lf 20669939732) (lf 20669939732)) (node (lf 14832853205) (lf 1130507971886301232) (lf 14832853205) (lf 14832853205)) (node (lf 3440961) (lf 891813892027105312) (lf 3440961) (lf 3440961))) (node (node (lf 102814874558611) (lf 11543593004) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 1035947768177016922) (lf 4228341815) (lf 4228341815)) (node (lf 9076870067985174806694) (lf 7010393326728413020168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539321) (lf 122060287639600) (lf 3539321) (lf 3539321))) (node (node (lf 2886000675) (lf 136354877866086) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404100) (lf 1130514566540247052) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8121147447) (lf 999907978054778888) (lf 8121147447) (lf 8121147447)) (lf 15301640203)))) (node (node (node (node (lf 1138823) (lf 1026915282369413164) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 9150449846254446313516) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 134704671129620) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905573990584) (lf 7010456379322219577356) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 702640716170477700) (lf 981901273039798283) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468903) (lf 9150611981338590085174) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 134700912672800) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211553) (lf 972886381095862292) (lf 3211553) (lf 3211553))) (node (node (lf 14295474325) (lf 7084387479601361141788) (lf 14295474325) (lf 14295474325)) (node (lf 105015642742935) (lf 9150566955237920948296) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321377) (lf 1130511271360757822) (lf 15101321377) (lf 15101321377)) (node (lf 3359063) (lf 7305766427282834440228) (lf 3359063) (lf 3359063))) (node (node (lf 103914654638235) (lf 12483117114) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389105) (lf 1103472077786349576) (lf 106115691389105) (lf 106115691389105)) (node (lf 893029) (lf 6125039683181291503624) (lf 893029) (lf 893029)) (node (lf 774704907143184412) (lf 111063023288394) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1409392645) (lf 981884783653765174) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 1008900881645305900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119860593516682) (lf 1103486372377247766) (lf 119860593516682) (lf 119860593516682)) (node (lf 3195139) (lf 972867688861040652) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 136348770959446) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 9150539925943575281722) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564368585) (lf 1130534359360454692) (lf 14564368585) (lf 14564368585)) (node (lf 3309867) (lf 118757322981398) (lf 3309867) (lf 3309867))) (node (node (lf 14563942551) (lf 8043735265026314502172) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 9150566961834990714964) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 134704671539270) (lf 15504007363) (lf 15504007363)) (node (lf 3375461) (lf 972881984257245222) (lf 3375461) (lf 3375461))) (node (node (lf 8117414157133615890572) (lf 126457259802696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 1130514566271811592) (lf 13624713411) (lf 13624713411)) (node (lf 974899) (lf 972868788104249352) (lf 974899) (lf 974899)) (node (lf 1035913685531148316) (lf 972886384317087812) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1105927) (lf 981886979388424203) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 7379562420672666271798) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 1130496975293464602) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 118759604977676) (lf 3227913) (lf 3227913))) (node (node (lf 10805715081) (lf 1117018061242564708) (lf 10805715081) (lf 10805715081)) (node (lf 450611) (lf 900825485704495168) (lf 450611) (lf 450611)) (node (lf 121510733439179) (lf 1130507971483648042) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424567) (lf 999892586099720218) (lf 3424567) (lf 3424567))) (node (node (lf 972878685320429716) (lf 1035913683316555804) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12685107373) (lf 123152416637014) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 134706148081774) (lf 61029942616103) (lf 61029942616103)) (node (lf 3482023) (lf 118759605223466) (lf 3482023) (lf 3482023))) (node (node (lf 10805813393) (lf 125358956118106) (lf 10805813393) (lf 10805813393)) (node (lf 117111478853827) (lf 1130493675819008012) (lf 117111478853827) (lf 117111478853827)) (node (lf 2056371) (lf 7305766411889671651336) (lf 2056371) (lf 2056371)) (node (lf 13422878792) (lf 130856782774376) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 900799099506311300) (lf 1008911876090232843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059301) (lf 9150539923744552026166) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 1103472079396962336) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 828747003763834900) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 8412724209487914467392) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 134705074012208) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 7453367399271520305184) (lf 3162439) (lf 3162439))) (node (node (lf 837755303000948874) (lf 109963377180726) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691372719) (lf 9150612004428334268512) (lf 106115691372719) (lf 106115691372719)) (node (lf 66527500738633) (lf 999876092217098248) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391869) (lf 909831590682116158) (lf 3391869) (lf 3391869))) (node (node (lf 11476967587) (lf 8043600165833586163756) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 137998105378828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798679) (lf 909801898499457032) (lf 7986798679) (lf 7986798679)) (lf 15435874315))))) (node (node (node (node (node (lf 548869) (lf 16643981323) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 7084387488397454164012) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 1130488178797658132) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 614411) (lf 1116998268757737483) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 8265123229802647207990) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1130500274231050272) (lf 14698569923) (lf 14698569923)) (node (lf 3162395) (lf 6272613642368306118676) (lf 3162395) (lf 3162395))) (node (node (lf 7748434236364146507923) (lf 774704903586414620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1026926275271098432) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160269373646) (lf 134703329247300) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342663) (lf 7010510435711887654948) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 125356540198966) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 9150621013826612281444) (lf 105565935550638) (lf 105565935550638)) (node (lf 61030076801099) (lf 972858892499451912) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539325) (lf 891820490707484740) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1335435) (lf 1116987273641295883) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 954857686116761644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 1130488178931875862) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056381) (lf 999883789067042828) (lf 2056381) (lf 2056381))) (node (node (lf 253969) (lf 1117009263874179083) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 7822284280641524072506) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 134702523777060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309861) (lf 6272586621870053474326) (lf 3309861) (lf 3309861))) (node (node (lf 10256632915856606773254) (lf 9150422815860589019164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 1117002666804592712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 134705074126910) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 118758262505508) (lf 3391835) (lf 3391835))) (node (node (lf 103914386186381) (lf 119859653066816) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 1130496974085505032) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960527) (lf 972865489569316872) (lf 7449960527) (lf 7449960527)) (node (lf 900805696441352220) (lf 130854232637544) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 9463472261) (lf 1026920779927552054) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1035922479409578028) (lf 1400875) (lf 1400875)) (node (lf 182526178574348) (lf 138003206029334) (lf 182526178574348) (lf 182526178574348)) (node (lf 3285391) (lf 828755799320117260) (lf 3285391) (lf 3285391))) (node (node (lf 1187857) (lf 119853881704459) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 981886980462428218) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885001) (lf 1130507971215212582) (lf 16711885001) (lf 16711885001)) (node (lf 3244337) (lf 7010483408616565243930) (lf 3244337) (lf 3244337))) (node (node (lf 12416458901) (lf 85769021210652) (lf 12416458901) (lf 12416458901)) (node (lf 105016045559963) (lf 9150611997831264501844) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930162274341) (lf 1130534361642156102) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408231) (lf 909818391173873702) (lf 3408231) (lf 3408231))) (node (node (lf 4228112411) (lf 123159530176596) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 134699302060040) (lf 15235342531) (lf 15235342531)) (node (lf 2023669) (lf 972870987127537672) (lf 2023669) (lf 2023669)) (node (lf 11543085063) (lf 8781560015069509140550) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1122439) (lf 1035930178205564986) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 8412580088802280210486) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1130507970409906202) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 972886380558991372) (lf 3195149) (lf 3195149))) (node (node (lf 1450129) (lf 136348770959466) (lf 1450129) (lf 1450129)) (node (lf 12550856883) (lf 954868681233039424) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 134704671309866) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473723) (lf 972886381498515482) (lf 3473723) (lf 3473723))) (node (node (lf 50029725442067) (lf 109962706092076) (lf 50029725442067) (lf 50029725442067)) (node (lf 864795044787617948) (lf 136347495776342) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 108203214755541699262988326) (lf 134706147213416) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3252619) (lf 909820590197129258) (lf 3252619) (lf 3252619))) (node (node (lf 12953329809) (lf 126458870415456) (lf 12953329809) (lf 12953329809)) (node (lf 125907571875973) (lf 134702523580428) (lf 125907571875973) (lf 125907571875973)) (node (lf 2040053) (lf 8781505937789120135176) (lf 2040053) (lf 2040053)) (lf 1106006)))) (node (node (node (node (lf 548899) (lf 837764092583575563) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 9150422824656682041388) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1103475377126588436) (lf 57729259987013) (lf 57729259987013)) (node (lf 206716307161192) (lf 5682272791614206427148) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1663115) (lf 1008916276754251848) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 9150566945342316298294) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 186922681647172) (lf 1130507970812559392) (lf 186922681647172) (lf 186922681647172)) (node (lf 3375389) (lf 7305631310497920057364) (lf 3375389) (lf 3375389))) (node (node (lf 5704491029) (lf 6863008536317934354460) (lf 5704491029) (lf 5704491029)) (node (lf 135802505339063) (lf 1116998268758081600) (lf 135802505339063) (lf 135802505339063)) (node (lf 2883681) (lf 16443441336) (lf 2883681) (lf 2883681)) (node (lf 3490125) (lf 765702103586127908) (lf 3490125) (lf 3490125))) (node (node (lf 18143888187405) (lf 105565599039546) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 1130484879457419272) (lf 175926223028272) (lf 175926223028272)) (node (lf 13355938164705535475754) (lf 972859992011096072) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3441023) (lf 909835988728627270) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597603) (lf 864791188308672523) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 94565114232876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107521091) (lf 1103473178237517846) (lf 6107521091) (lf 6107521091)) (node (lf 137455329837244) (lf 7010483400919983849484) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 647215) (lf 123154362794070) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 8412580091001303466042) (lf 16040468655) (lf 16040468655)) (node (lf 1540295949585891398) (lf 1103490771363348516) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3260711) (lf 882806692101259286) (lf 3260711) (lf 3260711))) (node (node (lf 100065692762246) (lf 8412580074508629049372) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953526455) (lf 1035944469373567060) (lf 12953526455) (lf 12953526455)) (node (lf 6778806307) (lf 1103490773510832196) (lf 6778806307) (lf 6778806307)) (node (lf 3539291) (lf 891813892429758502) (lf 3539291) (lf 3539291))) (node (node (lf 121506840682637) (lf 12885770304) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194036617376) (lf 1103486371437723656) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911055) (lf 7305649318299359805448) (lf 16040911055) (lf 16040911055)) (node (lf 85767678558219) (lf 891817186803892286) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 10000375941) (lf 1116992772475125814) (lf 10000375941) (lf 10000375941)) (node (lf 58827831861283) (lf 837769592020877366) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 1103469879971020826) (lf 5302214727) (lf 5302214727)) (node (lf 3416479) (lf 765688909446594572) (lf 3416479) (lf 3416479))) (node (node (lf 2214731785) (lf 1026943867054456843) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 1026922976736215098) (lf 12953460911) (lf 12953460911)) (node (lf 190221619183690) (lf 138003608813606) (lf 190221619183690) (lf 190221619183690)) (node (lf 3391797) (lf 6272631660065350516762) (lf 3391797) (lf 3391797))) (node (node (lf 14564139157) (lf 981870487788011548) (lf 14564139157) (lf 14564139157)) (node (lf 105015911211163) (lf 1008926169741606998) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909316706469) (lf 134703731245130) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359083) (lf 122056931606566) (lf 3359083) (lf 3359083))) (node (node (lf 35736342732817) (lf 136353669906516) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 1103463281961631756) (lf 1613893) (lf 1613893)) (node (lf 2007219) (lf 972874285662470152) (lf 2007219) (lf 2007219)) (node (lf 12214255627) (lf 122059079090246) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 1122313) (lf 102263910383674) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 900819986804178998) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843401) (lf 1103492969715548186) (lf 1843401) (lf 1843401)) (node (lf 3162383) (lf 909804097522712588) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 105560230510656) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 1103512761998884906) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277119) (lf 7305658338692754096160) (lf 3277119) (lf 3277119))) (node (node (lf 85231410240267290920763402) (lf 123156845821996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592311) (lf 9150593986731289870426) (lf 4362592311) (lf 4362592311)) (node (lf 1071983720075411622) (lf 5903588682303826657288) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3449251) (lf 101166881767472) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 15301689444) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1103490769752735756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 991351) (lf 999906878543134728) (lf 991351) (lf 991351)) (lf 15033171979)))) (node (node (node (node (lf 1204357) (lf 94567060389932) (lf 1204357) (lf 1204357)) (node (lf 6778298373) (lf 8265006130714777223212) (lf 6778298373) (lf 6778298373)) (node (lf 1477237857281687620) (lf 1130507970007253012) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136905708437720) (lf 6272586616372495335436) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 95118293082253) (lf 1117002668079775816) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 9150593966940080570422) (lf 3288719399) (lf 3288719399)) (node (lf 186922681532436) (lf 134704671227936) (lf 186922681532436) (lf 186922681532436)) (node (lf 3490077) (lf 972870987932844052) (lf 3490077) (lf 3490077))) (node (node (lf 14295408787) (lf 8486322014807327686684) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 1026930672914841672) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321437) (lf 16845832296) (lf 15101321437) (lf 15101321437)) (node (lf 3473749) (lf 792723701350400036) (lf 3473749) (lf 3473749))) (node (node (lf 1279039888305586188) (lf 123157785346106) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691421881) (lf 1130488177992351752) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315742821) (lf 972862191034384392) (lf 7315742821) (lf 7315742821)) (node (lf 10470088732) (lf 1071965575314260038) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1409359877) (lf 100064618528822) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 981879283881033772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 1130500273559961622) (lf 120410416439491) (lf 120410416439491)) (node (lf 25636552766) (lf 828752500785184780) (lf 25636552766) (lf 25636552766))) (node (node (lf 1433745) (lf 126453166162006) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 900822187169611834) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 138003608797220) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 999907978994302998) (lf 3195179) (lf 3195179))) (node (node (lf 14563860629) (lf 900805694495195164) (lf 14563860629) (lf 14563860629)) (node (lf 136352328261814) (lf 8412697198885266473044) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 138003609059396) (lf 15504023779) (lf 15504023779)) (node (lf 3440993) (lf 7231979452087373643814) (lf 3440993) (lf 3440993))) (node (node (lf 8117414157133615939732) (lf 119860189937736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 1103490769484300296) (lf 5033730115) (lf 5033730115)) (node (lf 1949872) (lf 7231871349203642138632) (lf 1949872) (lf 1949872)) (node (lf 1026906483658555403) (lf 118760007335998) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 13221666949) (lf 954865381221548043) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 8486340043499488362550) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695943) (lf 1103473178505953306) (lf 1695943) (lf 1695943)) (node (lf 3383707) (lf 792710507210866700) (lf 3383707) (lf 3383707))) (node (node (lf 10805715085) (lf 1035953267949748324) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 7822320312737077985344) (lf 12953460881) (lf 12953460881)) (node (lf 1558295504352788506) (lf 1130500274902138922) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522869) (lf 828755800259641370) (lf 3522869) (lf 3522869))) (node (node (lf 14564139145) (lf 8486529180390187106332) (lf 14564139145) (lf 14564139145)) (node (lf 9224218816401005428890) (lf 1117012562409111638) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134155788124324) (lf 16846143704) (lf 134155788124324) (lf 134155788124324)) (node (lf 3506539) (lf 792726999885283370) (lf 3506539) (lf 3506539))) (node (node (lf 10625756950164884652048) (lf 15435874390) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042054213) (lf 1103469879031496716) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023603) (lf 122058139828232) (lf 2023603) (lf 2023603)) (node (lf 12483387450) (lf 1071967769371410506) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 1188989884648439812) (lf 954868679756480523) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11068532857727317475340) (lf 9150485880549023481910) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 138003608715290) (lf 1728595) (lf 1728595)) (node (lf 3293455) (lf 5682272796012252938260) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 119857237147676) (lf 10403094675) (lf 10403094675)) (node (lf 169328146415636) (lf 8486484164185122619456) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832853149) (lf 1130512369932877872) (lf 14832853149) (lf 14832853149)) (node (lf 3506497) (lf 101165808025632) (lf 3506497) (lf 3506497))) (node (node (lf 120407060603027) (lf 136350985551916) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 9150621008329054142554) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500755045) (lf 7231754255613330292744) (lf 66527500755045) (lf 66527500755045)) (node (lf 3187075) (lf 118759067811888) (lf 3187075) (lf 3187075))) (node (node (lf 3422904355) (lf 16643981418) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 134704671064076) (lf 1630279) (lf 1630279)) (node (lf 974951) (lf 8781541966586139164680) (lf 974951) (lf 974951)) (lf 15301959780)))) (node (node (node (node (lf 1204359) (lf 1035922481624170540) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 8043681230626878980140) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 134705073782804) (lf 14564270279) (lf 14564270279)) (node (lf 2056411) (lf 7231817308207136849932) (lf 2056411) (lf 2056411))) (node (node (lf 774698310208405636) (lf 1026937272333533268) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 1035927976967716918) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1130534359092019232) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244321) (lf 999907978860085268) (lf 3244321) (lf 3244321))) (node (node (lf 14295408773) (lf 837755298369716252) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 1008916274808094792) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305049) (lf 1130512370872401982) (lf 15101305049) (lf 15101305049)) (node (lf 3408215) (lf 999903581887250468) (lf 3408215) (lf 3408215))) (node (node (lf 121506840682651) (lf 136351925076026) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389089) (lf 1130493675550572552) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693613) (lf 6272613635771236352008) (lf 7315693613) (lf 7315693613)) (node (lf 819740903416971292) (lf 14899937464) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 2483134469) (lf 1008906381149601846) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 9150593961442522431532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119860392116362) (lf 1130507970141470742) (lf 119860392116362) (lf 119860392116362)) (node (lf 3219847) (lf 738667311682322444) (lf 3219847) (lf 3219847))) (node (node (lf 1433735) (lf 1008926169741606923) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 102261695627322) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 1130496976098770982) (lf 16711885013) (lf 16711885013)) (node (lf 3391789) (lf 122055857864726) (lf 3391789) (lf 3391789))) (node (node (lf 12416376969) (lf 954848890023739420) (lf 12416376969) (lf 12416376969)) (node (lf 1414164371814629418) (lf 1008922871877861460) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 138003609075782) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 855775195645329446) (lf 3391845) (lf 3391845))) (node (node (lf 2214846491) (lf 13422641224) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 134704671031304) (lf 14161584323) (lf 14161584323)) (node (lf 811091) (lf 8781397851398063046664) (lf 811091) (lf 811091)) (node (lf 85769020735499) (lf 122060287803460) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 73735) (lf 981886982677020730) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 7822284278442500816950) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 1130500273828397082) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 101164465848332) (lf 3260681) (lf 3260681))) (node (node (lf 11879456905) (lf 126452897759334) (lf 11879456905) (lf 11879456905)) (node (lf 483379) (lf 9150485886046581620800) (lf 483379) (lf 483379)) (node (lf 121510733373595) (lf 1103489672254357546) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522871) (lf 118759605092378) (lf 3522871) (lf 3522871))) (node (node (lf 972878684649324680) (lf 1116978477548781596) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685107357) (lf 1117015860944044118) (lf 12685107357) (lf 12685107357)) (node (lf 57731273252903) (lf 138004682965102) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359091) (lf 122058140106794) (lf 3359091) (lf 3359091))) (node (node (lf 12953329821) (lf 126458467762266) (lf 12953329821) (lf 12953329821)) (node (lf 125907571876035) (lf 1130494775330652172) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859795) (lf 7453340364479616499720) (lf 1859795) (lf 1859795)) (lf 13422911560))) (node (node (node (lf 1138699) (lf 1026926274868150283) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1008906378532274230) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 1103473178908606496) (lf 5839151171) (lf 5839151171)) (node (lf 3211543) (lf 7010456383720266088468) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 10469851164) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 8486511185782886891584) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008927827197329564) (lf 138003608895536) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211591) (lf 972886381901168672) (lf 3211591) (lf 3211591))) (node (node (lf 981870491076804746) (lf 116560447045686) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015911309487) (lf 1035951066711900256) (lf 105015911309487) (lf 105015911309487)) (node (lf 1621353597059760200) (lf 630578721601978376) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3416479) (lf 118760007991358) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 8412535047308448284716) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 1103512759985618956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798647) (lf 122060287311880) (lf 7986798647) (lf 7986798647)) (lf 15436177510))))) (node (node (node (node (node (lf 155659) (lf 16644137080) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 8412553061706957799468) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 1103469879568367636) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136356019617974) (lf 7305577262904345001996) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1155211) (lf 1116998270033264704) (lf 1155211) (lf 1155211)) (node (lf 846773498580123812) (lf 8412697182392592056374) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569875) (lf 134702523744288) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 828750302298767380) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 8412490002516081475612) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 9150611986836148224064) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034212558) (lf 134703463465030) (lf 15034212558) (lf 15034212558)) (node (lf 3457353) (lf 828755800930730020) (lf 3457353) (lf 3457353))) (node (node (lf 18143888236565) (lf 126456051843126) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192430) (lf 1117018059967381604) (lf 105015844192430) (lf 105015844192430)) (node (lf 61030076604459) (lf 999880490263674888) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 909834889216999492) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597579) (lf 1116987274916986924) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 9150539918246993887276) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270217) (lf 1103469879702585366) (lf 14564270217) (lf 14564270217)) (node (lf 2007261) (lf 693631315408535564) (lf 2007261) (lf 2007261))) (node (node (lf 253963) (lf 1117009265149542484) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 864793388808405050) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 138001058660388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162407) (lf 7305631311597431685142) (lf 3162407) (lf 3162407))) (node (node (lf 10256777031044682629126) (lf 7379562406379015110684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 981901273039814740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 138003609010238) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 7010528451209908797478) (lf 3440987) (lf 3440987))) (node (node (lf 121506572230797) (lf 123158187999296) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305118384) (lf 1130500272620437512) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927759) (lf 999887087333539848) (lf 7449927759) (lf 7449927759)) (node (lf 900805692213133323) (lf 7305793463174249873470) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 10000343173) (lf 1035927978913873974) (lf 10000343173) (lf 10000343173)) (node (lf 58827026571307) (lf 1116987273641803820) (lf 58827026571307) (lf 58827026571307)) (node (lf 1495254454881517580) (lf 138003608682518) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 3293443) (lf 7010528436916257636364) (lf 3293443) (lf 3293443))) (node (node (lf 1140957193) (lf 119856096428122) (lf 1140957193) (lf 1140957193)) (node (lf 1369129474381430800) (lf 9150566947541339553850) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1117015867454554312) (lf 1103490771497566246) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260721) (lf 7231844337501482516506) (lf 3260721) (lf 3260721))) (node (node (lf 14563942549) (lf 1116978477548617756) (lf 14563942549) (lf 14563942549)) (node (lf 103916399648923) (lf 1035944469642133588) (lf 103916399648923) (lf 103916399648923)) (node (lf 13134568226422340206660) (lf 134704671572042) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178857) (lf 8781559997477323096102) (lf 3178857) (lf 3178857))) (node (node (lf 4228112407) (lf 125358553464916) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 137997836943368) (lf 14161633475) (lf 14161633475)) (node (lf 2056437) (lf 999892584891760648) (lf 2056437) (lf 2056437)) (node (lf 11543085067) (lf 122060287819846) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1237127) (lf 102261695397895) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 8486367065097252634678) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101190345) (lf 1103489671180615706) (lf 15101190345) (lf 15101190345)) (node (lf 3244301) (lf 999907978323214348) (lf 3244301) (lf 3244301))) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9150539929242110165056) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675210) (lf 138003608846378) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506491) (lf 891797395594592282) (lf 3506491) (lf 3506491))) (node (node (lf 50031738724379) (lf 116559775957036) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 138004682096744) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 118758665158698) (lf 3375481) (lf 3375481))) (node (node (lf 15101075617) (lf 15033253984) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182341) (lf 138001058463756) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269)) (lf 704523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764098019508268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778298403) (lf 7379562415175108132908) (lf 6778298403) (lf 6778298403)) (node (lf 40136939708425) (lf 1130496974890811412) (lf 40136939708425) (lf 40136939708425)) (node (lf 25233924214) (lf 6272568601973985820684) (lf 25233924214) (lf 25233924214))) (node (node (lf 1155085) (lf 1008916274136809483) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 8412724203990356328502) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 186922681647124) (lf 1103489671583268896) (lf 186922681647124) (lf 186922681647124)) (node (lf 3391773) (lf 972865490374623252) (lf 3391773) (lf 3391773))) (node (node (lf 5704425477) (lf 7084369465202851627036) (lf 5704425477) (lf 5704425477)) (node (lf 101717107859607) (lf 8486457146985404858440) (lf 101717107859607) (lf 101717107859607)) (node (lf 23623114784) (lf 16443490488) (lf 23623114784) (lf 23623114784)) (node (lf 3375445) (lf 828759099465662500) (lf 3375445) (lf 3375445))) (node (node (lf 1279039888305635348) (lf 109963645616186) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028256) (lf 1103464381204840456) (lf 175926223028256) (lf 175926223028256)) (node (lf 13355938164705535279146) (lf 999881589775319048) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506559) (lf 118760544862278) (lf 3506559) (lf 3506559)))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1116987273641639980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7181393995) (lf 1130494776001740822) (lf 7181393995) (lf 7181393995)) (node (lf 7986864191) (lf 7231844329804901122060) (lf 7986864191) (lf 7986864191))) (node (node (lf 81605370723245044590002182) (lf 123151745466379) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 8486367067296275890234) (lf 11745452199) (lf 11745452199)) (node (lf 1540295949585891350) (lf 1130514568150859812) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3309863) (lf 122058139942934) (lf 3309863) (lf 3309863))) (node (node (lf 10805764245) (lf 864776897476165660) (lf 10805764245) (lf 10805764245)) (node (lf 136902151184567) (lf 116555346788436) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 1130514570298343492) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 118759605190694) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 136352327729216) (lf 121506572181645) (lf 121506572181645)) (node (lf 869298094524989600) (lf 1130507969201946632) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040911023) (lf 6272640657369000624136) (lf 16040911023) (lf 16040911023)) (node (lf 981870486713761803) (lf 8781541996272953114686) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 11074117765) (lf 864793387331960843) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 8043618185729653817398) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1130491477735243802) (lf 7449731147) (lf 7449731147)) (node (lf 3449251) (lf 828759097855049740) (lf 3449251) (lf 3449251))) (node (node (lf 3288473609) (lf 1035951068658057312) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 1035930175990972474) (lf 106114751766673) (lf 106114751766673)) (node (lf 190221619183642) (lf 134701315325990) (lf 190221619183642) (lf 190221619183642)) (node (lf 3424565) (lf 6493992588950267789338) (lf 3424565) (lf 3424565))) (node (node (lf 12416458889) (lf 9150566931048665137180) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 1026940568519524438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134155788370116) (lf 138002266128458) (lf 134155788370116) (lf 134155788370116)) (node (lf 3391851) (lf 1071978768245833766) (lf 3391851) (lf 3391851))) (node (node (lf 53330676293661) (lf 14630469718) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899512387) (lf 1130484879725854732) (lf 4899512387) (lf 4899512387)) (node (lf 2056439) (lf 855785093397463048) (lf 2056439) (lf 2056439)) (node (lf 12214951990) (lf 1071978770393317446) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1188959098322862084) (lf 1116994970222805003) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 8265042165009354391606) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646737) (lf 1130514567479771162) (lf 1646737) (lf 1646737)) (node (lf 3211535) (lf 122060287344652) (lf 3211535) (lf 3211535))) (node (node (lf 5570224147) (lf 109961632350236) (lf 5570224147) (lf 5570224147)) (node (lf 3422855189) (lf 1116998268757917760) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956382669815962) (lf 1130534359763107882) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 7305676353091263610912) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 125355869110316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592303) (lf 1026940568922259546) (lf 4362592303) (lf 4362592303)) (node (lf 1108012517094375590) (lf 6124949611188743929864) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473785) (lf 972881984928333872) (lf 3473785) (lf 3473785))) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1130512367516958732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495)) (lf 15301640199)))) (node (node (node (node (lf 1335429) (lf 94563771711499) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 8486367059599694495788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512069) (lf 1103492969312894996) (lf 13490512069) (lf 13490512069)) (node (lf 136905708437688) (lf 6493947545257412608012) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 95118293049477) (lf 116554004594699) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 8486529194683838267446) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 134705073881120) (lf 119311307530437) (lf 119311307530437)) (node (lf 3522845) (lf 122058139926548) (lf 3522845) (lf 3522845))) (node (node (lf 117108525670547) (lf 819740901202378780) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 8412697192288196706376) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321433) (lf 134706147819630) (lf 15101321433) (lf 15101321433)) (node (lf 3490133) (lf 882806693040783396) (lf 3490133) (lf 3490133))) (node (node (lf 88521223397525) (lf 125356808634426) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421873) (lf 1103469878763061256) (lf 106115691421873) (lf 106115691421873)) (node (lf 893035) (lf 999883788798607368) (lf 893035) (lf 893035)) (node (lf 10469212171) (lf 118760813297738) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 2483101701) (lf 100064886964278) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 9150566939844758159404) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 134702523662358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25636487230) (lf 7231862344203410636812) (lf 25636487230) (lf 25636487230))) (node (node (lf 1695889) (lf 7114244107) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 9150485882748046737466) (lf 16040452263) (lf 16040452263)) (node (lf 15101272277) (lf 134701181108260) (lf 15101272277) (lf 15101272277)) (node (lf 3244331) (lf 891795196571336726) (lf 3244331) (lf 3244331))) (node (node (lf 10805764233) (lf 9150485866255372320796) (lf 10805764233) (lf 10805764233)) (node (lf 1531963) (lf 8486484175180238897236) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 134703328591940) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 7305766428382346068006) (lf 3490145) (lf 3490145))) (node (node (lf 8117414157133615939724) (lf 123158724870216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 1130512367248523272) (lf 5033746499) (lf 5033746499)) (node (lf 974947) (lf 7305658325498614562824) (lf 974947) (lf 974947)) (node (lf 1026906486276390940) (lf 122058542219326) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 13221798021) (lf 954865384912748602) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 837769593363054646) (lf 102816082665643) (lf 102816082665643)) (node (lf 1827023) (lf 1130494776270176282) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 855785093665898508) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 125351439925259) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 900825484362317888) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610379350219) (lf 134702523826218) (lf 122610379350219) (lf 122610379350219)) (node (lf 3359031) (lf 7010528444612839030810) (lf 3359031) (lf 3359031))) (node (node (lf 828750302433935496) (lf 1026906484061798428) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227823600260169882) (lf 1026943867054456918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 16443441256) (lf 1892455) (lf 1892455)) (node (lf 3211631) (lf 855785095679164458) (lf 3211631) (lf 3211631))) (node (node (lf 87046201075363972919820304) (lf 868438) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6778691653) (lf 1130491476795719692) (lf 6778691653) (lf 6778691653)) (node (lf 2056419) (lf 101164197412872) (lf 2056419) (lf 2056419)) (node (lf 12885426187) (lf 14899937384) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 1188989885118226438) (lf 105558888153099) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 97318390292645) (lf 8043735279319965663286) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 137999044902938) (lf 5839167571) (lf 5839167571)) (node (lf 3326223) (lf 6125012668180596998164) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (node (lf 20669825044) (lf 981890278997311552) (lf 20669825044) (lf 20669825044)) (node (lf 15101305045) (lf 1130514568956166192) (lf 15101305045) (lf 15101305045)) (node (lf 3522881) (lf 7305766425083811184672) (lf 3522881) (lf 3522881))) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405495) (lf 1117012562409242714) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731273498697) (lf 7305541231908302716936) (lf 57731273498697) (lf 57731273498697)) (node (lf 3219847) (lf 882809992917844030) (lf 3219847) (lf 3219847))) (node (node (lf 6644129827) (lf 7379517379178834346028) (lf 6644129827) (lf 6644129827)) (node (lf 47834058006599) (lf 138003608600588) (lf 47834058006599) (lf 47834058006599)) (node (lf 974935) (lf 972888579313844232) (lf 974935) (lf 974935)) (lf 15435874311)))) (node (node (node (node (lf 1335431) (lf 94565113888775) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 900814490588217388) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512009) (lf 134700107366420) (lf 13490512009) (lf 13490512009)) (node (lf 2056379) (lf 7305604284502109274124) (lf 2056379) (lf 2056379))) (node (node (lf 774704907479523466) (lf 1026937269984591883) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468971) (lf 9150620988537844842550) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 1103473179177041956) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277089) (lf 118757188763668) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670533) (lf 8043618171436002656284) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 9150593976835685220424) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304993) (lf 1130514569895690302) (lf 15101304993) (lf 15101304993)) (node (lf 3424599) (lf 7305793448880598712356) (lf 3424599) (lf 3424599))) (node (node (lf 86322065875085) (lf 109964048269376) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1103473177297993736) (lf 106115691323553) (lf 106115691323553)) (node (lf 892973) (lf 6493974564656153624584) (lf 892973) (lf 892973)) (node (lf 837755296490422283) (lf 14497022056) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 2483200005) (lf 1008906378532012043) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 8486529189186280128556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 1130512368188047382) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3227907) (lf 6272640659568023879692) (lf 3227907) (lf 3227907))) (node (node (lf 1695879) (lf 1026940568519524363) (lf 1695879) (lf 1695879)) (node (lf 35737416605713) (lf 1116994970223034426) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930377) (lf 1130500274633703462) (lf 136904298930377) (lf 136904298930377)) (node (lf 3457325) (lf 6125039693076896153626) (lf 3457325) (lf 3457325))) (node (node (lf 14563860617) (lf 9150539909450900865052) (lf 14563860617) (lf 14563860617)) (node (lf 1414164371814629402) (lf 9150593983432754987092) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876069) (lf 134703462809670) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 7453376409769309945894) (lf 3424613) (lf 3424613))) (node (node (lf 2214846487) (lf 136352864600136) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 138003205914632) (lf 15235326147) (lf 15235326147)) (node (lf 811059) (lf 6494019600652427411464) (lf 811059) (lf 811059)) (node (lf 85771235967004) (lf 118760409989188) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 188423) (lf 1026922976333217803) (lf 188423) (lf 188423)) (node (lf 837765199746654346) (lf 864791189785149494) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714443) (lf 134702523695130) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 7305766414088694906892) (lf 3293449) (lf 3293449))) (node (node (lf 1187977) (lf 126453166194790) (lf 1187977) (lf 1187977)) (node (lf 417827) (lf 8043735284817523802176) (lf 417827) (lf 417827)) (node (lf 122610245066955) (lf 1103490771766001706) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 122058139975706) (lf 3359035) (lf 3359035))) (node (node (lf 972878685320429704) (lf 100067101294636) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559213) (lf 125351439925334) (lf 12953559213) (lf 12953559213)) (node (lf 61029808365607) (lf 16443490408) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391859) (lf 101166479114282) (lf 3391859) (lf 3391859))) (node (node (lf 15100813469) (lf 14630600794) (lf 15100813469) (lf 15100813469)) (node (lf 125908377182403) (lf 1103475376589717516) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859763) (lf 972881982243979272) (lf 1859763) (lf 1859763)) (lf 14228185172))) (node (node (node (lf 106507) (lf 1035933476472012864) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 1026920777310191670) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 1130494776672829472) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 7231817312605183361044) (lf 3227927) (lf 3227927))) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 1008911876761583680) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195727) (lf 1130534360165761072) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227975) (lf 891800694129475616) (lf 3227975) (lf 3227975))) (node (node (lf 981886983818403978) (lf 12214517814) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 864796144299327662) (lf 9150621011627589025888) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1621361843598295112) (lf 5682263782215928414216) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3441021) (lf 122058542874686) (lf 3441021) (lf 3441021))) (node (node (lf 15235063971) (lf 8486322023603420708908) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 1130534357749841932) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986667575) (lf 118756383457288) (lf 7986667575) (lf 7986667575)) (lf 868363))))))
set_option maxRecDepth 524288 in
private def p33208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187c2ed85cf0cae1b0403790eb058200d41c48c230706051415a8326a1db0664865506fa172327430f906f070143ae02e812f21d301bc01a8c22a1c742e464e814f1a3142e685c90e2a1cf0b04814822ca1cb1dd435350e38392437c0cb82810c4a187c1c38383065a0eba4fec2ab0c3e27f41c150e18eee1a1a86fc19721b20aac30f8383032e27f486cc6250c3e0a2c147808b0562436286ec1970c4a187c05880b507060b3c06c828b21b70a3c86cc1fb04c51bee3ba86faa1af1ddc33750d58c3e0aac869c39f0705065e0cb8d18a1a31894311861f010e02240db87bf04921e82867c61f0706030c1c4844b219b074c05790af0d31432e30f861d218f02240bf4a1d8bb6173c0338069064e28720cbc61f218e43140cb8cff21930e6c1c150c58c3e0e741c141978f8a33bc0cb8267197609a45ff804f010e0a4c863861f0c3a327485e90c9030a0264856817f05f20c2c1848c791896334c07681f321894326149861f07060e2486450c7832e1f14677861f016a02e414882ab19fe099c1348cbb17fe013c04c8185218e0e041c4839d193a432606890bd03a61a7c32286c7058d431e3e28cef032e0aac67f8267197609a45ff82b519a607cc14882f90616312c027821d0052426c63c81c301da43160308125045a1ab634087590d594306092806f217f19ec850c7750cad19e63bb8678a0df0e7468c49fd873634623e2c61f0c9b022c85f463d81ce03b4850424d8c921aba0cbc63d12e6187c4b087c9218233bc125824d13fa19342ca85290f8a1f1c30e896b032e176c2e7836720de0e041c182f9056a0aac669832719fe08b435586410ce2431405780d1019e32740a78bcaa18b10c431b858b0f161d3e3be874ea0df34641c489730c3e25843e490c119de092c3e287c70c3a25ac0cb839d0736327467f80d12166112c218843b1aa118f630f89610f9218744b586250c4642d463c81670c7a239c0db81b5009a41bc8628133075d431606b809ca1871abc05786490ce941be30f906f070142d630f861d2169430630f90bf8562097a0cbd0bd193a065c63c81c3189618f631e8d18843f087c00b82268c7b187c185839d0701065e85e8c9d014e029430f861d011205fc0cb81850332308c5ff803b0126199431e86c3217a327405580a50c3e42e41c18389073e0b0467f50bd8c3e18740de81bf18f2312c04490b4a17707cc11650b98c3a030485bc5091ac542d607d8182a1670b04858c0af0d8242be3ba866c943b187c05e838693fb27f415585b493fb28744fe50ad8c3e42ae05a8386a0e701a415a8d6783f208ea6aec3af070528fe7f5860a943b357430e85d70b8e15442a78d67084210dc50e8a3f143d359e02b90ab1ace175c2e784111a8a402c839856aa15740245e550a980d60ee420250a780324296016821ca147012c80450a1a13631e284fc5f5213b18cc32ac7870caa1de63bc8620a137187c84cc61d212f02240c150959ac63514849c4610a113fb62f68fec8c9b0d9c3268a43212317b431987870caa1d9c503507386123462837c30b1a3128fe2178d50940f17b4307464da0de130c32685cf0b8e41ca326c9fd056a175c2e7864d0ad628fa4fec61f070d19361b389fd0bf218cc3c5864d0ebe187c50382e30c3a28c4520852f0b8611ec515505b8c3e1b7615c83828ca7194c36e4205a0b61b7a101c203040a178a847c5e50666185a846c4bd0bca0ccc30c508b8bca12e430a50898bda420c843c7870caa1d9c3075085820e0562841c5ed0c6942063b4907f8efa1b3283ec0e303d541ee30190798bca0cc430b50778bf60fe425650758bca41ce1988618a0bf1884288905f0ef51bd630185e5065e1862328c7370ca21bd41c7507183fe00ba837c367147228ac836c5f720d718d4834c7870caa1cc42865067839e143a832c5f90c691b5e3c486d6a0c7131482750618a1a1c4482fc77d0e651b3e08d81b48c9f1b3c1c7864f0de541763c3905b8f121b2a82cc2f32037188480d86cea0af0fe47e547618ec2170a82ac6910e271db438950538e561ce437350518e1e1c8e3c48722a09f179430a504d895a1c3c38dc7890e35412e30f835106a60bac12e50498eda1b3a823c2d5059a030a822c20905660972821c3610c594106157825ca07f182c81ec50d20771dac3b68734a073179c2a750378bf20db417f503588ee1232819c01500560faa818c1fd03f6409a817c351204e022c0fd82b104b940b6046845b078210fa815c2c320531a9c3ba86c086ab187c1ad8354a04f187c1aa502586be18b2811c06b080140863ac8680a03f02ec05f802ea03b188439f901b8eda1dfa0ffc1fd03fe178a80cc06b08b6100280bc06b0c2a1804204501588ca030a809c02b0241186e2f2861aa023019406e807aa01f147c316500d8a2a18b221bc08d077610da805c455080701ac20b83b90805402603280df084601ea803c51b08ae1412802c06508aa107c201443788a610da801c455083e1002800c621071a1dec3be86f09fff0d8c3164ffd885e165c2668ffb8c421c8c7fcc7890ef13fde159825e9feb080412d4ff38c1a15243b4873d8efa1cf27f8c6210d7e1d6c3c04fef885e134a7f6c60d0c663fae3b38fe98f121e1a7f3c10302f93f962f9860e9fc71204241802e9fc316ec1784fdf85c60da419e4fdd88f6133220ac3f90829) (ReplayFast.packedGroup 6 0x19aa8d2c0d705020b5a8d1d0d518b946860ee81b4a33f1dac379519d84020abc131519b8a16140a8ccc2a90475465e30691958c421da43be877aa32700540229191837606028c7c7590ce54636312814302920ea28c5c60f08f61da439284ce9acf0aa46b35189a076143a8c3c56b159d1e1e8c287870ecd46162f6860ca307435484d90ed0052005486c821ca2e71e2c392c77d0e4945ae2d0856a988b16842da417f8c3e45cc4cd817f135a0dac0e4838f22d61bc20bfd173188a05fc632839d18c105fe8b9861d1002187c0ee817e988b3114091861f1336176c2e7836706e6262419683248ed71db43b551818cea02ba8bfcc6519b230f2622d17322f204e48bc917302a631128bed0d521b145ce30f899b0c4a45cc1b3836b06e626b44c4832d075145ee22b8508a2f330e48bbccd918c145d639087390f1d45ce30f899b13ae17dc31a878b0efa1b8465147118efa1c428b5c77d0dc245aa8b8c2dd05e545ae30f8ca3133545a61c4861f22d645a28b7c61f22d62ac28b6c39b18c145ae1b9836b14d145a61b68a56a2cf095435b86b50eca1ddc35586c322cb42ec1b682c6a2c717dc31a516185ba0bc28afcd1f089e34aa8aec0890c3e09848adc02921354566209803900e5450e8a18c24a2af0b8c1b9833e99470b7419f47878f121e1c84149fd857a175c2e78ca3032e18f44fe515598b6161c637515382d231d2651c61f05720e0c6518625057a0ebc68891518c3a401a8a7c4590185453614982951979302630f830b070d301607a909a979f30246028bcf030e2f4a602c18d03123012604cc09189e062c5eb514b8c3e0ccc19883809947328c15c91498c3e0e1c1968382a28f324c0df8c40a26f0b7489b5129a25230940de8c28a28b320c0de81bf18b63364619502b8ae640b48155143824a03b40748c04a27702bc86b86b48d671dd43594ca3857a16d25edcca317b62f82320c61d19c640b4670463980c20a6405786710c821aac33686390d8244ea850c08b0562187c12f826304ca07b4850513b8c3e44ec85d514183e6158c11a513f824a30ca4fec56b13f9328e1378269194544f634e865b8eca196a893c061224d44ee17c838107120b1a89cc61d0a12333289bc2f1040a0cfa36fc7890dbd35062ad85631a8144d630e9133811a10ea898c0d1019e2e62897c2f1225b4204306512b810e0272894c1bf0386313a5edc26717b5449e01a806e8d9b1b3417851258c3e176c2e790c5064e0e1a891ccc90ac634e2332c7770cc942c685882c2a2430be485d511f8c3a315c6378563205a31aa7fcc5c30c423fe43ae511d8caa18d288dc6552105446606c804f0131445e8888ce68d531aa488ac7770d6943ee87d86aaa2270184882511188c243e2815ccc917764414067902aa20704c40da47038c4a188c0228047037119de22991028c97113c2288d388c931c14057864b0ced001635386af0c72192432b87030009443e33880aea21b02bc33686710c72190432b86ff000b0014039510b8eca1bfa884c6af0e5e1c0a883c1ed04c544160f9822ea207021c30e843aa1f3187428450f18052098a85ac2b104c535768768c8499e31874227845119ee40b467a4cd9811242d25f3d02d1a7918f631e90d90f8a43c466c90f1056a189430f8d5d19e2065c31e90f121b20ad430f8383070e0c6c87c8be6a20301bc0008124a1f330e403490f90386017c065826907120a7c041910101c6030c22590b2a203023441185871a1543e663081dd219533c667890f1856a187c18483868c7b0ad4034863d03f243c487c46458c8a02ba87fc7650cfd43f633f90fb8eca19c2322c6450ce543e615a90e30c7a07e40438069018608f487bc5d70b9e11542b446c98c921b2287ac1c3188d001600283fa994f02040418c5a8c7b0ad4043863d00d2065c312861f050e0e0c1c3838906120c6c87183af018643b46538cd9187233c4630829f03860204225808700be42cc06790f51755329e6788ca704ce336233dc7750cf543d6022809ca15f017c01b80cd00de02bc8578656a1e70ad403490f1861208ea877c7590d11438e312861f01aa357286fc08701b2027286ec61f0492168c4cc49fd92e6168c4b8463d8c3e43720cbc6250c3e065c86f80870c7a346415a89fd050e43761008262a17b187c1cd83090701346631e8cbb19a607bc030819704ca189430f8d19014a02ac85e8c9d21aa33fc14382b1070e0e0c85cc2f90712439a68cc63d1976334c0f7806121be021c86e81970c3e346467f82ab04f233bc041829b21720e1c1c182f9073608b43558765143a19c4061844b015d42e60cb90df1a3233fc13c863d0bae176c10590d5193a021c86e80cd1796011485c46458c8a1a0409250b980ca0aac30f85db0bb2175c2e783870706030c1cd845308aa402419383cb0256407a68cc63d1976334c0f790df010e065c13286250c3e0af414382b104c600a484d8c79010242e485080d1193a431468c50b98c3e0ac486f808704c6007c86e844b0185428614a80610c3e02bc8598671071219041c086ab05f208b2837c0870135308e85086a68c7b437c85c8c9d21da31e483782f921c62f2c02e8197050233fc13e8cef0526308c31c867b0d4e42ec669831b189618f4875c1c30249308e83790df032e0a0467f90e31796033c02e90b9193a09f4677829304ca)) (q (ReplayFast.packedGroup 6 0x30405d81650c3a187c6b1856315860cec1b98ce7220e08d2929c08b054e030a928c2a70c3e022c12f924f85a6030a926ccbd0ac22f72925cbe90ac2336a924c02b087948de69582b90c3e0e0c30e8625200e45241d7416582ca187491b8508a48f187492152458bae173c1489216a487401c646524182c6187c0de9129191a0c6c1c3523f8556459a91ec61d2477023421f5239943a030a91bc45702c948d614c82a3197d48ce03482a9018548c630e900719092f5e30e9007190615845eb522f99de15845ff52238bae173c91141f58d6a07d22b3c2b70acd48ae02e8557218507d619d829d010207d2913c62f1ff1488e1569216a42b18748bd486980ba21a265dc66d0eea195c8f48cbaa1830bf4860520ba416486c670520b87ea113490d8ce2a3a70a5c1508cbea33b0acc90f51878c3a454e232850882cb10ec0b241f79ac607dc14f8451010201740f988698ac6430a21dc61d02d7023421d416582d6358c2eb85cf0c3e352c0b280c5019a033c0638c9919fa2fdc86a80871a4e15846738587067621a48a982a90186115469e85691ac2156456751539ac633348a9855b1ac1454e2eb85cf0c3e461a65acccd1ac6175c2e7861f1a7a15cc33ac563159d158615391d282cb05ac6b18d4b089e059469382c119ce161c2b081f7999a07dc31e456182d6358c1608ce70102058c30f82fb19fa18e48a9899a85f7187c155922b07050b06040805d0c3e022c8ce82b10f8a333413183870706099415181ed05f20e2411686af0d4e1cbc3ba86750d8202bc16081bd19fa435464c416582d6358c227808100ba071415280af0cde1ddc35a8165239a482c673416582d6358c2278081038a017415280af0cde1ddc35a8ccd02ca339c2c3833b03e609520b2cccd02d6358c2278081038a017415280af0996059417d8cfc885b16147fc42fb81160a9405786710eca1aac30f90b104ca09840f681fb218608b465a85610abe0bec1388ff882cb022c33787770c7619b43ba86630102017430f82a723a6097c1318bf704ca07b40198093085a0594007443b88a610ea8b3c08d0c3a114c0729227087d34ae0cb8d2aa26b0cac09c8322a1eb03340679223192505ae30e921502d534d622f913482d705ac040805d1a9643d414882ad056e0ae41598cfd199a349c67380cf03e607149178d3d1a6a10c48b34d3580ba02bc861866d0aae1dd480586571a6a45646b0522f889a430c2ae8d60a1eb11646a5816b0102187c2d98cfd243e3584673922f21ea06f40338c9901c61f54061522f8526033c2d8855700ba48b469e8567199a07cc88290c30d5610c43b286b704a948b6067844d221940a681490baa4570e6c6884be3819e031c5f15213a42602ba914d04707362872911d0d519ed1f4622c85b3243e187c91192290fa2030a914ccf70c4a187c914521f8c3e022c131801f243d48a60438bf3051609a4407522399ee338c1b386250c3e038c06c8c93075648865f9828b140b09a4502521f8c4a187c045825f04c6030c0fd921e82d7059c0b59223245202f415c92211a4d48a6623861f2452349c1c3838305f20e248d58c99218a3442914c61f06764884673801f0036098a913c0210185489613389fca447019c9108d270572302468852218c4a187c19d8ce701160acc12f826303f6116406185b3243f0364147521d8c3e022c1598263005a187422f843ea43711642eb85cf0116467490cc2b3242f15bc2d85215811a117c21d52138ce2196c0395211a39a339a907c5670b6633d2906c52108e5482e19d81f58b0e07d2904cc4b089e3102320c641089e33ba903d1e119b60a7c695520582fe455463c44338b0e10ca8f0c29d23c142f617c823a83ef42f468841f584aa094c31784cb03ee07d42cf8ff8a21b104402e910c8c97192c6a2844d1aa1480e33680ae940b0e2c19d8a04a403479414b8cdaa3ff329c62d81f3218547f68fe82a3054a33128feccd3054234aa8fdc44f08a22f9e5f38d4aa187430c11751f986da08b28eec2fd23b947de2c38cdaa05340a416351f585a21f123afc77d0ebe170a4bbc36b12ed47ce3b2867f238929361b68a4c949f0db45274a618c3a187c5308373155147a602e91e8a3e30b441d551ef86760dd28f6c65b0d8947ae285847280ef017403b51e9806e01ba8f3c0cd052a430265dccef239632ea8f2c29d052633ca2b3c5670b61478e2c38d4aa3c30a9467751df87160b1a8eec2a121830174880872f0d5e08b400580032181440602e865f0d06440287dd0fb0465293e30e861f06d6293a8edc26505ad476630f82ab070d475e8b48ab0a1af003c05790d70c751aee39786baa39707ec8e551d583f60a2a382c6ef0e09474e043861f04f2097a8e8c04f04fa473e0fd821ca39b022c8ce519fa33e0e4a8e5c61f011609dc13051c9856e16d289ed13d03a543ce0fc90f2a38f0174063809300e2196c33351c581da04928e1c33b049d470623d84cea37f187c8de4d6780d2359a8dec2ab070546ee041824ea31f463c05750f78b5a43da366c77d0d9946e684d80f5037546de1b5838ca36b189430f828f051a46ce1538262a33b187c8ce51b18bae171c2a851af99b230140ab51ad8f161b863be86e0a357017406681bf03a6049487f869c8d731d6435c51a98c3a119e28184670a11469e035845507721002335c6bb0e5e) (ReplayFast.packedGroup 6 0x336463a40ad8c3a059405680c5019a033c0b7824f17c63214043867721ea1ec40cb910719ea11548a6868719a91ec615c8459218a48e2127c16f015a033464441f7a48e349a0b7c1f702ca02b4063816f0c3a093c5f48d2b0cee347c343c58713bd19066628d2b0c3a175c2e785731a3a158c5b9424f8c3e18740b28a6103ef02b406780cd03ee48c467e41f7815a031c0668bd7242202b4063924d019a2f5c0b7922f02ca07dc12792571a79093e30e85d70b9e0fd42b18573118249420fbc16502de175c2e784550ae634f42b181f7082235820fbc61d08d22c620b7c0ad019e059430e861f08b216cc1278a6119e502b60b281f702de112c05687b10d0e065c31e8bfb08a245345ee86408d0f1ec40b7844b03ee0594312861d0c3e168415c8383070e0e2417c8cf110ba0d9c056923719fa1a1c6664cf18b420d9c160923719cd1ec60b7844b0c3a1ec45f7c5091a4d1ec630f861d02ca1ec4530c33b1325293e5278a608f6305bc0fb816517de2fec6508451089e1ec45f34ceb871629825f3c61d17cd3286312861d1a56358c80383ab193a0e2c4d24bfb99e233fa5f7c16f03ee0b048c38ce68583112c8ce424fa33a33520b7c1f702ca43ec0b7824f032e18f451982c117bb0174036861d0bae173c30f899313be168c124858720562772160c1f702de093c31e819702ca18742eb85cf058245344ef85a313ba445c2b942c182de093c0cb845705811c2602e8708849f05bc0fb81650c4a187430f82b907060e1c22c824f10bb01a418483af0fd2038c061424f82de07dc12785a106ce48dc666424fa1f6093c149816f0fa3187c35ac2b9070e0be41c183890d0f0174814424f82de07dc22c914d02e343e4673416f97ba439c040805d21f607dc0b791cd240202bc33787770d6a1a1c15b8ca102e211642d885670aae34748868d2882e30adc03481650102187430f833b10ba05c4005824f04d2116469a85b101861f442ab80d917f6159c9168bee99430adc8e684590b62159c2ab8ce1221a33aa0b7c16f17bb07dc2da416fa1ce07dc040805d194244648f280af0cda1dd432b816f1a3a33140f9922b2016346c8ac8d2882df020402e80af0cde1ddc35a868721f6059430e861f067621740b8816f00160614127826504d2099c5ee805d015e19c43b286ab0cda1dd43609164a23311640fb9119233a336a88cd0e708b243ec0fb8165010201742ed85cf052e02bc33687750d82467416391df149e44d464150e7838a06f49238ac29943439c0fb91e521f60594040805d0c3a187c057866f0eee1a1c35a9151198a0cec42e817102de002c0c2824f04ca09a41338bdd97ba446465051518ce21d94355866d0eea1b0402e90bb220a0be42ae82c7149e34a2873c3f521f6116490d924519b60714873841119d54536158921ea20f18f465f8cff0c3a175c2e783f50ac615cc4ee50fb83ee16d40fb845921f233f2873c08100ba02bc33887650d5619bc3bb86870cda1dd4360865702ca32f466d80730002000c0b8822d06d20b1a6a2c185013528ce8fe92351a311c2606080bb0c3e098c12f81ed04ca439a17dd14d053632fa0fbc1650c3a0af417d8069239a0aa40fb844b0e12483c5198d2b01ca030c2d288c6946705948e287b1a22247ea384c2a907ea459c2d9864a83ef0bec15481f7038a490486a9151158507de17d82a9239a01a415e816502c61894311861d0c3e07dc38490d507060e1c1c482f9063628cc90781971a8a03948b380c3010e231c0db85870f62324c0c48bf29a8b320c61980e501da030c8d5808703122f82519c08100ba3424219829f015e19c43b2867f08aa43ea384c1f705f60aa48e68069057a0594384920f24aa34ac07291671466030a384c45708b2471422a8d1c8867116422a8d4483ef0bec8e6861d08661c242d9850903ed1c2621982fb239a116422b81f688670bec8e6808100ba10cc2d99207220e02ba219c2fb239a020402e8459240e02bc33787770e12116417d91cd08ae10ca92dc33924b316142c08ff8946728cc68f5255a39a059430e8509238b187430f8d3d19ce358c8169258a20f19bc3bb870905f6473430e8509086705940408d6319ce10ec2198d4aa1f7471461f4433876e10ca0fbc1f719cd3426673846119c12b0e0e28d2685f72b0c17d85b30556065c22791670c9644446a542fb9a122b0c87c82fa9a1343ec561861f05560e0c1cd82fb22223422160c2c119cd3226155861f07060e6c86a8c88a1f72b0c155861f07060e6c86a90fb037a322287dd1071586065c30f82ab07060e6c6618ac30556187c1c382f901020174151856321f602ba8fbc1bd1931441e23282fb158532ee14d90ba958732ec30e917b1a4d28ce30e808b23ee231a461cd2b198a18742eb85cf0c3e0fd42b185731182230c5b98ac301860a9c66d82cb049228ca65dc61d1976112c2849106a3f7187422591330c95441e30e85b323f6358a65dd215199a441c2d991fd02ca187430f9255205a32ec92b92598676478c562525780d6494265dc1c501020174057866f0eee1ad434381650c3a187c65d80e5067607cc42e816f049e02440c28265013e2ffa92ac1650c3a175c2e7861f0ae634f46b1856311822b0c19d9251a4a2339a883c45923fa441c22a8d3ca20f175c2e783f50ae633340e2808100ba02bc33887650d56))) (q (q (ReplayFast.packedGroup 6 0x1dd432b8c770b0e18e466448c18c3a187c044818301ce00a4865818519b205bc02e8383070e4494131838905f2322404180af0cda19c43ba87650d3219fc0e9812518511a06163816f06ce02b462e8c6f18ae1a04227923718e91a060568c6f010a05bc02e861f015e4284338886918b61d9415c86ab22420e1a163c16f015a176c2e7861f05560e0c1c3839b22ee0c9a0b7c0ad0c3a187c1638c650112060c0158c85015a0b1c8bf8c650c3a187c044818301ce0074014816f17c605fc0428681198a473466d8c9d0b0e34ac15b87b1118206fc9218d269183017435380ae8f63112c22685671a391a9e02e86710eca19fc85e81248d0302b4163917f0d0206fc0fb468182de0b1c67980ad18ca187430f8089030603d460a8be3224e195c3ba866d052a021402e80af08962fba163c2c708031874046861f080249240c14401815a1874229850918e901ce30e902d015a017422f921d247a00ac1dd909b18d231746358c5718b600e420780cf00e6195c3ba86a70f624412163c0ad02fe0b1c34091cd10d233645ee82c70d024734434861d0c3e02240c180f501ce00ac014816f17c633648f08bd300ba230469c8c411832338c01a8083080202bc2258b738a12352a200c06900ba19b433887750eca195c33f8071024a102c17c840091830b1c34091cd10d2187430f8089030603d4073802b005205bc5f18cd923c22f4c02e8085118202bc225844f216d2306056817f239a01a402e866d0ce21dd43b286570cfe23042c38ce1181e44fc01a82f900e2102c200c23b01821002460c66d0eea195c02e90e88d032f4c163816f015a18748fe8be919b21a040e38165212630fa340c16f058e2f4c8fe8be917c6336468482c723fa05bc5e98be9011233645f1861d0c3e060c01480e7118202b40bf868116e62fec227843119412dce8ae80850c3a187c044818301ce2f8c66c805d015e19c43b2867f16e602146004b7380ba30d45b98cbe8d031a0487c8d6297d302b463c886918ba31bc6358085089e2fa4888816497d3033c02e80af0cda1dd432b86c1019e022c30f8be900520984625c26505852fa6035808b015a01748f4806f18a600c401c81fb005e0ee46344bd3858e2fa48e69215015a2f4c0bf4bd797ae312a678ccf719aa161c67f4be9815a2fa40b2845719e92fa60b782c723fa1abc30e861f0112060c073802919b22f8c4608509058e47f40b786af011233645f1861d0c3e060c01480e7118244e4163816f23fa1abc6788be307ea192c5f48cfd22ba30061328c0099e302146a54c0180ba42c25f4c6af011233645f1861d0c3e060c01480e711820fd4325805d1802339c6b1808303e6448c86148c18c3e03041318be88d5f02b490a8c74858f02b430e861f08b20b1c3578069056e159c63580892196060c06180f51ab91abe22c8cf508b218742848ccd02de116416388c1011233648658be30c3a187c0c1801d01ea40a4159802b23a633c481586af081140ae8608c3e8d5f01742ab91050d5e311c39782fd220140a60618d5d8c4a188c6ae4cf1a18230ca460c61d0a122302163c4590c4a188c30e861f058e02248658183003a03d467882b70186357607180d9037533c622c82c719b233d40b78be323a633c41598c011a1333248608c4099eb02b430e850902c92f8e06680cf1aba2f8a600c3b7089a02148e9805d015e19b433786710eea1ddc3b286570c761aac63b91390c3a187c044818301ea039c66c805d03e6003c01a8c0105fa42ea63bc61d0c3e02240c180f5181e449c65e42c788b205bc056861d18ba31bc14b8085058e0adc2d8855718ee48b40e08165200e313a163c16f015a317430e8509015a315c67882b318b607cc2268085052e033c02e8165015e19b433887750eca1b0435591f9058d33c61fa85d70b9e485a64ed1e524023352219c46518e905be056817f0c3a187c2d9843318ca34ac0448183005605bc2c38c859a3e10fc22e8d2682df10cc0b782a719b51a0630e861f0112060c0738cd9015a05fc02e8085089e161c65e8c3305fa049434087590ce602bc06680c7190643b45f04433886618742848433015a1874642808d087e00ac84d8c74990b16cc21980ad02fe230437d82a717a7339c8f18d628df71894311861d0c3e1bea434c0ad240910ce056817f018221a48e68c8517a610ca642c0c1017e16cc8e68c850c3a187c05d8183005208f42eb85cf07ea15a2644cc332356320a642c0ad02fe31e48b3915490d302b422b80c1017605fc30e861f10d210cc58c81830052098c5e9cd090b0e459c22a8d389633115463548698182459c05681650b6647f406080bb02fe187430f886919b2060c01480e704c62fa406680c719ce2c642c38c9321da2fca434c44b018202ec056817f0c3e31e462b8c6f22aa02142b0826317a607b4063886897ff0bf43224be9889602b40bf805d17d2020c05786710eca19fc5ff858719922dcc6204bff80ba312c5b98cd297d3112c06080bb00ba093c65e8c33010a0bf405790fd227d2f760e38c4b18822f5e2c38c3296e70bf40924b19993a43b45ff4a6199de158c65e48c1815a31d242ec2a119791ec62ae8c768df702248658183003a03d406180d701c206ea343c6fb0cad05be056861d0c3e319466d808902dd093e056861d0c3e31bc671816fa1e2060a0b2c1c7188e) (ReplayFast.packedGroup 6 0x374061816f07ea2c620b7c03d0b6631e462b8c6f18ca176c2eb85cf0ae631ac2b182c70656309417e8640807b187c0b4808b054e098c00f868102d2091419c924b239632a401e8cc500c216cc8af8d1f010247f430f808b054e098c0f68d1d076e05bc61e80ed0386003c31d87770cde02bc06481f682df01cc0b78bae8673187c0b4808b054e098c00f83390d03039422a80c282df05a4045861f054e05bc13143398c3e05a404582a704c6007c21f83388ceb11ec7fe46418c3a2a242178a9c8673352c2d985cf058e176c19581710b9e175c2b98ccd0c3a0ce45448d411ac50ce630f84cb1ac6350454e8a550b0a160419c9226858f187c0b4808b054e098c00f82c7087f0394200c45701850b1e30f816901160a9c13182fb02df00a400f85db0b9e04f4191812c82d3175c2e7861f02de0b1c90281c51586347c6628cdb1a5644442c385731a3a19042b18169159d0b1e2008c65058e0592200cac3058f4444123416f8c3a05bc2d99205058e100433a8bef08c210fa33ac61d0cea424c6a5467587ea176c2e7832b0cea1a0435346af85fa334a353c3f50cea187428481708d0311840b846758676187430f8a570b0e4252200c2c70b6648142e780730bae187c2b98401175e347c6628d1d1a56019406e85630b0e190456781671a4e256c381862fa35201ea200c5cf0b66175c2b982c7240a176c0b7832b0c3e0cec2008cc91882354489182fd14a9100616385b3240a485420045a5921a0db448d42c78b6648142ed85cf02de0cac30e8cdb19c632f461982fd058e424c673431b808a01ea163ccef0c3a175c2e7861f19c215cc5308a5515122a74127c339099618bc92c4171999a0bf4623416f82e20b1c902831b026e05c416392050b4a19d4888831b02de349c88883f5240a329c3408be70676444430e861f089e161c4338ac503ea32643bb866f015e03245fb841f049d1a068888d628ceb0c6c09b85cf0bae15cc18d80dd0c4a188c30f86751a3e331468e8d2b1186158c2c38acf02ce440c4ad46758c3a2dcc30e850908011696163817108ae10fe22a8d4b1a4e10066b1833b0b0e32d218dc0730bae173c30f8ba1175e2eec5e5833b0b0e2f0c88885730cea2eda17dc07317850b1e22c9223222201cc5e1824b827a34420b8c24b02e1026e881809a849f011406e806700f5092e22b8ce682df05bc14e829b198905be42e8cda815b10bc5274073880205bc039861f056a0e1c1848383239a189435780ad075e43b486c824b13fa460c5ed424b80e605bc056863d0d5e022415a80692196187c1c18625070e0c241d781e10186119467e40ad8d5e05bc039861f056a0e1c18d82f907060e248e690d50df616941278465032d01ce0b7861d0c3e092c046807319b2060c015843f018211741c18387224a0e2417c824e80e7092c04682c700e60294055816f015a187430f8c5718ba0bec62d82b107060e1c131838905f200b4384843e85f70b1c0568c5d18ae1874125902d085605bc0bf85d70b9e0bec0cb8573223e43744b8867721b10bee03980a501561f440b7424b82de187430f824b0112060c01490b50c3a187c1258089030600540148cd9058e05bc056817f05f6065c67885a521da43644fe821d17b5169603980ad02fe45142c3914685f705bc66c861d0c3e0ae41c18387224a0e2417c9153049f187430f80890306039c865818519b2311c8d58c9884970b1c03980a5015605bc056805d0c3e315c62e824b01161f14158826304ca0e0c1c381ed2171092e0568073014a02ac0b7861f10d21ad462d424788ca488a039c16f048e092c039824f1a6a18f2127c16f048e092c039861f056a0e1c18d82f907060e248e6808d0c3a435412790cb03061a9c37d818501ce117c644829f032d093e123816f04961a04039424b82de169491f8be280e7091c046861d0c3e0b1c0398183005610fc060844b08be28cc4604073848e0b1c30e902d02de02b402e85d70b9e315c6358c5d052a01cc0cb857308a2158c8ff87fb2141091e0b780ad02fe187430f82fb239a0ad41c1838707120be418d824721ea169404490cb03062f8c0c280e721aa16cc6448587032d091e0b782fb0c3e0ad41c3830907064734312824f048e432c125843383ba0eba125c24702de01b486a91ae848f187c0b78383015a05fc4348c5b0526092c1238c5d086648a4168880e849f05bc17d861f056a0e1c184838300d20174312861d17a60224865818301ce1a9c1d781e10186112c5ee80af010602141274bdd82de187c15a838705f2017433887650cfe04940b7861f056a0e1c18480ad22f11a9e30e861f0112060c0738029219606140b782b5070e0c6c17c838307124734034805d21aa1bec64480b70896020c86780af0d4e30a25e9c16f05f61a0630f82b5070e0c240568c6085f705bc2ed85cf05f6169466c8be30c7346fc8ec839b064d169606780cd02de02b48d18c4e85f705bc30e85db0b9e187c2d2829107060e1c1c482f90c72022466c90cb0306449419381850052039c1cd826305f6322231cc61f02de0a441c180ad18ae0a548b68c5c8b4b18e40b780ad02fe1a042d281968d0318e4225861d0c3e1a040448183003a432c0b78c05057240a231cc68102de23041588639010602146714639815a05fc163816f0d02230415882b919e2065c02e80af0cda)) (q (ReplayFast.packedGroup 6 0x30c23280ad1a95089e1258c3883af01cc5d54165874a053c5278073085e2eea04ec03d013a347c0398baf01121894311861d0c3e05942b082a704c600a40c081bb0292340a0b2c16302fe336c2c385b31a55027601e8cd90bb6173c195809d02c605fc04486250c46187430f81650ac20a9c1634165807a33642ed85cf065616cc8fe862502ca0ea40eb420b81ea00ba0fac04703e9075e0b181d702fd059604e80dd0b8e176c2eb85cf02920554113820b03ea185419a838905a205920fac0890c4a188c30e861f23250596032816302fe3364044861d0bae176403d9009083e11b41e58503005e05940738ce70636332462082fd03e90c6e6738bd70b0e1abc0fa4227813a05242e385d7009240242a780890c4a188c30e861f0446089c014828123210b1e1318029030206ec8c6814903ad092e17e8cc283eb05bc092867f0eca1bac1ba824912bd075e0568d0a82df017c0308c2e813b058c0bf808900e6187c5dd85b31796161c5d282a722b6098a01ec03d239a0274637920502e231ac226816f0d8247346538c65189e07040b88c6b00c6316c14e8c5d01a202bc33887650cfe0e2c31283ab056e01cc5ca80690bb6173c0fa81f903ae08ec192813f18e507d662e91cd18b61894629828704ce258a0ebc17118d6018c15b8073172a01a40fc823b029204f417c914282df027401e91cd02d316cc902409d813a1bb4353809c814700b41f8409d807a473465380a3013a347c2da8cf3191a03440de8073175e473464e82b702e21ec468e8063076e02bc33887650dfe11642d885571a520fec20690a31a35027631280a3075600f48e68073013a2eec64986fb1a9601140fa409d807a028c31283ab02d205bc0eb833b058e092c043816906760b1c06f91cd0c4a171c2eb90090a9e0274129c1f90445093e09581048497473419c81f580d2094a0ebc0df0c4a0eac8e68c9d00d233546778c830716075c20f831b19061894311861d0c3e06dc1278be083af473466a8c830716339c068844f038a329c30e8ce100c602bc33687750d3207d404381d70a0507d60318ce70c4a188c30e81b72336092a0b7c03d014618941d58169038a473464e8ca700d205c40b781f50676094c163c61d0c3e011c0228703179e247c217892284a7037c31741f599aa320c9058ce101a2018c35a416f856e116406f8625075647340348339010e030a0b4d1cd00e6187430f8ba5174e0b1c5cc40a3807a473403480730b8e175c2e782a90b66028c5d78d1f19b634ac2c3816f1a3a15a4694823d0ab2005c0fc90091952154468d85431705028e2d9803d0552473403480730b8e175c2e7861f01462eec6718d51067605bc69c85691a9e08f42ac801703f2402465785511a5e150c56540a38b66028c01e82a900d218742eb85cf02d203740b78569047a005c233807a82df037420f807b0032400a0b4d1cd240e0aa403480730b8e18742eb861f17962e94227858706762b140fa87770eae05a45db85ab178e155c11e900b03f22ecc2a78b9d0a862b320b4c44f00e616ac2ac8bc68147349c6a58ac3007a0aa48e68ca70b66478417d80dd02d20b5c13287c51a22159c0518d6319ce161c19d816f04a60be418786b723e6311a3e2c44f1ac5159e8e691e11586329c30f8d6319ce161c19d88672276094a0b4d1cd0c4a188c1d48567036e05a22b3c0dd055201a42eb85cf008a01ec196841f0ad209020b8c4630acd00f601e81710d833184039814f172900f60b88c6f007a31948e98c5d189e1b046328c570f8a11348888c6a8f8b021406881c100c21ad2384c08b1fed1b060b88c748d6b02bc33687750d82477a0b8c171007a16d48c38d268cdf0acc2d843fd80ca012403d41718c3a05c480383fc82df187c19d816e8997132c7fc43fd82e201cc35a8bc282e318740b8917b1a9505c601e87c5242a05c20ebc50b01a601146a281d682e300f40b887d105f6326466680d3008a18941d585db0b9e358c33781c50102034403091d3089e02bc33887650dfe18941d5838b00ca1c24265844f00c2175c2e7861f0ae634f41db856307fa2abc58485f724b51f4631283ab0c4606dc64c861d0c3e0e2c6b18bf7049f0624495891b049e24ba3e2c61d22f633f2160c08b0c4a187c86d825e82e3189401e817101160acc30f825f04c607ec14782c101aa007c8a742c1807a05c4312808b0566187c12f826303f60a3c00f826523a60714040807305821f4423280c301a61f145d347d1a3a607140408cfd0f8a034c8a747c580e62e845cc913100c20e2c8594709883e01ea0b8c1710c3a454c6a546fb99c633dc312861f244105c60b886a70ddb187480386b5829e3442353c61d200e0bea0b8c03d0c4a187430f83ab02e232f465f8c7f058f0cec1c58ab1085e2aa20b8c4590c3a14240b8409d850e0272125c1c50102187466a8be119060624065838b03ae24bc495869f0862463a0b8c0610c4a00f41d591d3038a020430f82fb19ce0cec67e82c719320e2c0688ab1086202bc33987590dda47bc1258170858f18941d585db0b9e0b1c3208a4e8cdf33ac1638641827a0caa19cc6250c3e0a2c6738cfd193228145fb42c78c4a176c2e78323074e293a0fbcbaf029e340a0b7c58723ad05a6673833b0c3e358c64c8bf70b0e0624491403d80e6187c0b4808b054e098c00f803d172a) (q (ReplayFast.packedGroup 6 0x11548114a6185e241fc378838c949f11542394285850a18b2519c3b907d5287601683ec940b179431649ffa06208724fec01f043924ae027906e923f191c365491b88aa05c2486c04520dd06ae02780d5050a06ac04c48c385720e12460d01d0a95220606a912a90d3013c433c0d920dd217604986670cb7196c03747d1809a02823e2c6210dee0e3a3d8c1ab035a18b21dfc3bf077a178a3c4c06f0f0b42fc35c47838caa18c23c0c6fb0eff1cdc286477d81c611ca3bdc4430eef1c3437d432988f20f44246432186421754194423384661dd688483fa8edb0184861476580aa404a002c06300091d8e0df90ae82d30a740b447618106470a3aec29723bd1d6e03191408eb301fc8e347578bca405a3a9c61f205d07de0df81f68d0301ac340474d837e479a3a5c05304391d2605a90e280df0174037407580ba01d2038c05d00e105b6040816c845b01841164251810609421fdc06307f5024e03f809284630184118423580c208d2117c061045d08ce03082328253017c094412780be049a092c05f02491d063b687608e3f1db438f46db8eda1b6a39fc76d0e7d1bb63be86ec8d7b1df435e468f8efa1a3a31fc7650c7d1ce63b287488df31dd490146f78df21bda374c6f90dd11b5637c86d48d2f1be434b47378e721cda395c7390e551c8639c87208e2f1ce438b470d8e721c3234ac7390d291cbe3ad87528e171d6c38547078eb61c1a381c75b0e81191e3c486468dff1e243a646ef8dde1d2a352c72f0d491a7e3ac869e8c771ddc31d46a38eee1a8a310c7850c411bee3c186208ddb1dec31046eb8f021882360c77f0c41170e3b185c28c8f1d742e1400f8c8e003a321c643001d18fe31f800e8c7718ec00741f5819a01740fa46bf80c232ea35cc0ed0d6b017c875464ba416192a357c06923311aae8b4916e8d4f1804845468981164112342c08b208119fe03590028143021c05045518bce154211dc069047510e60468438887b023421e424380d2090a11fc069047d08f6034823c848301a412042638116098a12dc08b04b50976045825c84bf022c12f467381163fd2130c08b04c10d4630f8350894717a425144e98c3a13a2275c61d09d513b630e84ec89cf1874273412d80ce04b204cc0870131027e043809e8aab179c2aa45538bce154a254c5e9095112962f484a4894317a425044a78bd2129a03dc06500f5185e2f286168c33179430c43578c3e0d5a1a9c61f06a50d3e30f834e8ce302247f3417d811205f20bdc08902f50606044818089df1874277440580d61012203c06b080d026e215809a82cb022c0b2466d8c02413a31cc3c1203118be02490108c2b01cc5e545ab80e62efa2b3c073177515860398bb68a9f01cc5d9446780e62e9a204c07317490dd60398ba0867301cc5ce431b80e62e62163c073172109560398b8c849701cc5ca424780e62eba113c2b9229d07d689e806e83a71d6c35f41b3819e449a0d8c35f050d065e0d9862b036105a604181c5067605a40b6417180d610220b4c255015f1ae4344409d854201840e291ef21761aac3b286ea813700f42ed85cf0136336431c409b8136476401e409b807a0aac30f838323ea074c30f803d0556173c2ed80af064e0e0c86a8367013602743128623036e04c45e782d11212167c88d895d027e1bd204dc5cf0bb60c9c01e80dd010e011486a86250c46026a04ec03d0b9e435431286230c3a175c0db809d2222091c2b98197240a161c65e8c8317c233840c48563085e252a04ec169007a435430f82ab0706027464c86250c4606dc673817117ed027601e90d503ea027464141f5807a074c0578a1d0556037486a91f7010a33346738bf700c20a6c0c480c9219d074e05781d682e3062416890d10f3502be01e82ab0c3e4322056c7750d0902762c385b31a3100f60578d0b007a027405781630bb6173c66c832502fe18941d380ad1a0502be057814f0d4d02be03982c7049601a401e8073015e2eec0a48073177607d43128623219606ec069807b2352352a057c09d0496473464e803d015e052401e809d0c4a473464e80af03ea01a40448623219606ec069807b03a605c48d48c9883a701a422580c3056e107c3254171807a432c0c2809d239a32740578171038e017c04281d301a20e2c86641d380d200f40fa86250c46432c0dd80d300f602748d48cfc82e3021404e91cd193a18941d5803d19b230a461a838b03a6089c226920902e230fa0e9d1cd00c6220461f817117ad02be66c8073174e44c45c88b99038e0e2c0398cd91722017c042861d219606140e9869f0eb219cc057844b0a122f0a125c07304960b1e5d781551a45092e039824b177605546a4424b807a027466c85db0b9e0cac31283ab149e058c217817e844f33646148c35038203441c580af0cda1dd434c81d3030a432a0fbc0e90249027604e8069007a33642ed85cf03ee0c948ad919883ef027415481f7007a01a40aa81831aa907de04e82a900d200f40398bc30307022421f409d807a022430e861f030600a404e81658c3e46ca04ec03d013a33642ed85cf065601cc0fb861d0c3e02240c18015003a00a486580e121da058c0bf8cd90b8e175c2e7816503ae01ec0ee82270496401c804841f0a9e15ac6738223015a46d46578d5117e6448c13589fe8497187430f8089030600740b1817f055a) (ReplayFast.packedGroup 6 0x1c0c368510d9c1e203c87ec35f010e022c168828aa1e30b6c1794e0f9c1e1f52723c087011213ec08d81b89c7f0d840438089222d38b608381b89c2b16644364e0f9cee021c0458089221a383c87887991c5a380487e8f290fd2059c0488e149c5b1e641ce8e4702ce1fa427990fd02a638b471f50f18666201c12490f0a2071fd42ba87fc9a3334643104e0d810e02247068e1aa1e3212c749c5f31c23167c6304e0f9cee383c7084e478172009411d808b01123a947688ed705fa1f3a707d10d1c1d38fe043808b1d26391c0c587989c1f0e7405c802504761e643e791191c1d38a680d91609c1f021c04580911c7e383c17e8e469c2f1da483f91609c2344343cc8e17074244347088e2921fa3a1679487e89c2309940098025043a384273cc2130fe9385e8868e1721e138a6700824901720e1c8818e1a9c03022c73c8e010312062c7424e019cf2021c0458e01030e38a2878c08d011218b42e590f109da1e643f480870112059c5e88c03031a313270bc0b9011a0e1c01e4e11810e022c04481670122384470b82671c2944661248800a22f13e40f181b6a21b021c04481dd032e041c8b886d522194446217858aa21b167c310510988f2123a7b0c48f08f220ea794c08d011213cc73a4eab849210bc7b08eab05fa3ca2767c42f0b213b362478ebf85e63a8e36a87189c23021c04580891c223b341348ece9ceb11fc2764e1383ba06da706ce1305fa39d4751818d1c1939de011812c9c27021c0448ebf1cee06347095107982a0a32760c6eb0e06151a73cc0870116022470a8ec1031a39e2882c72f0b19440e1b9884a9d8b0dcc41d4c23889a308a74ac28d1d13004c012822298cb31942c64e1b810e0224702ce051c350c062f983009c5b021c045833b1c92062c74a4e059c0a3a240c58e2c9c37386c7625101810e02247618e19031a39ea180c3010c1e194c3b950fd8046004c09050fb8b32212a87ac2dd20b143c601180130bd20482876c1dd075143ae0ef81b6a1d31d043c650e799321b0273eccf70919386e73e818d1c3538160c381891c0938ce0c58e32a1c70abc100823ca1bb150c4dc50c58552431286dc9c707a626c2868d07f0dda09cc17b509f8b32168c84f50cf8b3209243bc86df0679433610382090bc54326399850ea18b07e411e50c3a1be0d8c83750bf819603446b650bd869a05ea85dc5f50c6542e607080c2a16f0a9c12e50b5854e09dc0fd825aa15f14a42a550a1a062030c044902691230f5c1e88890a12b46547f25093a2e6133a335c269012619ac8dd41c3838603b40b6504585560b5a820c51b08e540c604582b1018540be15a823aa05713d40dc41018202425a814c63b0cb1406613481f32375405e02b802ea02b07c413591baa02714ec808c6050bc5402e228855907f5402606080b7047a005c03d500381f604b261ac091089230d40c94ff78b1a0d9c122834e9feb16dc3184feba0921bca7f3c37705ca0d3a6b1c3731fca3fac31a4d5d974a0eba6aac4c30c35313e1b38c4e9aa307242874d4f88ee123a6a2c4771a89352e8b18d498a1e1cdc3c74d45a2c6123c6a0c7130f1934f627b862c9a7313dc2504d358c06185a697c0f502f534ae34787329a53177481c4d2786ce0ea2691c7251969347e15883849a3b11fc2504d1b896a33ca68cc69703251d4639f87509a2333dc24a43f38bca3ffa1f4c3e900320fca685c0511a130eec1f54d03a09e33fe2e8855099fb0b6c36a82f099ef1c5c37d4cf5821a1252679c4f308fe128a61fc595187d1cf6388873d0a8e33c62de848c99df11fc2534ceb86d60d02670c5990b1f1de437f858e99b70f842544cd585b60db41804cd38dd61cbc2c84ccd8bba154481c8057077a0faa664cca1091d3316040808318d1330e0f183a8997f0d9c1a84cbd89ea32a265dc6950df532d6399850c995f0f342504ca982ee13a2653c3e12071328638b8c9d8ee2183a64cc713091d324e1588382991b1da43074c898a7214dc0174c8588fe139a641c2cb249d31fe1ad862c98ef046c2514c75821a064a1a1c77905ba1b7c1a14c738e161ca2634c2dd0685319637f8778987f02140418c3e98c346543074c5d810201fc629c1cf0321313e0e483a8988f1dac3074c4188ae11c40614c3f8a52164261ec47909a530e6158834d070d30d63858692889f021422786f89867005410e4c2f877210648114c2980a241ba612c05304452eee0718bba98470edc20886868803038c20046638076017c0648c1903ee19ec3314c19831a024a60ac5e7044500e601c80cf082601c2607c4f903751a1e1fd868700e13016278817d002a41ba600c0fb02f52fee27086708ccb024c33281d497ef071c17e812497e705ec863810309cd2fbe028912a97d3115c2834be7850618b25f1c4fb0c590f161e283c30bc52f760d6906e97b70efc1f54bd7855603841cf82d697a711e4266422d83de47a4611822c979f0e843164bab87060e141ae8baa97970ab416b4bc780ce030a5e1c2d7177f03042394bbb8a3607aa5dbc01120dd2ece026906e9743035c0278ba0975f0cec0e2816c97570b948134ba786c60a325d2c2ab087d2e86140912a973b03cc0964b9980ae0faa34dc067044d1996332869a972b1c2c2214b91863a0c5c2f14b8d857240525b9c461080d2c6616e833c95971bac38584469587))))) (q (q (q (ReplayFast.packedGroup 6 0x19b430283348743019428d8da5177a02f4059881507420b5c6e6481580d201946dd806b1be2032403f80671b1a06fc05e801f052a2054134825d1b89205602d881521613f3e0328bbd0c593f360598011218618b27c5c37f1bb537360328dcc9e9f02fc87c43a180ca3d3c80683a11b993d3e0328ea108cd3d0e01080110bd2179c1f74ec98042004424f83ea9d3b35a46c080651d3a145c0a68dd49d7348942044ea1817e01a40328021247a026e04d8566902b0fdc40a489d82ee0b941a8489191220f4c44e4e9d9ad2360474e840f00d6145c7504e9d9ad2360428b8e9c9d4305347c84e9d881612dc74d814d1f153a6e010801107d5387e83f90f09b231da438884949b0336040358e9d017e3a6c6c2c5170a0d360620580bf016636042088e9f1d42145c2394d838042004425b83ea9b0301946c18d911b02054c6c24d9180ca361c03381c91aff056428b8d689adb14d42a84571a0fe0bda2b6c5710ba215b26b5cf8f08223e7a6b4c40b224d2ede0598bb69a6b139c0be4a6194c23b240c58e3094c306340c38e1e919f179c31648b38bda18c2456c36b2105228605f80210871223605e839507092226366876890ff1a1c6c08d69031235fa343c6871ada062c6c84687831a061c6b5400d8e224322001c00d00061a1a439c1c902ad20f61ae883c90c711dc83b485186be0b441d748478c060cbc30b461385b6298211ac2350c251f2e88b82f08d5b47b416146138d5a0ccc30980691e92019c75c86ad017a0cc43e582fd070a3eca3f8c0651bf91ab63098f9d046b02fc2834129846a1ab409447a580ce01946c782fd1bc11cd63988f4d1e8615647a747318e623f342ad8fce8e6315742b18fda8c27131425e87310c261cd2398c4bd098a34d441b87310fe2211a398c8371a6a02fc28384c5017a450c3d283851efe214443185fd07f21cc2431c36d10e521461b6887e8f4b02fc2839143097a131430b85eb0c0245047bf87310f4a0fe446788a106e6218c28683590e660ea438881dd1a9e04343dc47a5817e141c7bf84bd098a2224446837310a214341ac873307521c440ee8d4f021a1e92398c0bf0a0e01a445688b30a1a1cc47f486310ac615647a6514186ce45148a383f9228222b28a3d141119d45168a0888ca28701ac7c851418bd641aa89fc36d20ca44f61c6913b8dee1e4241ec4f502ee06d241ac62d09f60faa418c4f50c591fe675191708fe320bc41e8835226a20c23f2c06b00d244e239ac06b00d21fac3f287db0fbe11dc28687330e6a1c4438f903520ee0f543fc87f1227314d42b7513588ee41dc286871b0e61449e05f80b308e5441e3149106800b0014117512584c60974891c2e522430d6c1a8511f83de0a8c11746bb89f61282345c0190042009c0168fe3094919ae05b80b50b6119a61dd923a89c3138484b400b840608ea000c33b04d219a40b68001001619aa334c68b21de1aec33487610006024a335c2930cd5442607f812ca203034c03d50fb834234ba86bc45f079210e2868c6eb0e5e162a7f3c72f0e513e0e1ac8fe69ec3187c1ac862c9eaf167c221491b923610a276fc48107d93b362dc85bb1d993b1629a90388e871c343a14d098aa240e402b8d089d0f167c04884498dd61c2c2244e1587ba0f94017482b86da0e3a407c4b719e5028602880a08f7f43f4136479d820e0bd230cc6c120920bc2280c4bd0c3109b6136850110e220ac4078e1521291406136879b0a02185c05d80b90c0220cc281886510da16c42d18fa28a03130c3cd861a84db1e6c3ce850104da1efc2618619104602ec05c8601103a16c41c385a306e63e0a3dfc79b1c7e02e40458e870f7e09241c383731ead3a1e3cd80bb01123a1c26481670a123b7a743c79b1d0e4344124808d01123d844634e879d8a13c404680891d0d434605c808b070e3d5a722c5fd0a5e3fe2280c50104db09b44034e1384de3912707c08d011213d427548378c02185a280c79d0f3602ec05c88370a020e1c1b98f7e90830edc86b483b804a08ea41bc79b0c2e20ce05d808d0112174c405c50709dd1e763cd880b1c262104707883b1e5220cc41b90fb0df61c5c043808908ee417c0e4848f020e065c3ce81872201383e043808921a21e741b08e0f2211443667b8d4ea21320cc23c8ffd109543460b3880b21f620dc7fd91c09c2709b4426879b21a238fc3ce81671c26202a868c79b011a022441d8f6189e23a1e27685d31cf7130c30c4e13810e02240488e189c07079c1d748138b861c5c246426d9026380c1364273885e3f72136c79b1c2617cc043808b0c1e1da483f86ed22c209cc1368e449c27021c04490fb0f3a0d8470988330df61c5c0ee81b7032e13d40838f609c270d8404380891c1f13ec7094e039026380c70790fb10661de479487231076059c8e088369c1f3a4c4094e0390261e6c707871709160614043802300260434090848f0b72183c70190d10ed1383e3b886fb1fca43ea409c80b0be6204a40cce871cf6062470148138c1e1da488d86ec8f370ccc4038e0f221a43f440591090f360b8c2f9911f10263ca440c8167223618843749156a23f1e6c08682f30daa1dcc3075109901617cc1b08e471026183c3b4871103ba021c04481b7032e13d408391091031446e2cb88229c1b088c1464e019c02386c19d8e0ca233021c045828aa22f) (ReplayFast.packedGroup 6 0x18c26b5c2a9048135a6014801504451a261a8835706b61a22648c3a503d5312e2ef856e973b2e740b0400581b2027a001c00300092ffe029812097ef0f5c8574bb7976e38cc7654a3f89ee128a486c6050a6a15a2483d02704ee1d4a450c10d1a891a1e019868689c3040c270489181a6243242ec90707ae240a3d4c47f09d11e962f183bf0f2b14f401746b78bda28fc318469d870e0e1434cc359204d1a1610086848d0f031c42e44e388ba138c282464591ce084c47c43f789f23ffa18fc56d0ad20c7c0964283855208f2049c59b0a8d016e35b8d6900b6024c14184110a2e019c75e428380ce019402d85171b1d08be23c848c83b3421c318405b8d6e360c02d41b3849a08ba059c4e302f9016e450805a80e71474316405b81261adc6258699050606cc0a9807301d201a4032805b0d0e1a7422683b7016636d46d18dcb1bb20a540df80d117fd02ce074806900ca016c02080b31b36367c6d08295038e2fdc17e86450cfa42fc31d8df703de36748e88d9881670104074806900ca016c0df80b31b9236c45fb82fd054219f4322863b1bee03240f78dbf1ae247446d540b3837e03a420580bf016601a4032805b01a21e546d9838b052e0fdc8f581d88f2b03440df80e9017e016c14a86451b0a1e9234ec0651bd210346fd468783661adc62580730166004434e90c302a6102c05f80b300ca11cc28b84b71bda18ac00e8011003e22443438dbb068a139c0bd85dd06c61e4e10e85528d0f041c0328687032e0f443d4469d83661adc625840b017e02cc239869d0a3a12dc31680650bce22445d846f98bd21794263469d817a452401e4699817e019401080850d3248f42b346998d32102c05f80b300ca11cc25b8e5f0f260f445d8469980fe01946ba840d1af90fde34e869921fe1be41fb81268507312c35b81b3012601cc20580bf016632440328d7f02a63a843168ea100ca35fc6b58065003a0d8c141835b02f61a1c3ca4d7f978a10345d84c918a3a11ca625c0930822103c35b840b017e02cc23980210022145c25b83eb1f812f9e388848c8fbf1f7c08687948d6f01cc083806700ca1adc0ac4bb7831a061c71146b79ad2146c35b809308223f5a4fec5d3209d1ade039810700ce01940ac840b017e02cc23980650a3637f2352c5ab0c5919e60eb862c8cb71a9410b41b39afe102c05f80b3241a06ca1e7cfa31f32161c7ae41b380ca01cc083806702b9024e0d98093081602fc059920c8367024c20580bf016601ac8208fc682230f547dd4099882634b2049cdf300e601ac5db8ef301323bc404980b3002241bc0358c9100ca158420580bf17ce13e4239409380d6019c75380e900d23bb401a840b00b600840088e3100fe031c0d9865b0cce024c13289fd1dd647a40f786590c7619e41e781111df2122c1f5465b80d638c406380350cb506ce0358e31018e019c75380691dda00d40c28a6103663bdc0e391dc836700740bd8337017a02cc035839b217a3bbc8ed806900d63bb40f9829b018e46ec32d86b6813301cc0358067176e3a9c07480691dda37cc00e81b3052a195c359867b17ee3bdc7288185013238c453090bd02f63bbc19b9018813301cc6f98bb700d639440c280691dda06cc32f86c9052a033c059801118960262728c06b00ce3a9c07480691dda06cc32c8679006a102c088848b1d360f4477c4c9d86d61e1a390c5f1095a1c8464e4d7f80e6041c033806502ad2ede5db81bf00ce01ac75a807300ca041c6bf4bb7881602fc05984731ca22eda72fc51d1f9939466f98073019a00d432d869c93fb00444fe4d6b817a02cc5e782d6976f142c6f98073019a02f4059806b003a07540ec8185031a0e245db8a6102f635ac1ad83451cbe0e2c16b8e509ad7061400e806b00e62edc530817d09e206340358bed1ad52ede0c28bb69bef020c0f9863a9be737dc032806b176a15840398107081602fc01080111be6147425b83eb1f9a379c6bb8439088237ba6f9cdf300ca019c0ac4df380ca01ac28d8df29d3b17742534df780d6019405f8dcd8a0e37ca448c40b11212f9e05e80b3179e2f9c16b4d838816360c6b44dbb803a425c6d2c35d02f9365636a82f69b03183484082f29ad701942b0862c911b18b41d18522902b3eec2098fc88fe334ec1d0c40f08223efa039c40b1b0235a474e83a10fe2103c6b5888d0816103c6b58da5082201cc3168dbb00d2007c40a8f251e063d2c01b80cd00de195c87285b31fb2158c88f4d6b9d9214547de488d9b0235a474e83a10fe236546dd841100d601a40338d6b1e063d2c75d8f75019a06fc3a6829521820be44468fb49b8b0a6c80a4dbb8a3605147ce4d958816103c6ca8da59e8634c26cac0730c591fc66c08d691d3a0e843f8807300d601a403385150a363e3c7598f411dfa34ec06681bf1f9218b46ca8f71052a1d3486082f91f560e5446185b49b2b01ac00f88151e4600dc03580691e8201bc32b90e50b663f2c6c6c55b223d35e614d9112902b09fc3a547f180d63f1a1d0cd691d3a1fc403380650a36057c6b48d811d3a0e843f847b984de42c21d0c0bf0a2a3d3c0328021177a3f346bc83a11bd610e42208df6874301947a7851508162ef47e68d79004200441f68dff1e9e14547e7851b00ca36940348dbb177a01ac6f8855d074240941ad836321f636540c487b90fca)) (q (ReplayFast.packedGroup 6 0x3bcc2c7819511fa3bcc1ad918f15422c34570c10d210d2a860e78ae1021a410455082e506aa058c6954ae186b62b820cac35b0b1e3bcc8c7819522d1464605a80c1059610e4145801920dd463e1689183850e21a41455169a24e23fa0cac58f032a449c2cb810d0df61c5c6a78aeea0830db48204c53839e165c82f43918d2e1bdc0e7835b06aa0d3c0b1836718a60e4404782bd051544062c78ef3085645a48808b79230625428c6c10d1a21461e2e08492a2030d6c2cb912722022dea8b4c58f1de60d6c8b49187170e460c4ae5187a30e46268b68956a30f2b848c18b04a2d3163c779835b0856449c2cb9169220225628b4c59706b606548808b06832b165c1ad81cf0c42043437b8697031e06540b1808f06a60a2c1b39168a2031bec37583d70e1a1c0c223910118dd449e2cb8e2295c32b8415e8cf7224d45ce2f69124a2d30af41c8515f97ee111c880c20d011e0a3267bc20d050d163e2c78259220233dc13b855107924322843c5ed210d2b860868ecd15c1449e0868ecd1f9944960e791890c1d4406880802b2191440629a85512072086c816c3bb203e10e26d1c4f118fd2b860e791008b1f096412b835b0c3e163c1688da30856457c892858f05a240b45a585ed0b362b8431086ed0daa1da48938a7905b618342a182f0a05b09142158e9a9b47281426e902d1b4633da8afd12508562d02892c58f05a23bcc8928b4312ae04348938a9921e21b4c38b8d4f16bd368e8b28da2a24b0d6c2c782592249449e1ad90d6a24b165c168842b0df61c3422984450872023c89350d786ee3f6e19683a69b4718046d18fdaa193114c21c4da388be435c11d921899ef16d4229866e96830f5c570c59b0ef5250e72884928b1f09148b28ef306b6187c215894315c2163c74d893d165e166c2fb8c611696281427882971679163e5a18b2b193217dc2cb8b4119a6163c29285a11f9e31845a2494384b2095c779835b0c3e10ac67b8a0509e213744a14c998b2e368a4a1c24512863a6c8c191731289250e4a18b0516be2de44ab8477039e457c864494392862bac4968597021a44324a1c245193245644a1878b0bee18d46358367224a244a64cc10d0b2e326267bc2451de610ac67b8e9b22d2460e08683d70b3634428b4c95d128a17c48b44cf79de633266648cf7021a25644a1917f8b2e368267bd17f19ee2d82664cb8716be33244ab4cf79a9e165c67b517f9d9a45e62cb8c60a2ef0f5c81a517388ee45be1eb859b1cf945b62f691698b363182809c61f05ca404a8b3c5971bed45961e0845b0871457e388848f091a04348ac83d712ad45662cb86ec9de713d40bb8ef2a2ab0b6c23d8ff8a2a30db453b514d8bce31fa706c011003e38328a4c33502ad451e80e8548a28b0b6c44450d18a52165486851438af227aa7e6cfcd0c1d45062f48c7f8c3e31fa89bc5f7223940ee287903b0c15082e04684a109460eec10547518ea231ba623c3bb226d1b8e37185ed188d44de25e84a09127016c44951279ee20a3a88dc0290056098c060923aa227037c03d5101a33e183a87dc5c105e143e62fc836d0c6508161028b18a0a7414c61e4dc98ef2334c3918dc8a1870f241dd9038a18308240fd8550923f0b6c48f90f0a17f417431950b9879a40e2857c0fb02f9421e30790818ed241fc3888e5ea0af3a8c2475051841a0f342a950418c9e43c264cccd319321b02816c377224940661b38632993316f464c50158a6a3f3a75aceb5091d3f6e423823b0ad93f3e30085689f9b15c43b44fcb839e25727d1c10d1f453f0623c8c3d20a212327dfcb1316923a845984fbb80ae088a7d1c1cf21e23fac1c94ae195ca3a6c5704cc988ee33227b8c01904453d3e2e2862c973b2e740af4f43859e0a3a7a0d03b0c2131a6634820522c1164e29785a30b253c8e0868d4e9dfb0f5481a4ef98e2e1dc4308400d801a353a77bc0bd005d33260868cc89de713a42e5861d18fd33262f88cc89de3086c2a94eef8d8241248784eed865a0c82775c36b226d3b2e3b4860a9d931c443a7848d0b7a1642212c15b084a055a75ec10d092a3ad675182f6831f073c0c74d2b821a34aa759c2b30b6934ae0e785131a56063a753c201055e098a750c5a320ad3a6e2ca8e329cbf123c728c5c105e538ce2948cd29c63043468c4e238bda31826fbd1950c2136862f88c609b3b073c6ce4d83866a34326b1c4771c890a5e0e7905e80030a5c0004c918bf2358a332c0c90cc930d62cf8c348d13177c3444c1981c232425fbc59517ed20560308df687430e8440a4c05855642e23b0c4f9180900ee01d8c1889ab11ec26a475d853a1d823adc0d10eb90a7e14f875a8eb300cc3ac4c7989e6360a637c595215d31ae1b6906498b703648614bdd81aa2f720fbc05f03ed1d2606b874898af020430e808518de40b4635808318b6473462b921d18f2175c2e78da0817f019430e80bf0a120bea6fdc59f2235011602291008ce70abc3394db59b6a37cc8954ca9a26610e401683c7195209826f9c017003237a612e80c10871372e2b180029b9316f42694dbf82ee36ee27485e1204d36d605a80b704ba36ae01684389b4714bc6694da18ac615cc3fd4d9f8236129a6cec6210d2e06426cdc085116e3f744624d99842609d26c1c1770f5135fe0fc823a9afb1bac38584449aeb0b941914d718bee) (q (ReplayFast.packedGroup 6 0x141a8fbc35106a6022c8f751f58112022c1a951f3946e470451751ef85d60bb401751ed8112021c0dc40d383b606ec069815885430a8411651eb8ef21c8c7f751e9877610e28f3c42f0b213d5e2f3861f05d614e42f147778eee3d5a105c4fb041542ee29785a31fee42ea8f2c5970b3e291a7f2c2451fc9478e27d91e186ba179c30f862ca3bf167c51a51cb8b3e28628e2c42f22d146ee16c82f0a313058c1a851738ba6125c8274a41a07229042aa513d8ade15ac2319022a25f43e41b6913c9fe70d9c65745918ef21c8c375872f09a213340b185bd0b72164488e824523953c66106912e83ff07fc10e4caf8c060b941ae8cae841712f41054e2d8d821bac82481d305ea09d40478e2c9b3b041c0e481b4995f0d3c34291de8d9b46147f987690b7e1b320c7c18f02d52c1e2cd86fa8417046c254418f832a13cc0c7847f041613a20c7c195160e063c63cc4bd086b0ccc30d418f832a17a42798b0718fe31e421a842b1b3a13cc23f84e902c63acc8e2818f12ae24241098cfd122e087c1988f18831f1b04824873f031e13cc23f8b0522e6286410982f50b7e152c25e8cae831f1bec34a818f22e7041c25e8cf2960f06548dd8435032a31e45839173170e25745868b810b360a5a8b9cc79231247848b9916d160947868b68b78a38b25448e28a3a988f16748ec443582d6065423f84f3086a311c86451df866235d28eec36d22c5476e546836d15f147661098cfca22f084c4ba457384ba17542b991170d0a0ad41a9425da04e0d44158825c886b10d40b551d78af6267a8e9c21312d546fe2e091be99a70d4c1228cd2a39b058c8e5c36706a5470e16d86c1237f412439f82f52386152a21ac435032a46ee2f484f31ec1256608390f0886b065427989590869367663f8ff0960f46ec7f84959a2823fc221ac9590b2a065463c91bf08fe13cc89384351216084c360873f18de0f341e984a1097624da21ac19508fe13cc4ac85290b2a46fc893842b160e286c0488213086a0f341e984a109762b72583c19508fe13cc274820b12b214a42ca91bf224e10ac6298a3d0426024421a83cd07a6128425d8b1e92b3065463c91bf08fe13cc274912714861664583895902c6082c5bd80911b3933c66788c6ea38b1bec04886950e1a47128e3c21312d9082e2298439005a008400c84b704154716223819323870f3408384a6a37f06548ddc4f3228146d625d84a28f4b18143d251b3839e20aa65fd08302c632fa8d7c36d200146ae2f2861f05ca180c2f151a98baa15ba8d1cfdd1661467617283568c270db4309519b88f62cc28ccc47716a946561098962a28b069c1465117847615ca7f0c6d51fc143462d185f50c61323616d875f191941060e79040a0af166c3764fe582c60d4a0cac19502d53afe2e285c90ad1397e75f84949be70b947c183770c060cbc34283229b7f005c3574dbb86da44726bec2db0bfa191a678d11705ed29062ef8752925b1494106855091e311dc82b90f090bb45147f247438c3e434225fc5e51ec110d622387430a950f1e25f904e832b36ec6df83c711e206541e38435144a0244215859f1af910d61e381950856165c21a8966878f36ec6df819514820f1c484885d1fe2255a42ec59f04260f5c26dc6fb0d821c5c39f8cf10a950f1e0ca8ff1032a36ec6df8a41224e165c8b2861f08562174375872f078e3e0c1ac8e5f12b237cc2f28a0512aa136c26e8601204e0d4c2ef8379001615ba1e3c5970dd61cbc376878b22ca10ac72f892d12b237cc2f2845312aa10e430083c70792404c2b489132327168487c485d8b2e10ac42e877a8f971f2c5fb51918426463e16d82f09cbf0f5c2cb86fb0d823a6c386873f088e09ac5fb4dbf89ea0d746df4a41832a3fc40ca8e5f1d660434215843514812b2e1eb8aca94833acc52083d70df61c5c2498477145936566ca8620a2d31bac3978df2a2bf08346b64e5f821a165c37d87170c421b5472f510184260bda7f8d0c90b1f00b400c858e9be714bc2d1858a99530244223479381ca0b5a21ac0911af9081e3c98df31b6a1a140468ca906ba05dc0db80c1086a407c27481b92096081c2e9812f028a07747f850d186ba05dc27485cb0c593fc6193838499fb33f43104ef386b20b941bb83509d67166c2cf8a409c1b084c5fb4de983ce148a6ddc19508a610e40168da384ba0a9c7594d2b8426167c0488ff104e91e4e014802b1bd1163e1e483bb0f2506561ad861f1de6163c0ca8a0509ba0d4c81382e52322463c1c24391839e1f120cac19506b63bcc2c7918f1a562d2c49e8ae50bda3184307859b0ee62d0c1c885e71b462cf2695cef3032a34ac893893e9a573bcc0ca835b0b1e463c8b2842b224e2b9c2cb862107222cfc6d185c50b92179c5a290d10b42168c2b48b4899ef1da450343918daa1bdc1ad81cf07220e4c16c82bd19ee0bc25a0c2bd050d2a862cb8620832b3bcc0ca8aa1168225744a88da30bce46225a0c42b1a56368c2f3810d210e2d045c34d2b95c22e02550c1951de6163c2158aa106b634ac6d185e70b2e1bec375870d0e06388c4ac83d722bd34ae893895295430d6c2c7808d154213c46d18dbb0bce058c2cb8e31011e0a2c706845319052a860ca835b1de6163c8c7842b2202043457085970c421bac36a872f05e60bdc2df820d0b1635b42d18b7e832b) (ReplayFast.packedGroup 6 0x97400b835106ce081c57a82090d821c4c27a8881020e0f5c6a4d11d0b72124a57ac59d0b2a291a104c207169614a457a835d04122cec2c884cb16610826103835d02ee0822657c21323f10826513821316962bd4376877919fa1e2c37f8a7b05ca409c12e90bb048a1a141048b4923c218148b54c8d8b3a084c9054c738aea27925fbc5f319192bd62ce85951449170e2ff82db0b852a76639844294ef17dc23d90930c6928a61b68a84840f081c4ff835d145232bc53b8b6f16be3acc6a44a7793fe081c6f98a29195e48342cb835d244e28c42cc8bf6945327fc1038caf153a28a47598a291be60d74376878b15ea29da6a4cdf30dda1e2c53b83670ef21c8c8e091cd02c6022c82582a706660e9a514c35d0b2a479c2ca86eb0e0635245148e0d164d35264e183d724012a7627d8a9c995f081c2f28ff697ef447457ac36714252bce6a48634953b42342e991e294ef458c8328a8094270ccc8764a119fea1632103c20713fe28448d1835d142629dc1ae86ed23ce1e2c5af8c6b243a458a53bcb4f0bee44741b3836d195e2a1a509cb0523ce2bca508c9ff1422468c1ae8a7723ce1bb43c58c6b13ae1de439186ed0f160d742fb9163239a3f748e0863106ce1a1426581630b4232bc292852706a22a742ea856a89971de439186ed0f1617dc8b191c11426132a56ac60120f129de1ae8a7723ce286253bc35d23ce1bb4310877915da1e2c36a87230426458c8e0836702c646ec1a84a1386ce058c16c8350942327fc8d182071422284c51485f7223a0d9c1b68caf13f5284e8d186ed0f1631ac5098b531fe62a2a509d1a30dd61c0c376878b1c1a284c105c4fb041645cc8f14a13964e3fcc53b4a1195ee284c57482130a5217dc37686eb223a1e2c381870b06ce43445fb8caf15ea2b7c50886a715a9487e1a7902706ce058c88e85b9099d47368e091cd22c53fce7f991629fcb1bb47f2878b1fe93f9637687790f161c8c37f8637241216341b38fe4a43b0d9c6578a988a970f342a552118bee1e0a906c5f70bf229fa716c2131c5947e6635905da0ba463a8f1c11b097a128a50bc5a3142d4786294858c840f13d40bb835d197a174c2f0825d204e005c3428881040e141c52080b7066244ac193812f036d081e27a8177040e13aa65ec4f502ee32f48fc84ec965744dc59551058dd614a488251c39fd60bca73acfe70b152b66109861894230f4c2218c6f0856084c5088a1309f605dc73a4ad595b22b545078a5b09ea11fc10991c2a3bf084c8a851cb8e361de28d1c5971d65462e1e28170a2a340745fb50a5856e002a84fd03900ae08727fbc4f51ec13d5e2f8918a96eb11748994b338e46133a510d061206927fe8f1835d16ea28844ff81771ac6349c5994d638baa423a594c3d1244527fe8f18b7514422ca47ab8ff706ba187c6b189fe9fef0d747fb816313fd3fde7fb921716721de439192249fef3fdc90a859f143e48241e887270e2608ba828c72324113fde8ef87809ac7211c8018a05034606746b14f5796523a862cb87809ac71314199815a9a4f131421a4a2196ea0d7430f8a2116a313d45024b339d4209743a98017005a0fac2a94a899c2a40e2510cb7523c62884300866d1d8a35b42628057199a3d5c10e4a2186ba2dd459991e320f6165c376878b23ce288454482db16a22bd46b18ae896a30db487c91630b462d42544d0d11511347e2a8903916d3015c59bd0a507d528865108b3715be454484f4b3396ea478c1ae907b1a3e1bb437d8b330f161cac0b18b6924122bdc54591dd16a5347e8ef92172396487423c82db0bf231ac3c5907f0ebe24b48c74b6995ca31ac53c4a41a04e347c1a849ff9d4229042a8805713fd2ca69038b2906ba2cce750920d0aa20b64106861896532dd48f1835d0c3e058c0bb90511be6481c7fb8b2902c61bb43c58b33150a17e41998089140a2da40ce8d270c652da62d085a30b6a2da416685350d023f3a594c6fb0e562ca2828c17702c62dd48f192070df61cac8288b2920f61bb43c58b3315e231ac5424b338df61cac9084b2996663fbc23d8b28a0a3481c7fbc6fb0e562cf49048b6a96eb2dd427a91e09c8b117421c4d2387a240d25bacd2323ca41448f18b3b146e2ddc1ae8ff7151a466416d8e7d1c8a0f347628b749fef1de437f861f05ca3fdc5ba901108ea487c73e5051a0a2479437d872b17a61bec39b850d170141468f191e50df61cac5a5842f2345348e6919050a45307ec85b5051a3be388a691d2292456348c8288e229a470d74172920d02c6348c9044ff7a13e168c2978ff6a457481c7115229a3c6485c4e59227885e0d742c85225a3822cba911d061045d1c5623c842f07a21234221870b0e29486e2f9921aa4430f342aa521f879a3b12828c5ed20a248762cf85971401414623c82db0c1e1da483f87110ebe0bc4117852520a1486e650822ea1df05b48778642a43340f430752178b3e165c51252159ff648225e9c42f17a522060da88810371484623c8feea41f005c01683eaa41b3a843a98550a023179c29a9010a417188436a82f10b7631828efc59723bd482623c84cea40f165c2cf8a3aa40b27242bc89b0a4070b6c2f982fe9d43177c29c825c96ff2c7c5c08b5d1d422dfa7dfc4c71f7e2d2a900c4771cf947fe044801b23ed47f68f7834ea3f7408c2b651f988ba)))) (q (q (ReplayFast.packedGroup 6 0xba918c61f0bce0d745ab8206947317dc51c522f8b3e388a913c323243b05041954feb856a08f2781c2b90b613c0619583348e9b3c0c6ff8f751d761d347a54cd5955e15e45514b0b8bf233522b0d227009e158486f4aa986d60e3a31ecfeb22c118567808fb307163dca2b0c8351d8a01142f3826506c62aa490e84f916ae175c30e8553087a09f41408b0b0ace00f420484670c2a0e0431e8293080a161c17c83750ac207cc14f86a904a1487604a8835243a1552916d01f08e537c62068df0a44f20d42aa522389ea121c0ba9223244b3914276519987b24662911c4f51d6613a421c8175203d2ac61ec919916752aa629b883520712a9664691850e2b1da483f9161154a2a8c55487151561327664e8964a43f187c19a82e5098e0efc1898158a43b0a04568520d8c3e0cd417283bf061a0d3a904cd0b010e179c04a8281050a16d405f803d171a0bea900c249040947ce30291e796f6178a8b5c473018211542b6890d04754236846916a94930dac5244977931a25dc4bc51e188fe3aca8efcae706d62aea64ecc9d12e946262638160993b15e44b84a09941207625bdc2e7231102f603480bd16f52c2e585862c906b20d450bc05121bd282650b8c9d1412168c5054a17942e28628e6c335237f04ac0ac4835906a466e22991e8a3130ba4017505b88ae11ca41ac835050202541b185e720b62b424c6c36d06e626323edc05b0fb545d615b823ca0b72d5c2da8b0ba0b600f2568c47308b216d231bc6310c6e17d4568836b161507662f681d8a2d72acc1b98a6aa2ab0fac29b855086830dac31a91ad068120d60288834a1df2b4c2d18ad0969b1234117847716991c562cb8714906b0d8c2f385510bae14dc41a50ed832e05640959096a0ef11ec83b50a189f63f8c0178117094532366468b009b23183c6c89204a127374c3438e5a949b0dac5265083a1f2420c319433d86d60cf252ecaa506e62972846c36d21070dac52c4a9595762b1c5648b29156d2a365468a7b14ea2ca454a505d8db61e3207cc4f9140903de07b80f90bc516162f68584a09713ec251815303753fde0ed807a9feb076c0614ff3836e051c0dc4fe7a12e065a7f2cdff0eb239c2759c4f509cd08168b0836b0409383616e82db14a137ce70b91849b3b417487c4cbf9fd218da646caf915ce2ca456e4c6f87f23e425bdc06707060c825bcc095036d2d8624384e896af13e43164b33898e0562156c363034e030c156828a96570de40614ae980220084032806b07e210a2177c2ef09251b3610986cc95b305dc2764a398bea2d8a515c0b50709289623584712141273e23b89ce9447468c7114a1185560e12501c47908ee2ba24ffc4c3209d27e6261866c903f3a8c11746d18f1a43e22c8c6d521f5162659987788b0b17dc2fc8a828ae744ec31943c78c020f1a296c5f708f6424c31844cf8f1618ca216c71720690f6623c919a84133f9c7f7420787b227fc1048b79147216641038b7b1b422d5a104c9ff07b208245af89ff040e0f641048e0d170d08264ff842d0b2e0b9416c85e104120f6465e84cf0a5a17b4307847b0ed21d9c392874f0ebe3fa47ee85890b0a2842296d09514fd133e5188599212a2a1a216c20907b227fc1ae842d0996133c2cc8a2b146217b42c844cf885a132c10483d913fe0d746d091e7169d10b610483d913fe0d742168e230b32288c5158a3108ee17b465f442d93fe0f641ae817709ea0d441b3842d0b32288c5158d451b3a352a216c35d02ee0d441b38cbd08ea13d44ff83d90df62cac38b848f020e06d40e4905e841327fc1ec8207148616641ae82090bc232f48f38b7084130f6410389ff14861664104835d09962dc42678b6087b310b436883d905ca0b644ff8eb30c421b5417882131fc90f661ec84fb0da210b42f0820715ea15cc52343d9885a0b9410486d10bda061419b8a03191a28d4410881f144a280423c8bf70c1e14ac29687690ece1c443928fe9045e123c904908307b2042c0e290ee8da31b442ca842d05ca0b644fc859515b1280e6f9842c8da3081c2948595085a0b943688a03145e17fc6f99155146d1b4621685e104120b6410984fb05e21b443818c6f079a367a516c10720b11e5629d8794899f11ec37d91370e560d9c8c484ce895f45d4257459188f632fa216c591085a27fc5164fe5a12a2802716c59d0ae528b66468a2d1c1b3acc6d04cbf970a183a4fccda1212a27e25c2c7690ece1c947f48cbf099d16462ca85909537165471145919c4610b22b9c2130d82152e39f904905ee0bc408385bf0a96129a216c42d0992082427d820715ea0d7436087790e46487c122857302c647cc267821308ea16f48df45738dda1e2c1ae835106ce44dc31a8a2f0b7638b2216c57302ee10b22b9c209040e2bd41ae835109960d9c89b8b54899711fc65e442d840e2782104c20713fe0d741048a43168a2e1c2cc84cb0bc20b642ef82eb05ca2a6c2fc86ed0f1615cc5b884790b2210b47f24573953617e45c3835d02ee13d427690d10c622e142d091650ae5132e104820713fe2d145c38a430b320d74376878b1c1a2dc42c88fe50b0a132c5b04e0d86ba05dc1a8836722c62d82440c2db0bf21d02104c20715ea0d744408209148e28dc2948591099628ba104c20713ea081c57a91df041122064408df38bc232f2440c17706ba) (ReplayFast.packedGroup 6 0x373a018c03116d219540b783630062067461982190436083408c84f909ea1c542638cd5057a0b4c3178b61239a48b266ac28b193b2b2413147158e2a281a619c28d051e154c5cac2cb0a72098a0cec031033a2da629b9038833b195408c8335006213e41b18555043608642638bc305ca3c2c483862f0346067491a4a0382e61996089824e8063199450183cd02320cd427c84f50caa0d8c0b785ed006200b456f8bc3057a18bc263850316c243b40838d911fad199608c86550bce00c419a82e509f2188c1b183bf061a0d440d1819d2146487a018c655140613e427a836304ca05bc0c283eb0062086c14782bd098e281c3b986f715c6140c1c9838d038219947374ae3a07a281a552c48d045e11dc2cb8b529407046427c84f50caa0d8c0b78a070ed241fc5018ae3005a2b7c106916119aa2a92571c36307d6005c10d8adf851a0a3c165826294071d9c7f4811909ea0f3419a865506c60b9456f8a0315c643445724adf8ed21c442468b8515bd285608d81df096e148c0cb84e109451f963f28fe294130dac85f91608eef01ec0ac4655941235b4762877716d2285408c8a090a6a3b146b68b6907be015c10e81f90bce1ddc89e86050bd628dc106846b23f616840ec91e518662e5432a9082972b2c345598af904922e52619ce2914192e562178ce094131ddc08c85e7146e3c243bb8119141248bc64e4a098bce28dc7a88a08948f0b743264a378c3e0d745ab4a158236203a505c26707191dde724811918663b146b683cd041a466c3bb8be923c11dde1038a0b135e28dc3bb91e5148e1bac2178b949417081c2f68a151c22281c3b38fe9115a449c5054a15940e1da450a8f538b3e1bb2784c975135e3c244ce47778eee3c2616e8f088eef2b4c563842f0b3e1dda7a8c59f1bed3c4e2cf86c0942b1dc439b850d14293c461228b189e17022404590269e1326744fa836b219d38e671c8f1104d23c22709cf511c263c1a2ecc08d0bb1394e31285ab21363fca724cd0b186730cc5e14e3b9c763d4c729826b1e2538ee71d826704de392271dce3b04d23c2a326c36b067d0ce6233803d0c9a0ce284fc1b7028a06e284cc0b101720b5a5b0c1c9233e281a0bac17516c10a9e153825ea0d7141c2754fe78b1e10e2204c0c10811342e7628b691ad930ce08c88149813012c7fb4bc395a219ac2da4bbf80ae40e240ac0e517851d2e3358bca881302dc16b411982de046427c81e3081104660b7811909f60774204c5e706c20d26325862c82330d840b785e7081204647b0862d06920b4486c81dd07550d260ee8361036e06ec84c874a83fb177c0fe909e82330774204816f069204641b082d10516086440a4ac9816a2efa08cc4091592046410e802d0a720fac81c4b3f849231a2564c4f5069210240b78197212e207e0148c3286930d840b7820705a20a2c1d5834d032e044c0b7836105a20a2c1a483670812086410d90fd0c46179c3678893005e14dc66685e30bd641ac4f4474996aa10bc5b246cf8bda281c3b38fe9188a18ca204c36102de179c204862d03ba192e8dc81b68bb30eec017440983ba10222b0c43d0a6e0eec2a9440982de102427a85510aaa14dc81983eb00aa3f9a204c16f06c2095410342ed81d2049a12ac2d1051d05be2b085e702de3d840d6825510a248c212ac56106c205bc2f38f61035a069c12a82ed0736187c5ab8ac9040d0bb61a883ab0bbe0b4406b8bef0aa509560b785610bce3d840d38ef3035a06bc27d83610c3e2d5c02291d1204e2ccc176812c82df15841b080450bce095427d862d0bae1874204855300a205ac01e816f03c617640f1833909f60d841cd84670c9a207c84c86ce82df15842f3836104aa13ec316861d081205ac01e804502de0e740eb416f8ac2179c1b084fb0c5a00f42eb855300a205bc2ecc8510e9244aa0b7c5610bce0d8427d862d008a159c042803d0bae154c1ef83391ada0e241cd8467226219341328095050e207c5df824521c642646048375225205bc20282950c9642ca204c5610bce0d8412a84fb0c5a2cfc0f184090bb21d2468545d98ac2179c1b084fb0c5a175c2e785d9073643cc08d84a707be44f475cc5b508d63c0a685c04f10a244aa59fc5610bce0d8412a84fb0c5a01140eb840907360e74367804f21320874564c09515a110262f3836109f618b430e816b007909562b0836104aa10240d6855500a20fac0168a17103f0b44143881587561b0e158826288130d8402285e70c5a175c0eb85531a1600f41ce86c3081206d2326c64d1d711b0e819909a84ab15841b080450bce095427c8b570d86175c81c4255809e158412a83eb005a087404a82d115a11b0e9048a1684ab15841b080450bce09540d7862d03ae10260a685aa84ab15841b0804504aa06b4900809505a20eac5df8851065a0e1a162cb3f163e2db456483d1103e458212ad1d1009e0d841c485e70c5a18742a781d70812095402091a1043a0994168816b08ce00f42b3829321e60e741da8375036a44c484d82c501ce205436151a186c2468484cc0292131487691e803ca403013c86f4d9f9fc6367a51bca37158e48045bb4a8da43a0cd241acc8d06da2a322b0c8350ac248dc918464f8c9e0bc291bc097012a187c2f3835d16ae40e42aa85df0a6e14e413e835502e648b28e6c113239948d68df815900ce)) (q (ReplayFast.packedGroup 6 0x3cfc2ac8f469c5715742ad8fc49c3b38740c581871c5d387670e818d1d8d381e7158e0690af043442b4e8f95863a0e00c807a9d03382474181891d1d38ae74681891d01386671581871c313b0e0c58ec2a16b0dcc70241ff809207fa41dc83b01851b1e01b80708d3f1a7c3634311848208f41888202a13f0d840db5093899205f2001c55d0005420e20b91a6a0970edc22683faa07b00cc0384f3589ee12dc0b0815909460cb48844f1b802a3c6a19fc2e3067d3c6e01583ec88b7012481c8222855f0abc2ae8f1b0a863e9a157cf050a863cd2100c201055e08ea1e0c45b078205c2358c0e5083e01ea31fc55b223e1ac4377857c88fb0eec72242eda1fe18fc23e82eca0530adc120501389fe114c2734fff80ae44f477cc2370439123e23b8ef9091d3fde2ee84e909da0f247224ff3a1d218d25a8c61d16a13f1e7f184a09f7f0d7c8f8406780ce47dc07d802e9f2f158c2ad8f929f13166c5c34f4384ae081a021c3b50086190a784c05d24253bde045808705121f22753c08b055e030a74ec3990c591fae21380df0a2e416a3d4c4f30f5108d611a8ae30fd539ee2cd905e9c3f387c3c54e5ba2762aa2729cf9f1f1e15747974e4982ee0d741a84c7789f631da708c367211137fe0b391c09be3468c6304deb821a43c26f4c4fb023646d26cfc4770959200e2d081d8846b08d44014d91a1e234763658fe920c9335687c905d206d191e16e8646993b40a40384c9985a216d2646c711206930ce74e8552981f0f847624ad989ea2b62604c4fb23c500ee064803a82eb13d40ba4b9589e634725bfc603066239ea5b0c04920e10b3e51b820685930b3c16480c2952b04348b84a3980aa0faa449c0e3229d20d625b8a3e905f12dc6f447e5a3862aa23d2c28f051a0b241314715812a3d0a352c089011a13b21d0c3a11bd637c46ff46799fae3f1c2088dfc8cab0c342f1464b82560c9a31ec35d0112022c05c8bab23fd185629b83df207100060658000892745542aa42ad81723bda0edd0d5007906e62f68a3882df0d840f18c0e823311e424940bd86d6400202dc6050add00c601881b91d8a0f7c27d865506c605bc2f3861502de046432a8363006206e476283e71ada0864723863d055a0f7c29a84fb0bce046c0dd8c0903ae016c05e86051fc6479a02dc1b91ada08340ed889300b6217441741db806213ec32a836302de046c0dd8e470372076c2d685af1fe9076e01881b909f619541b1816f023606ec6b6821903b645aa31ec335023618143f2904a83731f6c32a816f06c60ab40dc8c33043200c4723821b09f6367a0dcc03109f619541b1816f0bce0f7c0dc861596ae1874325917d0bb310f401e41b9855a00c427d865506c604640b785d90372007405e909f0236425c23f904a8373046432a83630062391c0b784fb07be0b141f382ad1fc600bc08b81b9037603ec825861501821df230ac383047a0c822ecc1190caa0d8c0188e47066a1f6c32a816f06c613ec1ef82c507ce00bc08b81bb1812075c27d85e71ffe1952162c53904321542156c03109f62d820d1cea7028615aa0ced0c104c5050e2d78262806300c429a8ec50caa35b410d83eb077200840138ccd206608641b1811902de179c0a1914d1cb63274145862f0cf2394c0d14143806214d476286551ada086c1f583b90042009c666903304320d8c132811902de06142f3862309ea13e40a18cd5059618bc0d1819d1ace1e9448683190b5a3fd4263815e833b15bc2b686050b4207640ce41a3866a18143d283050add050e27c8021004e0d8c809833502860a2c568825703b6037c515823b0ade17541a884c7034605820a1c36305a609dc6b3856f0ada17542d682ad120d00c632a836302de179c162828b051e07ec2ec80311cb63922018c5d90caa05bc1b182c5051e086c145803104ca04640c285e7146e131c0a18177069a140c6468e6f0c2a1a1c7fb8dfc8bb313e45e182c58caa0d8c0b785e7058a176431e8e5b0c5e19541b186a48c7b179c63f8c328bb30af4018811909ea13e42ec820d191a1c5454a836b0c7a0e3238ac6550bb2086410d82c50062224c1b190390bbe14dc7858d908bb31554162c031112619541b185e7206620d410d82190c5e43142ec809b0c5a00c432a83630bce20d4862862f11260864819821b0bb2026c5ab811907d60ee413b820d079a0b4c132816f030a13d438a905b098e0b142d98fbf1fa228843a4419d866a0e040ce47158bce483438a48358caa0d8c0b785e716fe31fc5ca419d906a06725bfc4f909ea19540b78363051a09141e680311932154429b9199098e101424687110b6632d45bf4c9996922cec5a5842f19311a962f384c70d49050e0c281b9036e427c0a19092806319541b1816f0bce00c47088e5b83be0d2272bd133007938460b7865506c600c47088b950432179c2638e49051618bc3524e49a16a3352708c03116c3453432a40318caa0d8c132816f030a13e40188b61098e2e5410c8cd50c5e424a5cac28d051e2e542a84ce18a7215425b0c03109f213d40b78b6119c2131c72d8f9708823e226c8d1ef005e05cc4834ce196ea06525b4c02f02e647da5b0c655006213e4132816f030a2d8429b83b9098e396c7c7855117863e7c3178dd308221d625b0c65502de0fac025803109f209940c28715898e424a0cece570d0e) (q (ReplayFast.packedGroup 6 0xb8e019857f1e8e1bbc33040c985ba1f9200dc0c9100e41ec34c80b90a121f643e7869d0f32006c3ea87b7070a0db4043808b01120d5c70285d502a6413a00dc6990d3a1e643e787d901720cdc171836906fe006c10685730f6e386a2b9c7d90392193a00dc0b90d320cdc1bf8e770fb21f3c1b485090d3a1e6400d80bb016220ec3dd87b71c0207240a9866d209e1ff42f5855b0ae51a763db869c8f770174046808700fa022c0448f271da6390479c8ea91e6e3c140f880c7006603b420883b719391ede08387cf0fb2006c05d80b1017220ec16d82f30d963fa436b90f9206e16842ad856d0ff91a763e787d9003602ec05880b91076021c01380130112065c0e482db0c7a17e44c687d5071e15cc37985a10db615b481b855b0ff9142605c8699011602241c286170baa206c1ab80bb0a1202e41c287d90f9e1f541b48f7e8d33211c3df80b9108e022c04486991ac61a72354c44d10811a261728f0a8193032483d880687f7022c04482e506a909261068e28848711b40f540c98192090c05d80b9003602c441d91390ada092430085a10d12213447288710f6e0b8c2cb8a2c8487032435480bb0172201c3dd83fb0b62090c8da47bb810e02248278617029a054c0cb887f0f311aa60588013004a01ec40384c520c6340c2e890a308b50abe5308e06849302e404580890f761a72121c0b9017616c401282431bea157435440c98192092415788068f77175462546898ada022c04483570d1246a23dbc84d0bf202e40438089070e39dc43888db110e15cc0e481971c021f0a157c0bb0172006c05880230026022c012808900f620ec83184c51a4e04b42ea86010c360e141ab8149029e1edc11190a30f760abc4c687ce8f77021c04481970f76219485a88488f6f021c0448197108a1edc70088609037023404485d310660f1e27884ec8493032440386030162004c03d84c520e907ce1248f06819303243fe881b078e03240f9855d100e02e40128847070608f43ea8d771b65206e1e380c903e602e4009808b004a02241728355044a1ff42ae881d103639e411e8da8903b07cc2ae8013004a089406480b9004a08f43e482131b510f1e06481f301720fec354855d11aa238442488df0b2a0f1c40e908f070920763ee91d910390f1e05c8387078d1e6e1b9911c8dfb02e405d85b08d5302e405d85b101720094121808d1b72022c3548dbd0ab2237a1fdc5d501720094121808b01121a741ab83c71096237c436855d06e636ca1e3ce770172009412180bb011616c41e383fb0d521574424837310c91aa66d785871b790fee6e085871bc90f1e05c8025048602346ee8d8b1b7238ac17e8848819302e4045808901920f1c2ea86050d390f1e1e3879b019202e4045808907f6177c34e9079011a232c472842f1bf10fee06480b9004a15bc879856f01921aa41e3879b1ba90f1e0648367011a022479483c709de383c2e985dd0bc215bc35486171176229c45087c2878f03246bc808d011213c427685d30bba17842b786a90c2e201a0e1c02700260fb2064c1f3100e2b5473b81c30192363a0e1c0bb0a0e180428b904e819320dc1e381c70aae018c046808700fa022c0448df91af6365c6e3844d06760a741fd86fd2216438488781c30192062c6d381451b0d0fee0468df9076e1134013801307f6102c20683ed1bd90f1e6f0808d1bba021c6b98601004e004c6bc83c71d8e0fbc2208dd89af302ec2834d7786d61f6246dc7bf0d33022c04486988fbb022c044835b06a51a661ac835283e71f740f9869911c91e6e05d85088d5302e4045808906121a7234cc08d1bde236c6e6846d238622541e98de683e7180430b83310c02155c05c808b004a022411d856f0bbe07cc34c879a83e702e4012823b1b6e004c6d6808b1b8607cc3548d7883e7022c6e181f30112364c0438d77017209ac6e2875d066e3e2a3eec7fd100e46e43fa85770172008c012823d0fba36dc198812d0f9e362417e8ddb1a4e0e128e1c02700260fc42178f291195373605d8dcca373185c05d80b9004a180c2d882431beb37d42ad8db69b5b088c6d651b58116370c0468def1bea161c472901511bd46861ad91a104b247f28d0c02f02f247da778c3e71de1467e14680d720dd15ce1b5857315510426170810905e5466608688e89e0304ec1924c058c4e18a460c80e123da0e962e285cd0bca30141d292331e0145f60f78230a25b17cc896918ea2d70cd46895155a38e278a2dfc5bf05e1453e2f38049044607ec10f8629008a18bc145514d83c6148a760c5271d8144ee2d088b2a257043447b5129821a23ba88fc5af11254426302832aa1ff40a46b5cd6b0b693b2e861843896830da47ef838d048a2d0204ac095051d2f8e2f4836317c51cf639e8eca943b005c50e50f3862a08ea876c05d00be018c6c450e9805a009400f801706ba47f2612c1f918491b362f6859d0d99433e2f4861d09e618b281fc5f1207d12be2fb84af0c69430625b84a8a17f18ac1454fc789f63f1a826d21d077600f27eac05509413cae81a8ec388ee413270ccf2b1d8638627e2c4fb094d3f0e04582b311253cae0c68e18955f3de42ae8f2a94cf2abc1b98a669b9711446e54f47818e01c27a2c2b304c5101e22a84069e7f0f4c049482ba27620aa763c4b5209d38be7158f451f86158c7ea4e2b9c56) (ReplayFast.packedGroup 6 0x6140c6824d0486321a00fc021080209dc3fe85e70bd221240218021080209dc3fe801f032a43245f841958b662ff413b85c917f22f7c2f38e890b8a0b2c2c3868117da15a42ac90c511ba19743c2401f8042100413b87fd003e007416982d104ca06543ec84410eb206145dd8d328fb317a43ac818517fe305c0f5846d0499065631385e90b9606540c28758832b391421e819502f613a2200c021003e0b441328bd900861d640c28bbb19650a7e0268120849b17a43ec406b80a2179c2f4829e80430a04043801f05a60b2c010824d00d61002126c5b30b9217142b4824d00d210062008cb28043021c2f385e900a241bc1f483f108d200847fa401f85960b4400f80cd018e31ec8d28bd49093015c1f8477580aa048214fc3bb07e1007e2d985c90b8a007c2b5856900d2028e22a80f2803f010c2d982cb003e01a4862823d196e32e4016865d080a32b42ac89ba803f028c02185b305960b4412691a504ee1ff414f865d003e004460a429f880a1e1469b88011aca333c6748d3f05f20ecc228829f0ac61dd23c2c3ef1375197623480f2849b179c2f48cb71972327c655855b13d60f5c4e440a3808616cc2f385c90b8a17a416583e9082e15a4051823d1f7632e46568c9f0546372a051c5e70bd2005c05140f38bce18a41698c8324a6021c74a401d8bce179416982d1002a35a4126884901e603d400e8335028a044c17c87851856314463d86b9019a408432e8043207a41bc5ec4785849a00744248113028a00541698785019a031c8378bd48f0b0b442f2801d066a0be4424814d01ea03cc1268c710086310c3c286c6803b2124079824d05a20b4c00e802319062194036884b02bd2196089886188d607aa426c0cd00e3408432e804300e12126424801d0046320c425c5e50bd211a423584c69093093403685e71ad2039c1688cb1006e1a0c17c812b02ba310c05280ab824a408432e8075808601d2052c2f9015602940e3822d1a420c2466546838bca360a126c2d3049a0b2c3414841829204123fac46302e11a0e00a807b003a008c23480c287df0fbc2ad855d1a850fbe6688559198d093616885e71ad2039c01482cb17361fa417c812b171e16cc5e28bc90fea2e5c0df81250d0609341f78841047a36345cf48418b9217142b4841d17790fbe00a8043178a179c6b48b9b005617a41f790dd17611fd600e802308022f023f4c5e5066a2ea23ecd1291361010e16880430fd21fd420585c90b8a173431485b30ad21f6469b8d2d082234c45d88155008a04fc41983268fb3102c3ec4833a1c6431414647f58bca0cd44008d071a0a10448518ba88fd3010c20582d30bce17a41f48a4f1a62145c699404385a209943f4806d00ba103c2098d571a7e200417c8833028205340a987f5183e326c07481f70cc640845fc8279050233a465b9165010607c40218d4c90671fa42098d129047115481180270d011fa620585c90b8a173431482d110462f1440085b3229e01143f48569051a438c6ab8155027e0c9a411c5e505a2103441183351a0e1fa45d44823881a102c2e485c50b9a18a44118bb51a7616cc0aa914f008a04fc2b4832721c60a32411c40b0fd216cc4118b890c7211045dc48239792179c13c828117462e6c2a191651772161c4f648018bca45aa3fec02d0032441a3facb8f082631223f4c40b05a63a3a3f2c1551a251f662f385e907d11f56587810d1265136626c90c68f9f0cac3e4c1fd043d1e661b5836d14a118ce28287bf0185160e1b68a4884eb46544d442258b3e09d2110c0dd040b012c03d40bd821a461c82c401b84421ff400d80bd04ca004c01287e48037006c05e8221044a20043fe87c90fb235b410687990bda1f541b5820522c21b2c7f486330b0620ca3ccc0b907f60e143ee44918b2e47aa112d0fd109108864008491085e165c29780250172155c11e80bb011a009c3bc86ff0b1616840b88e2e83e7105c81c40bd817a1f2411087f5017a1e64009808b004a084c11287d910021fa43e78f8303e61f523f4c32d0f9f47643e742218fea022c40080b1017202f41c482d7004a004c11087c9092202340438213085e38e23ccc5950b3a208a05ec84104ca1fd40438013011600941118ef7051a0af41ad88010faa165405e44918f323a143f480130046048470780bb004e1244811881d88da141a248c0130046048427a8089011a13b42ee801b092220742e985690b42076400d44918026008c090808909ea023427685dd08ea041c01383cd07e2154410682f70da61c5c24888990be23f3240ed03910391e663cc884b10c221346fd81c90036417c6d088b0909b02c487e81eb06c62132430c08d011213c428d84ea909b021c044902a9097006c45585f122f2231a424c01b1bf6388a3ccc7e90036021c04481971e521e6457087e2908b10bc74d4841a1fa1f6241dcbb71d0112ce27b84b319b520ce71487d49057021c0458ba6903b440c00d47e5843a35b234ec82b18d5006e34e801b1e52232c4728597085e22ec7fd8fdc899b10bc2cb8e7509991eee01380230911006e34e88e50036229c3dd847711751efe05d808d011241aa3ddc3f50b2e22ec2fb91cb09591a7600d80bb004e1a740b847b7804e408a34ec0bb004e006c81186998c02418a2bfc0870046004c0448121028a06da2b9c36b226d14262ea85df0ad1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ef201bc0111752007e00e801f029e055464a401f803a321c0a88d0c803b0044168801d05f21fa400f814b0d05007e1688011003a0be43f485e5066a0724313862904ca304400f81bb17ca00ec333910b0b66428c02188011a2e3414126841f1a0e00861d9900a803f0b4400e82f900221fa402284270d05007600e801f002217242e282cb0b66008401b8569048204fc1878ba8806f10744114021803e01a405185b3003a007c03480110b9217142e6862905a60b2c2b490c51066438c11e8241010e005c0f68037064a2e94010846d00f62f0201bc155029a2e3c5da90ed17362e8c5c5803f010603a40fb867d0c760ecc1db8bb100d62ee2010c3090df2109c5d4401d803e01a40e4801d0b9217142e685e90596008402e85b300de056c0238121006e1ac4415856904820c945d28d0e80df16cc034801d0b920b2c6ab801b01e61a04234831f2011008600f81c90022007431385e70c5217942f482d1066a0c3c1848021171e05645d6857f184a2e6c03785e904ca09e414f8ba3033e07c40528b9280df16cc2e485c50c520b2c41986810ad100860108149183500860a485e505a2007c19a8309061e099462180211a42017c07481f704f20a0433e8ce51962445404181f1053a094401f863b076216cc8648d5b0b0e351a01bc5e704a5007e008801f173e332c0aa8cc0803f004400f803700ba05045d4405d80222ef201bc01f027e04f4686401f84ca007c01b805d00de055461b866302960554608406f82aa2f9202ec037003e0b4413285c50b9a1a0c0108149064d00de00f80110b8a173416882650fd22e3c5c483270cc62e2c0a68bbc80432fd462186631835007e00f808705961a0200fc5b300860a0413c801105a2008400f85c50b9215bc2f28b9b171e2e8c5e48bb5178a07bc0df808308a2158c3c2863f135627cc3b6846d03a231ca010c0650cba011200fc29b054633b2008c05d019a01bc16885e5066a0084185830905f2004413c801f006e007413280430d8e195c32c867b21ca1a8c038822d22fa0a8c2ab81ef0d7e085c674855d0a8633b466f8cdd08c6100a038c5e9185a07dc35c8c0b18aa067c14f405d80de0b442f2833500420c2402e82f9002209e400f8037190231f435f90e50cae01d2010c05d05a21794037833505f2007c01b8021028205340388c8b180e309c0e380e9015501c6056806f0bca0b44010814100e230ec14e81c1019a007c04185cd0b8a0cd41958069006e010c0578f0880e3007c05680830b9a171416885e500de0cd40108141065601a40a6807118260a743b180af889603ca038c0cd003e0b442f2806f066a0be401b807103ed02b616885e500de0cd40108141029a017417c801104f2007c01b8c31181a320442681f68043017416885e500de0cd417c801104f2007c01b806d003a17a405680af02b20a7c0cf8021002201b42f282d100de017400f8279066a02b405781590bd2007414f819f05f209940f880eb019a02ca075cc8b184e029462640b3802201b42f282d100de017400f8279066a02b405781590bd2007414f819f05f200dc0598c3b0f12318a059c01f03e2004403685e505a201bc02e81590bd2007414f819f066a0be41328c4318e2029605286b8815f0be4099830f180e30346098c0b019a0a7411640ad80ba0b442f2806f066a0be40088279003e01b40838159061e32546728ccb019a0a6c116405d85a217940378335002209e4043801d0b8a173416982cb028a054c09c805d03be306c056835521a60cac2359232815b189c2f485cb02fa404c3ef83a480bb01bc0a9814500ba306a052c67d222a1d7202ec06f0bca0b4409c8153066a0be40088279003e00dc02e8ce51886020c0f880e9014a049433e863b18320ec42f385e9012e0fc469883b3076a34ec8b28d4680df17a400e801100de02b413c801f05960b441328cd703e2304405981850332317c0758bab1a021d740578bae816701bc008808705a60b2c16880b310c22f1a059c5e9003a004403780ad05a60b44036815d03d6146468740ad83520a7a037cc87019a007c008827919ae07c401b82d3057a099403786570cb21acc05686a3042e051c0c280b3020e067c62f875d037a07d41c686f120fe45c417980f102d902ce03681610166179c2f4842107d1051e61480b39a0a150c689402198b230c464080cd0f1100460218629003e0834146801d0bd20b4c16582d104ca008408380b3028e04840088055032a1d640c184410486353422992528487179c2f285e90a8627bc84389c68307323c0c48c67030634ca0cac5e70bca17a45f58bf90a8633244e34147830a1d645f2814d17e902ce0a38145025e065405981850eb22fd2059c5e90242004405941958b8a17341928201186e2f946808cc1018e0bf415040b390c240c2010c0430c52007c106828d00ba0074168826500422f342d980c70eb240f461081850cae02cc6038bbb183902ce0c28189180642f460981c1054a113c60b80b3183900860218629003e0834146862705a60b441328021032a06ec2d980430c52007c106828d011617242e285e905a60b2c34085691066090c23487df24a5090e2e485c50ad217a43c287d51aca34fc2b18cce832b16cc04585c90b8a18a4165815302721a042b48833032a1e146ab41958bce17a4236846915d23012010cbe50eb2) (ReplayFast.packedGroup 6 0x160c52d858306e62a8a58bd0cd04c12c56857832a95cf2f8c1034a558b362b9a32bc2dd1b0113867a2828a81af035c591423589f6195c227811b096e077c516852300a2138452a40d7962a3d5c58b409f81ae027a038c23500e1235611a88d4924708d449148b3846a22ca458c2351161231e11a88c6854708d41514759846a1d62358c2350d611e2611a87888cab08d432a476d846a1db2113c235044d05b611a816c853708d414d4795846a1e5214fc235053d01be11a806e974b08d48d04ba3846a47ca5cfc235191118ce11a8632972f08d47e34b93846a447a5c7c2351f852e3611a91fc859308d41644893846a224a333c2350ccd2e2e11a8ff4965708d45954b89846a4282512c23514492dee11a8b7a970f08d48f74b85846a38525bcc23520612da611a8c8296c308d46204b21846a2e3221fc235087d2bd611a9046818708d4061402f846a00ba574c2351fc52b9e2cb8b2095b31674109886495ab15d44dd4aad8bc22b62555cccd09cd2a7658983d716451946328851295130c241004a678b361b02532c5972221298608688f094bf13cc6774a0b9d8e12d42e98a3e913b0d7444e436986d2282c7ef4a55836a316c0cb4a5386c60a1a3edc597232d161e2cd8586846b08d423687da94a312dc69c4a4983c22de23a8c20d0ea119c623f8670948726fc4f7857713e528c62f785f3130d176e2ef85d50bb617842b790a50a1128b627d84a8942b036c0a88205095126362e88ca6926712f46814129897604a20fcc53903f21542496c2dd20fe4584496875e92470224061400183120002487c197040e425a470c2671c690bd667a810d05e901c618c88b300e1237e03f80851c4123762cd913691b70d6c1a7445b83f2116c141d175050616d246acfe3094d231e35884a4916718742f188b1890e22c20d4c1df09f206a2458c485005d116e85181f90092088c29a845a91572ffc3ba85528a030cc430185009133013c111488787f20aba1a1c59b068521960868d94832b06541ab46ad819e1ab401c48619c2e182a426c18f0d051cc63988f4c8cab2dec32a484b89e213fc27547898f120b1470a44d989c234bc26c84a29067117484d802b247920be2ea85df0ad5208e57a8a430b322e1a40cc20d22c12006174824e8ffb0d8c47f47f982ce0cfa3f4c0db07f91f7e2cb893c8fb30cd40ad47d58d020cea3dcce1f18d51e263c49038824300ac00c81208f4b475c4d447899912086c2aa476d858a2a222d2c76d0b49062e0c580008edb0dac3b64785a0661dd23b6c373121d0cfe1b4833e8ec7073c554475d8bbe0bca3accc830b691d0e3158ff70aa51b8e3718a468e7b265c2ca899a8193043406447159246043455c4703830e2aa217acea305e91b1e1b590888193073c06440fd81fa04b20d1c5df0baa176c2f090cd03451afe0bd84ec8d7311ec25646b386e64192358c115023a00ba200c4f30801089e07182268d53079c79a465980521962351c3610e2900060e2800084071724101406b81ba01aa063c0c7207906c616881b080d301a4753463d804e18f2341c4f3190902fe071861d017e089c00d90071ac11a0606c8c288cfb140c17d406580ca2d8231bc8b30c6d199e1ae8b688cc70d7c3d2465d8b36454232cc0152445195e27c8a148c9316746cc463f819e308a19cc61f067118f6009863c84ab0d7c12a463b89ea1d0a313c57b2285172e10f822303f642fa2c5c0d518510a8e0299070838f017c0e391808197032c3dc4233854608ca101c5d10bbe175c101458787ae1cf214ec29d051d15fe25d8cda8a9311d42ee90b90919150e25e904e8a333b146b684cd8b6a359c841856c89130b4414e825488c7180480a91391ada0adc6bf445f839e1a72228cb7f025905b61b08d5d02d9113e25b8c768897059c2c4440389f24532200cb95233632121f8c5770a4e166c80e8f3e879313dc41743b38bd234f20a5c35f02950ec68518158846711442b18232874b0d745a8433b851e0a241ad8f44863f207c5ff42f3864a0c9c15a80ac841310bc104858a8127149c04942ef8e220bbc3af42e78dd6188438186d50b7e1522152ce17140d0086031802085430dac8b1429fa08e03a214ec21f23aa088a14dc5df05d20b9c5444299811e09a47094279878a408a137d0db04de0f444dc426f87ae436a129c0850d5109463378f03069d09361af90ce848703d40be422d809a219a101c3c5080907de5268a5e83eb167c2cd8a3083e3117c33440218042114432441d1879210f20e0c5952209024e1eb809283530d8c0da419f9f023d7c19d8ee0832b36941a740cd819a395471e82671c99060e1ac83a882db0d84661414b85a20e9a0a3c597085e2a7413940b380d202ca09ec10d0ff21252094c3e11a521292079c47b170903c67a582fd1d7503ae2ef85d1064502ae06880aa81d30d841d540cd819a3d541358f14819b09bc1348f0c816707e403740af9c12382c28b8be8815b080c11e400981be0022055c299221d0296072923281474484342835680eb181411b856a80e301a418c85e3077e03fc7f184888013107c7419004800f001c004812880df0efc80b406b9b7e01ea02ece191031010e0218a6506e62ab2021c36d06d6294a01dca6706da0dac52a403794c60dcc555401f95ce0434498401d88f61332008c011003a007c5cb803702a6)) (q (ReplayFast.packedGroup 6 0x11a40fc42f585ea0c9a0fcc32d0146019403b81f90842141c7ce42f58b8211e423b82f512810c9e650848c83f3006c14d90390ba214e439e8bf480ef0194051853504d23b143028d6d03da11a400d876500ee2e2c18f8b8503f2105c89c431f822646fa134c6050b5e08e42b541ed8836116c89c41d99d8a105c48640c582920bea03bc0a300ca11a4762801b053618142f3853507ca01dc16288b30cd2303c281876d02561d946b683dd018a07b40ec85a1121a0fd423a8a070ed21c442a48e231fa216043908b2e83db2e8c86588410b550316095832708b616ac050c0f702b901de05180650eca303c6b68ec507ba0f941e684690a6a181400d829b081614fc050821d239e0c7c0f681f900ea44e42d085af083626ec06180c500ee0c2c90e901108ea08c65038e230ed22f9c90b40778c0a155c17c832302c22f5c2be87470e721bbc87286c50cc208c403b8daf1ade36c41498269058526ee88488c786ce42423b2c06501463b1420c880312191b3e2cf890080e340e45cc855080cb01c430480a3006201942f6860f0d9e1dc44cf873711de419c4db46cf8bda48643b2467d9c8a063a24cc92b051504fe2ef8bec82630d9c1cd86ce80cb01c430480a3006204fc33e806503fa0f340988cf3137504c630480a3006201c409f867d02560194601832d17be07f402b91cf1f0630042a683cd0bce1264098812f118e075c5c848c78c1200c400d83ad15ea2bac4dd41fd8c2a006c81c85dd0a72231a032c12b199a0cb45ef8bf1214e0c7c0fe8065173240e2032c32d0bce006c2eb85d10a7201945f54bf1865a15542a8849319c21e142ef85d100962fae5fa816103ca0e7c568467d865a2f7c2f3867d13ba40e42a8805702b607f45f8849f049e0c842e78e9d02bd27762ef8bea8cfb0cb45ef867d0aaa124c3c2804b02b919f618f815a827f028c038832d17be182401885e7098e2fe4095813f0276060c6008c0303fa30141e684970a9a277418e8b910d5a19f24eec3ad05aa416c3d489bb93ba26ec4de84af136927762bc89f113aa051c4ee4c058c12028c038832d17be131c5fc812b180607f481c85d10a7238445fa4c03803615542a88bfd87ce2e7a5fcc32d0bce2fe40fe824f0b9e174481c849b093a015c5f883211d3a428c0ab4bf98bce15542a884970bae177c2e882f297cb177c5f2406f8bce006c5cf806f20712fd6191823d22ea0b342da4bf183f245d464c821c97db14e41959175218a16d25f5c5d1049d2f960fe85508fd328844ea415b82ba1fa40ad4bdf90a2006c5ddcc99044e052a127c327049e0c925c4c5390d610c4615483108ecb15e44f2424f83f23faa038c609014600c47628d6d00ae14d4302801b00e2185489e8b7b046e0a440178ae90d62432c127407180ae14d430285e70036483c1f58ccd098e0ee489c845b0b5640443b28071060a0572579c0b703d5285e27b85e90236077c25b8235145a0d7463f8a17037521ce1e8859f1cf912be2cb91c4824711dc2578d4515e6041c091887295ab0f6c5c4457589e218b2051c0a313da165c5dd40a3814615d44f8859515a92f6622c846f12452f561668508977736844e94ad59b422b52575c7a908ba213256ac57513a9189e3138ad50c4e26e2051c0a3065a006c57585a10b6616bc4498851075a17b41b384ce82bf056c0af80472225265e4cb898e95d7028c64c8a22949f44ac4e2484d88fe13cc40ec6bf01ea13b23cac59512e512261af84888e7b0dec28446ad8bd2187423f85e28c8305641858160899f2eec267453b839e23ca148c5e915d22e8a051c0a308d2028c40e82908a1311a420e4485991a1e2a148c0a308d20a4411c801b083b11bc06143cf8c820c8a148ce1105210aee8de85b48523028c2378aeb00360a4415d856c8523028c2378aeb00360a4441782bb8b5e030a148c0a30c0a105c20e841f08de2bac23685ed00360c8c195812b0266030c2d7856b0a7a1e541488b691be10a4614882bb090a098413283ce890b3d0c12b8005043e01621e7cdfd1f7a1ab47b9431586fa030a0d1c485090e10e40bd84ea8147200c05140a594aa1de2051cbdf17b217a43d280a305ca20bc2848315060a18e40d180a501af118428340a59efe0f3c1b5899a81472f7c5f487a501461b1c39e40a397be2f6430280a321120d9c913908906ce281c3b8873701ae15ec28689e2814718140528bd917be2f5411b8605109a006c84483670146293c2b485dd0a7631dc4638f1b02f9293e05b8a4e81af182442680a302c6035c2cd8da11365029630f8bd90bd2181413c856d003602942da4bdf97b212dc5ec8beb17da16bc5f28bde97db18142b48ac309020ee469c4beb89ee177429d8bc907da34e25efc4f70036148c5c98bde97b3200c5ec8bdf17d12f665ef8bd891330a1c44c828a97b3182426383e917b12f9600d8b6097bf18145ea8239003611c423580c297b309bc7de4bd58ada15ac29d8ac2932f15ec4cb473d8e7a388a5e6c59713952f267ea84a29777468c37642a38546129a575c5ad07fe15b256bcaeb0af62b5a5dcc45504f1060e1bb81828c970ba43254bb7865a13040b64baf846e016a46ac11711a92eb616d8f1897572cac5c64ba98f1641925d3c59b0c412c8e25b84f70a452a8e4bd8c91131d1a0e2cd90948807466c341416d83c638fc0b684028b07) (ReplayFast.packedGroup 6 0x409a11ac71108ee40d4151875e81a7034c1ae82348fb3077c27c83630376025c22784b71dbe28b22bfc4f903be13043ec9003036a065c62d80150259034e27c81df023612dc2bf81b5145a400c1f380d30eed1ea623f92250f510da68c7897306d2266a08fc59b1685045e08f8117173d23565648240912713ec018877f0f120f84162821b11a922262898a3a909b16648cb43c3880a0f0c250473980461ce235cc61f15cd19661af8a488c4f189c52140a98bee1ae2003c0a9000d01d629e807485db00ac32c42998102237a07ec31701f90596312828f02ca0a32077c0ef05d9094e03182528007104400142098b2e0822053c2bd0531001e053800680cf47d403347dd8fba2e9239fd1f517191b360528a990d9a28022dbcfad1bc6103c7d44439909a10e46978aea819701fc06545478d82465c39f85b70be217cc2a38a7e907b354441e4841848a0d52401c11b0fab428c354444b88f6112a3d2c10714bd1dfe1f085548ecb165c4f6473d80a6065a377c2b9070d029605284690dde006c5b4873c8e8f140c7ce473d900616d224cc35f093206c239cc35b005600545c6825701851c862b8878a89d7063c27545db8b9a176a377c5ed1c4645e42cf89728c1f165c47e457da14615522bdc5e7208515e61ac8baa8a33409c266c1630921108e3bc878b0dfe42ea098c59f0b2e2912052c0a5137a165c84a8130814b02942bc806513e2261c193c5f322f10a5e24c82868333043472f413180ca25ea052c131064e029427d9141033104c60988065154502960528065026214d42a8820d10ba29cc8bf8a6c81ab035414541f98dde2b42052c065064e04c40cc829715460d6c30f83b3014a29540fc40a58be604c40cc8065064e2a8c1ad861f076632642d085ad0efa02947df8fe920310a5e551835b0c3e0ecc5388a73122229bc2ca87791fd2108c14b8a5a884744ec64c4325909a33ca0ccc609033200c4098837d1ada083476283cd00ca33f4192437d8b3e165c50f432593ee3a1c488431986fa1de20fcc7a506da26dc1c888ee833304c418c89b9188e2592098c3270036108c09884f7064a0b1430a819903f10c961938423026215ec2f484f718fe0c9464889968263108c1938609099a14d40188ec50c2a3bc4098851900ca17b430787671fd244ec00d86810afa0804561856c8afb0d6c5c6828b05960e1228cc4cd0262146403285a10af91bbe06c828a8a33019428c41318262108a367cf8f0822374a266c57b064a278c2f992188847108c6b68ec500ca200c26646c5903e05f2211c57b084625bc4f685992129108e2bd8324864f108c6b6820d064e01943624327884635b41068ec5079a17b419346c590ba25f2334c889140d15f64bb90908a9313c435f4423944615240988423064904c61af81308a9315ec4d8854900ca15ec4bd85ed0c1e1d9c7f48c6b0af62b5c56d84770a522fda2a4ca2300ca15ec551835b0261108e3d28a070ece0df67f48c6a864b01944c24131803632645ef82d10b5e04c444983aa863301944bd857b130908de29a801b0c2a40e489e823700e10bd61b188ce827f438c09f42d781fe0c9215dc04f00a606ea152c53522720ee489e407187be01c2151c52521710a468518160846302d4614413f847a0aa414340a3860a0c640ae40718a6a0f9c148406580ca11b403280a3003601c427b8615033204fc16281f995d2066e3588834833300541f38199180504fe0328609014600c403884f7027e066c1e68555103e06620cdc1f911de3a1c4b241998c2a179c00d90390bba175c2e882a2827f18543028ec51ada14d47ff407180ca066430480a3006201c41628ccd08e211ac0cd85b503fe083410d892b027e0f34819902d0bda4814337828b217e0d6c35f82f4827f006c81c85d1173e3c0c095813e83ff0b143ea855483370194235819900362da2038c0a300363b1429a826900e20ee448685ad08e2030a0ccc0a30332066a0fcc57912e23a1c47d419b8146019430480311a1601c429c82830ba2177c0cd801b046216d4238869b0646175c2028113014633342f38555041a07fc0fc42318146182401882a502270f342f68c610462044c90b8477021a24142cc8944854b028c03286090062342c038819b080a1554106862f054a07e60a081f8854b028c0328d0b00e2066c29c8283003603ac155824f88e211ac5e341f98742388c15d9217021a1b3a0cdc539050617442ef824f06563ae41cd82ab08e20b5a0ccc02d003208742494113833233da03bc01b170a2e7c81c40658226083403b80a300ca006c0cd8789058a086c01581f90cce0df428441f9854a2b8c4ca419b8bda081c63082a50b3e25820ccc7110dda125490b41138146019403b85550bda07e42a885390bba006c14d812b0226041430787710e6e05cc2108423063e07240cd81990a262b7c9038c6083fb16d4165850883f3006c2aa8ce1170901de03280a300ee0f8425d81fc80ef019423480a300ca07e400d85490f1201dc1e6857d0cd10c9e307876920fe43ec193466988de108c21081eb237d16ae340828a8b03165c59c457d8bda183c3b48711020e125490c89c4857717b47e6407780ca006c05185490f1204ac16281f900ee0a6c81c85d10afa0cac15d846f06290aee78182ba8afb006c8ba87588a9317b43078c610ee21dfc90341f980ca))) (q (q (ReplayFast.packedGroup 6 0xdec315800508e2093c32b8135120a148a127c24f00f5195e02c802f067337ec6fb431786b2435a118c32d1c0507a60f481cb86c2072a0f4d20f01a60c5c1af82870a26095411881e906ee0eaa18ec1e7065a0eb218bc78501a611c4102865702d60ce419685e703ce0eb40ab837b062e0c745ed824f8026093a32bc2050f0a034c2f3832d0aea0d6430e903303ce0eb40ab817b06f60c5c18e8bdb00262f1c229884a8b1717b430887690e222912289c35f051e162c1d7411d865a034e08e80d30cae06c66b68513036116ee3bf80308a273264180c4590cdd072e2f391b116ad0476711811d03962f3210bc10d0601072e0e58d6d014a488410b43019d9a42043054217842e1da430585bb0bde066448a42178e2233d447441cba12a02942f982db1b02043430741278b2e242208ec0a5023a049c81f897e824f388c08f8657023a183c0528d6d146218343b4907f0212463c878803f05b61dc439b87670dae099429f85130392072c7df836724060c040f782170d4219ec81f8126823b047405289830be618343b4915913cd195e0528d6d1462182c3b4922f22b225ca08ec77f09ee047c08e835f095346c4467411d89ee12dc2388657040a01ec08e84a88caf047c2f384f71ec209b4354811d022a2e7c2a983cd0792115c7f38107096e0c9405285ed0cae266c4c88147132507a62f38f6106be162c0f4839d0aa61d842ef83509493017460081568b0707dc2c183f9007502d63b58bb3016a098a331cb15224108c6331823104c51d8e55a893515b61d8c58e4a45a32e167c90b822f0b2e28d2521c4f109d128ee1e88f2a943f021c50f4a2d81160332514cb9f1165287e71d8ef6819b006c04380cc943310bc56340cd819a3bda482ce3b1dee2d82481c8ff012225d2480c903120a348c4804a1583d60562500c9c1139609cc4e149bb8b2e3e2249dc0b505960ac414b4939937624e423d893a8413059c23d8208939f11e44e749bb88f211dc4a0496b92d62a0c2fd8a9e92d717f42ff8b6292c304b40ac495992d625a46ff896092af3f2c5c0495196622d241fc8b128f331d3454e40378f3200da449ca2915e121fe1c2834e8b6f21fc2db4889881a3dda43fc87f1bb210447d3487f882610346ed483d8b4a160c0fb888700750f161e2901f231520c606083848ff33ee47d784111bc91fa62ad85591e6d0f2e2e985d107951ea630e883083ef07dc1b98a4d154d1dae8cf82868e9b0f4c1e88b448e0729741b5836d14951b3686484ee8aeb18742ba468380363f5a2c3c61d1cad0b1e61a8974849706f40df824b19b20b1a0c5cf751dd23d9c7da8e9f031639c2057c2af10fe103c70e80af0b0e062473f45879d16103c746457f8a72154a078cfb501e21d322a0c54110a1151e2a3855b0aba3e522a3cf2d0ab23cca12dc2b304b5150687e8bba890727943f489c886d33dfc75782fd1e6100d613b9228806700d401980ae865303041c343279f2a3ccc2ae8fa48547187427a88ce82bb11fc3d483bb09d9047e0ae8e23023e449c53480d3122e02948c2876920fe1b843b986f702fe295c30f859f14020d6c1d98ae114f105fe523870322e1034e893811f02ba02943048a8102fe034c53c848f0c22041c3b487111a4615fc539417fa24e047c0ae85ed014a182454c858714f20a8c366415da24e047c5408a930be2486208fc327014a17cc16d8d81023e057447e810d1395057616d80a50be63604083817f0906057208fc327023e17cc05283290c1a1da43b9907f0dc21bdc1b4815d02fe179c51b4329864e047c0528f51143105fe0bf8327023e17cc052860d0ed241fc3b986f70dc20da44d6417f864e047c2f980a50c1a1dac103817f0ee21cdc84a859f147624240e7888882ff3c4c50c415d823e468c84a411f8be60294306876920fe0c9c0ae8683064e047c47e415d865217cc0bf80a50c1a1da483f832721e2041c89682db023e18242f484b709ee203c41a84a908ea0f340ae85f3014a18343b486e10ed620f42a3875f18fe150456687f916dd151e0528546907b299c4ab46839bd6272a19fc045051d0ca60bf8327023e0ca44f385f322490ca605285f30c1a1dc439b850d12a105fe194817f023e0c9c49785f3014a182416d8d81020e04340ae8ae486530c9c2f980a50c1a1dc439b82358a1a2bfa0bfc3270d062c1208fca1f0be6029430687690dc208d4193907f12b206a40b1833f02fe1c441b18609212a237c2cd8acd076611b40bb811f14aa0ca45b74235945a224c2f98a1f014a18343b48327107a08d45ad483d8be60294306876920fe25643b986f70ee21cdc38886e106c644b41068b41142a26ec55e883d16a526ee23b89bb206928b62f98a1f014a183444983270ece3fa451685f3014a161c6d08b5e912717cc50f80a50c1a1d9c7f483271486224c8ee8b2e91270d8c3048e471125290e50f83270be6029430687671fd237dc516c59b23ba2d7a50fc3270c122bb450f88df142e2c1457285f3014a161a50fc327014a40fc57f4a1588f2486c4ddcbf7079a14942a949978116021c14648df88da00c204ac82b16d2025406147d98f1200c2259c62b1865120e304815d89660cd40ae42a3823615fc3ec429182360d6c78582a30d6108d616d823482bb13dc25b84a902ba2854148415d896e28fc0ae848302590a8e17582590486) (ReplayFast.packedGroup 6 0xede513810d12150e9e2fb905f189e44721ccc59d0731060e17283771e02060a1cdc4851ae10e66109914686f711dc2fd8812867317d41fc8f2a84670f5c119432595aa2e5a190c5cf1e9d0c760168f70862f3eb42b18f3c85e7149c6be42d583ce3efa166c02b02f90a9e2f98bad027d0a8e53b81870d3901360268ade849f043417b8545128508de0838834846b02442178e6c84670f4c587415d89e60572102c98d2115048e2fb812283d3303c11b41bb8bee1e6a077c05f01dd0086206802083630b4424c419b837603d484b413f814a37dc2cd80050eca37da09bcc4f0a1d03a60ee80e881a7005c11f40a986c21ea204ec363054500166b680a9013a04dc415878919c2154400280d3036217442ef8363027e04ac19591bd033506c62a885df0bba20ac5018788826f02743bf8555026e02741f283cd015202942a88ce10bbe17442c585e705da13d43df8a28813b0274054419b8d860a1a09bc0a90227182446f40f38be217bc45a40b58bce178c5c484a2809b013405a40a9814a17b430587730dee1dc439b87670e361da4370907f02261dfc00281e90a6e08140798df7059a165c1e68763046a06c415383f90152093c21c8a5e81e708140f485370a72177c0cd80d3000a02942f6860b02261dfc1fd835b026e08cc079413783360d6c06983fb040a07a429b85390bbe001405285ed0c16044c3bf83e7026d07a62a98205079a001405285ed0c16044c3bf81e91bee0b363b986f70ee21cdc3b787070ed21b8483f85970ec608d40d88415054d08d62cb823483d3154c102811307be066c77880d3000a02942f6860b0efe0b941fd835b0ed6096409bc02f03d203ce6fb87710e6e1d9c38d8597026e093c079894520ce2d6a127c94d20ce2daa0f4c4f303d10816089819b014a17b42f384f718fe37dc08980a50efe0014102824e854f1dcc37b87690dc241fc4ad817f159d06c64a2817f0361093e30587670e363fa42cb8137115a2af45678ab520ee2b1209bc13716122b6c83b8af6840b12dc04f419b814a17b430587710e6e044c2a8819b040a37da119c6b114bd066e29b85390bba0ce40cd42058a1a481a0f4c17902b9049e2cb8b2e822717b40528005022618343b8873703d2465c0938597167a419c49e41e98bda029430687690e22465c0f49221206907a62cb8217128906c62cb8abc826f165c5764113822617b400280a503d20d6c1028e23026e1604127823302ce1f7a09bc0a51c46182c3b48711036204dc1e685530a4a182c3b382171272191a102c2050aa9093e8cb81270dc608ca09bc137091e165c38a4205822607a41ad862b014a0014102811303d20d6c2f680a5000a465c09386c70467165c55c42058bda0f3430587690e221b848cb848d206a049c23a85c1026e04bc0b1864c83d3155405280d30bda182c3b485e7022615d4711871119c20f340d881e905a630a456f82e50b0203cc5968b27095e2cba0f4c28f08e230a20d8c22f206a085c4a04137842e2472093c597125e085c57241138226155208ec37d232d00166b68004822f0d84196843281d7177408b8fc4800b04740ee80d3065a00145db836108160be405285e70aa206c4237855519c203ac3d48283049e15842eb85df0ba214dc5f783e50c96243c80f83c5026a3c0c7e48fd91e963f4c1db8232823b35b4002877f01a6049c002813707360e5c08e83770aa215546708283049e12a42ee85d10a6e0f943258c0109fa407c28386cc839717742eb875c826f034c093800506f628b428441279ada034c19680eb8aa2338414180ea823b11b400240cd865a052a04fc32519e62e541dd8438800b001404ec609006100166b6800480b303dc4554005800a0b44069800500b202740528555065a033416a809f023a07242f6831c823b08147cf849d1bee29242cf8126819b0d641bb8f831de6433c34290af0641027619681e70792060c22b8fe7026d016600282d10aaa016408e80cd2066483c3c28005054e0e2406982f90c120b541668205047a05ec8c4839f064204ec7978edd1eb602747be412f878e11f427440cd823a483c00280d3059a08f4066839701d61542066c3cd014a179c2ba858a80b300140698f83216e483c2bf40059ada182400285bb01a60164066832d06be0a1c0a585130afe1b0a066c35f051e07a42e886810aa501660028ff101a604740978317026e072c02c862519fe0e9c1cc82f321460332179c6250bce154c25985dd0bbe04d417940cd8bce0f9c24e849702ae04ac5c880cd173d0e9e7f88137014a17b41d681c9063b318481d92068397034c002811d1fe20c5c09b83250e8d04de25b83c9064a45ea097c231025e0eba02ccac904bd0016304803101a600141af8287065a33840a583770d85001630480d3023a0c5c67082610396131c05285ed000a182c71d87690e221c94480805920661e140bd883b025f079456840599c76179c2a985dd0bae177c2e8853705e6300409580590e86256202cc3af026e04bc50f8059005d0c5e1ac8377074d093e4ee855083d33e0c12c835906ee0b9409f8d75065604e47df41cb839607a406985e70aa6175c29c8317049e0d7c14390250d86147c1d5424f8bce034c0f485530bbe17442eb85dd023a0bcc09581e90aa6175c2e885e70bba034c2ef811d05e614e418b82610a6e02940f3831d1c06)) (q (ReplayFast.packedGroup 6 0x237c0c081db244e147429c853505061554106846d003a080c2eb84c3035645ec03485e703ce2f3c2d9820900ba23ba104c0af11fe0294398887283cf074429c8da30a6a0a0c10185b5075a16840a081e7015e123a0f3c5250411076e0d5806903b60e541cb815708e21a6c2da41db803a175c2f38072834701a40d5801d0986177c29c80150272155410d80530a6a0a0c2eb801311be06046d185e703460d9403941a3835601a42358471109604b48a44181a15e06040ab825d068a0d645464139803a130c2368031003a130c02b80510a6e11b425b8a39002a01a40be80050a6a080c2c0401d803a05842e8904f003a05848bd846d003214d420280690a4613dc27c81ab034600142aa83cd0d0228e40ac90af055e04e20d1c01d02c211b400c8535080a06ac10d805707420df471189be82c32efc2a8401d88da45ec034852309ee13e431184710356179c249801d2072058400e903922f601a429184f708da40cc23884f90f0a11443bb416187d6483c10e878502b205840ed833506260c1c1df401d80d211b40d5917b0a4613e427b84930ba214dc29c904f0a6a10142a683a1136614942dd8283034627cc58d8b25085e38bc2d0801c83b743f464c869b1f7d068e052917f034506ae236917b00d2179c0d585510aaa175c2ef85d100962c8c5ed41ab88da0124238807a83472c4410b8934833f0b94331419587f228ea09cc95d128e051c4a740698a4201a205fc065232d01a628d819508da147c2dd8401017e01a409c85a1044e0ae401885e70c4a3a741b381a3035606540cf8c7f0705067e00d8fed0317006c41387c311ca08d446541398a3e179c2dd80bf0c4a01a474e81a308e216d413f9044817f179c8078887017e076c2da4069831601a40f381df0c5611b420085bb032a068c2f383a304fe31fc13d85b517e616842f7819f003604e20cfc19f1f36286456945ef80ca3e821d1c1fb0745062e0f381df0c5611b420081a3031616d401a827f07471b142f7418b832a18ac236840103ce168408f880702732e4c21940698c5611b42008607028a068c235846d035611c409c85351d8a0a9484180690ad216cc2d78b931246006c0c541398c0e04e41d181a3032a2234862827f0f9e0cd2446c3a3032a16d42d0888d0669181e0a283a3034618ac23685bb032a174c2e884e7147e40e445580570b6a0fac2d080271726181c446c43300ca3f5a0cac1a30bce11ac290851b0a3e16ec336861b209e174c2e786030642139c44688ab0b6a19bc781819518fe22b64bb8fb2832b17540ca48ab8baa00d413f8bd7032b207c0ef819506c9068e0d184c31a05068e28f851b0a4211b40d184018802090e2dd8aaa8347077c0d1846d048605f400a8492834700146b681df1156147c28d846b09d6068c52148ab93ea079c4f9852f0b4622ac2d1852f0bea165c257909d18ca0d9c1b591db048a467456348ab961a2be400e8aee910f179c2ba846b0a3e1c1a439cdf312410abe43982ae85c739bc33c82e280033e047708ef51ebe3db40008e5c90e727cc4ec83f9137d212e18a919c83f707ec6d1484992be084c4c2482b84763292322c64522aa073c13a463f955a409a019c0330c7d1f7e83491dc8fbb0d6412b837906a51f2629a9039185e118a1f6c05707da12e442447bf9d8a35b4231805714651e6e4ba89f5133a08ec59f47878ed60c9e7cb83268edf2abc7c0476d9d323bec0c68e628d870d34361476b9e5e1dac28b8f308ed72fa4798476580ca1e1a3b1c219043628a2125c24b06351d8623c810d123d1d7627b90c08e8718843748e29041a400458c82bd048a294a38ac4651e051c1e72b862c8913326422c8f0281d703ac01842bb83c613e41b082550576122237ac36d12f51b8e48c810d14f51b5e8348d70853f132428141e1853e07840614587843e08ec65b443b8576087211dd11713dd026e00c8027005a161c11d843b007a026c85685b516420bea11dc6af239208ea2c3c61f00f602dc85585868d9b12f44d8432f8c423f848cb41838c060cbc0c186f48d8f17e417f905d20c90ade29a8601227a35fc06082b720464052358ce5b0541093e388907f049e1bb2354c20d027d1a860f2814a8cfb18142f3861f00e20b945ed467b897a19b2338c6f70daa1ba40bf465784361f722c7c58f0cf9193680685048c972b7458d8937156e059e0b38eea83cb0cd40f28fbe8c17249450489308be7086c10c802e8be32e1c1ab45ef86ca1f241ab45bba18643222c5c9af06d626722c0c9f3137e23fc44389d88aff3efc1af80d48ac3014456f425f840e097a2a2c4050741144e0bb87a90b9a0d5205ec3d7017914361c0803c8967046c8604003819e0a54001410186960402254cbb9074112664fe84a4892f05ec5f484ee84bb05f412e4209931e26cc4de88ef041226d2247c8fd11d623d44738eab11d10a2e64991bd051510ce4f989f50a5e10ca242cb13015e24fa23ec9bf139a27644ba847710e50c7e3028ec51ada14d40f6831f0ed903ae1f080eb2071115e8718feb069d0e7e1af839f01a910e62ee8ef115d1035606a829685af0b5c2f142438ce2090c41a443393b2278400e89f48253329c0948615171110562d185990f050f7e3028ec51ada0a9402b8ef8816b11fc5ca8bc907be2dec05a43c9840642a481c43c597fa03aa1ddc10d1399) (q (ReplayFast.packedGroup 6 0x1b4c21689d0842f274423b837b0c8e0f3436588190aa908260e8815d03560cd4101c4bd07023eca0fcca9303cf168c50441d182ba269c1b6898283632a441b68afc83570b1411f811f13d2186c30b85d50ba2154481c81ab03a206c401b81e591b6076e13b83010b6907461c0883106b6072e1288f0b0eb106c63b789e4835710641e4418b85a211bc0c541a3802a1164168835f1f7e1ce45ee84e08343326422c877d09123efa0aec54102ba0ccc4f4415da1fa057464c85a11726231c7df415d85a205740c5c48901d2326422c90fd036205ee15980c282bb1504304848903c904e62978a6482630cb42a0412f8b2e3b3a08ec20d23f1044e0329184820b41ec05f40f38ac2124a05fc66d015f3b14231841907720adc6b6409f86be0b440fc406f9a7e103c69b4069840241cc14340538ce21882000c46d000201742dd84f100de179c029802b0032185435f849318fe429a029c00109e201742dd84e7015e0f1c801806f00d2179c2388517020a014c63f80f280a701a400085bb09e2017427380af0a2e11c408284ff20460f1c801816300de014c04f80bf074228e41d840bf93660df4842805d0bce02fc1e690390ba2413c4df40bf8bee02fa082c3fd0af902fe05f8f6101e720740ac40bf817e0af42da85a10f05027e037800109e2017435285bb09ce145c05783c702c6179c2ba861d00d2027c2518d3917920d641a38179020e0f348518b9f173a15442f18335041a17ac33680f30b6a1684390863081e70af40798963186a23b2079d13f12be03cc08290d122b21e2a082cc35122903ce61a8916817f02fc507913f13ed02fe05f913f186a244205fcc35124d02d651383b71a2102be00084f100ba01bc2f38069015e31fc23885bb09ce152440e8517002a01ec8df40af80020174037805309e216ec27383c70a2e058c05785d10c0615440b09039079a02d40838cf3166d02d616388fe815f0004278805d0d4a16ec27385170c3a02d4057805308f902be00084f1209e3b1c28b824280df179c000857505da0274034846d08d611c40188fe700ba3acc1e3851708a2068468183fd02b1000e7d88f6f1bbe3eac79d844d0005017623f8ccc80a7044c002800109e2179c2ba805320723fdc02e85370bba3b1405290c909ce17b423684710a2e0ff42a2811c80bb40e429c85d10bbe3b142f3835f18fe09fc141811f180216d436e832a80a7001402b80530bce0004278846d2066483c666812f02f631fc10e4053800211fc5288001000a11fc10680a50bce15d430e815d0a9a014c1a385e30bd618344078769020e15c2029c00100a6145c04f405388060002027cb2b062a047a00ec3d113650006236801d009e173c25b85d12072483c0b08001015e0f342a8820d0bd6175466684c30bce0cd410e901107ee014c052805d22ce253475e8b3880bb029430887670e361da4388822f18c2165c0938b1120ee2d1a029c5e7009e173c2e88551003a12dc2369039241e058410e83f7000202bc26183350baa333480883cd041a27cc47f8ebd167612bc5a54001803a130c236804f01e600c42e785d5096e333480885d10aa240e4819816107d6014c907820d0bd606ac03485e7050602fc2d0866b185205f40828bff02ae01745c891231e8a182c03780a5119e09fc0004105803a11b402784b701fb174468f40bf81e611b43b5801d0986013c2e785d5096e333480885d10aa240e40b083eb077217ac2f385b50a3a0c9c31689f304fe04c405f40f3803a12dc261846d009e17442a89039206606ac034803117fe04b40ab405380d203f2027c46d003a12dc034804f0aa240e40b0920f07d6014c07980fd90a2429a079c0af065a026a029c01d08da013c02980f3096e333426181ab22f60bec2f385e306060cd2079c01d096e11b4027903900a6342401e84c3199a179c2f18335060a0a9428e801d0986154425b846d2072483c0b0821d041a233c13f85b50b4210cc16c866880a7013c81c801d096e11b40b09033241e34242a884c3035601a42f38053007a00c45ff8157215e087403788cf050a09fc13d805d000202943fe406f8a3a0072029c04f2072007425b846d0aa23334261846d206606ac03485e711be2ffc0eb815701fa178a027c01d096e11b42eb8539009e124c02984f905ea0872029c5350a720a0c236801d0bae013c0d5805300d201bc8578157015e179c2ef84c3066a489c863834500e502be25b84930bce08741af807280a7007425b846d009e124c29c8069029a014c00e814d026a179c236804f0a6a080c0e880af0396047a057c01d029a041c25b846d092608342618ab11d6a2cec5a58951085e3e32037c01d096e11b40278493041a175c2f385df17b614d410185390a6e149466684c3035601a403780f3005e200408f89f312d602bc5898b1b126e1d8453a40af90d202bc2428919128e0f4416d837a81e714d410181d10bbe006c09c80f30c221da483f801b0116041443082f706aa060642b87a08273021c44a80af0f8504160438dfb2416062a037c5d70bbe124c0e885390a6e3334082802f00de021c87e8dfb1bee062a082c1050282014e428821c809f14d429c85df003a130c0d58069002a04e42aa821b00a60a0c46f81810346013c1ac8752809f068c03481ab003a130c2ef8539002a04e42aa821b00a614d41418013009e) (ReplayFast.packedGroup 6 0x20c408880d068217dc40b42618dd222dc2cc862084bf097c01e85e500fe4574339870904c6139458b860107821fec1e3803d04c613d48ae81a51409097e01e83b104be09840608daa876302040418eda860f0cc476a403d807a01fc0428307085a39aa183c30700fe00f4041842d1c950c1e18383b104c610b401e808100fe3892216c3b10a050c1e1d88503060e021403f8e6b007b00f462b836317c62d4421684470866165c2cd88d6886710ec219444798ae2f8c04b8081010a020c1838ed904fa340c24984210aa910ee042807f08762b2c44d443b8102021403f84d10e521c2c3978447187e0f5c4514433810222fc90a889e885b0d8c5a8803d18ae2f8c219842d08761de4228c597118910ee040808509a21cb4374843b198a213a21dc081010a1344395878f0e5a1ba40418ceb18d621544148b290c06418c429443381020214041887b117a26544e2905319d510b604080830dbe10b443c8ceb10b510b63918081010a134220ac5971b9100f60d3803c876f13e41db803d807a0fca1e3ce431ce6158c7334263a236425a01ecc5722b6187430f83c70d86098c01e80c122650f1e62b80850106338c4198ce6876f021403f8083076e315c8ae8be10cee338a1dbc13708da130c07c835d16fe10541db866d078d105604080831022100640b880d101217fc1a043c786ba214c42c808100fe1fec20383f91cca069477243b78102020c634821300021fca09bc137100a09de2618434842f432c62b4137842e0edc09b88c9010202142688723078e1de209bc137086a12f444d84c5111609dc4544137886a12f42628081010a04dc44b801d1f8104de1998435098a12f4200872d0dd2331420a83590e4a1ccc040813714ed105620087270e3e215442c885310c620dc3fd44018102021461e8fdd112d0ede10b88d3117a22bc23d8081010a134c39686e9198a26540c1883f115e17e421a8081010a11ec26a87270e261c7c26284bd095a223c4e283f9206a3bf43fd83cd1d8a233210bc08100fe085c2f28435076e131425e88af111e271405487b318ea415469143b7876e10d42f28401097e02a420184c50f5a09dc3d3440389ea13cc3d5440186b2433c2008333112e0e9c2cb88a2880310d4040807f021a31d43488713092a353c262801c876f0edc040808500fe020c200899511a21ecc66286e50dce1cbc34a8593187e31d43fd88cd138a1a9c42381f888030214041840110d63a6c42f8847105217e41998d2703f215043fd84151019100666286e11969085e30e82170f8213d4471840110de3314372872f187e15ec46c4401842e1f0427a8081010a081c0bb87dd0cb23d842758c6d08ba18ca10bc08100fe100441284030c421bec71886970e1a22940c982170f49100e2cf882488030fac12688a487d7020403f8e31078f165c4714217879a021410b43b78bca02a21d8c4f50c3a0fca1d6c61f0a190e8e49b8a7515ba117c58f4115822a0562166c73f059a0d4a1d0c2d10afd0e664d788ff039e27a21cbc4610ead0e562fd85ff130d0df620290a90d15012614780490b950d961b08a12868f04fc000821e868b029409f820d065e165c2cd8b5e84f709ec4c143278daa16fa189d1611329061e651818722e10c1e30f83f3031e13d45ba430186c64512174c1770c7d0b1e2938398856f40047148621057a08343748f11050d0abe0fc82a380020682142c2130b3a38a213dc979039e23a202bc4bd04f63b141e68cb50e221c9481a805720f607e202bc7e31d8a35b402b85350c02179423484190f92082414d88b3140109ee83d84bd04f617dc65a871120da0a1423b9035079a40e429285d10ebe418c16d8123226a261a142c97d06da268213dc4c5066612f430b854101f909de1e88a2084bb0ba4332422f88ba063a10bc59f1951082629e8bae83d3171c86586250c46456c21d82810691077e30281e8812b0d8c04a416d89f2200c259415f8666130c0b64123845e082410589b3136211dc091916f1371048e0af89b7136226cc23b825d131e0b7411782090bee048c4cf82a1125a1e2a091c5f708ee0d8419981dd07520ebc1b38ff30246149406e822107fa154a0afc22f03be09744c7822f04122dfc261897b06e6057c13b836106c6267c4b291f90426085a13bc4c316fe13e40db804501f22e748a5824682bf25ec12e898f0412058c801915702be1ba4199879118d6267a12ec22f0412187c1ae80f9136e26cc12e906d045e0d7410483670dea284c4cf425da0f60822121c381046b187404d85d8845f0824117907b12f508be4778235136e08bc22f899e846b08bc4cf88ef04122dfc4bd86f5046a26c468e8dea846b08bc4cf820916fe1bd44bd8d9104122dfc4bd822f133e1bd426188ef020e33cc4da82a3136508be104822f098626cc4db88ef046a26c408690611a9d08d6117820909161b32117c4350411085e00089b8841326fc09f820d137a0294101c597065d07462f680650fb506ae0ae81d1035607e67628d6d08c60ee415b41d1932a418c2e885eb0c021544106820303a207e453141d183a2279a101ca9116fa07462cb8cfc835707440ae81ab066a2fa4104820315222d642ff815d15fa26544e28477125a1bc43c591930b6a0af48db420997d208244e282170bf617f453e4217932a383410b85250aa240e410683cd22c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8584075800e42ca019c535207201d41f282091ada087430280c71ada07b40eb801b00ea243429a83dd07ca2dec808820900ee179c07b88b303e2040c2ab80a106b60d54483915304fa3dac6ea8f9100663e62050c3dd018e006c1f28b7b0c0a179c29a8075041235b40f681d700b608e4808807701fe0b5c07b819d084a0e0c0ee839e80eb0ffc063801b0c0a179c29a84191ada07b40eb83dd07ca2dec80880a1170a01d4059832305721072063c5350aa214d40f9805b1f260764205855708b6375c22c8ec523d23e6c82587050cc2039c04380c71cb9039e0f98f930816155c0ec84591d8a47a47cd904b0e0240841f283dd0a6a082468a85e7170a039c5d141f38a6a07ca050c0ff0141039e17c80e701fe040c75886b51dc108962a88d6d0a720a0a0bec2ad047904de2328506820b20c428340e98b3a0b9a024c045009102a625a8434814f084c26d4085858a06747a282cb0b69020e052860d0ed241fc8b08081a2b22b1203fce13014e09ac787407d9f421fac7cf404fa18e05f400a82cc806b1cd44f940078152001c01a8389023e013c040808302261da43708ceb10d60b94392868f11ae179c052807d010a001400088d109a2317446287bd02ee227417682cf1dc20c343b1404f800e00d41c481d1023d00d60038a07020a1da401a80e9009e09343f9874f0d7a01fc0418c3f0c922082027c6e10d1e013c054d16d000d013e003807d0102021403f80830152227c63a87b509ea05dc7b08bd10c7617346368c5908ba39246da804f04fa1a8a074c7690e4a1d3c003916d0102020c45f88d71fde16f409740a9998a217a01ac0a9006a04dc11280e904ba001c002800104be09f404f425f8bce3d84130825f0531098626b818e84bf001c05285e71ec2021403f84dd1cd9097600380a5000a01f4040807f08de1e2449581791c4d03a600382d10c1201f4074803106f21422112c769000e0014106872520fe0204042918f107243ec26941a7800213f209bc0070b1e04dc0fd8004826f001c052808501063d9201ac007000a0ddc7c18359006a3f6a054c5e70ed21c943478081010a01fc0d3822506be134442d80a9219e04da112c007000a203435e807f0106083411241a78ed21b84662413790aa31d43cf4105800e04fc10681370ed2001c42e8104826f456444141058c2201944164007800e04dc3eb4007820a1f1c130807f0106097c13181c9039e1fb4003869303a6000432487f2800f1f34130808100fe001c63a87e0800f069c1308007010201fc12e8d1b020e1ee2131c261010201fc0c8825f0f9a1a448248263041a463a131c6912092097c3e68261034e37ac8c887e112661fca130c0070f2d09760c9810704b904161308263020a020445e8085056a135445742b584c2098c39586fb0b2e2342131c1050102021404182630eaa1cac6cd8001082a041404280831d3622fa131c1a7020a098c6cd8001010202140418c3f0b2622fc3fd8c3d0c023b1c44f4263834e0214041872b0002098c2c989f90ff5098e58388d684c304140038081010a09843d784d10e561bec2cb87bc84c30414040808504c2317434686970e461344228862084c3041409b8081010a21e4268872b0df6165c441425fa0f6069a10bc4f1140904163ff8105042e02140418cc504be3a6c42f425f842e04146628137109e097c00089950b2e0982082c21704be069c04280830dca1b9c3978695187e164c3fd8263020a217a131c1a70c0204dc040807f18ea098c43e889f18ba3b1c46642638102020c131425f800e020404280830f3e1ef412f86e50e5e30fc2c987b50ff6098e6b6820d18d1097e00381370102020c3cf8ceb0f45085e12f835b034e001c10b82630f7a281427888d118ba1a3c65a426386b6098c2cb81a7000e085c040807f140a13c427987b31c622712131c00706b6069c10b80850106165c13087ad140a45a420187fb196a1c447649177079a3b143da42619976317212fc35b000e04dc040807f0f46220c2cb90cf1c6221d20d3c0070f8204dc44281a711a6317434b8aa111c5069e00088d9000e1f0404181a71a5620920d3c25f114a17a40d388c909e2000446c8081010631fc1a1886e84bf001c1f587c0834f001c3e0808100fe13240d3872d0d2e064c0c881070392097463a88a484bb13dc25b875d106a1a0421b852317f60a620d3c081238222e201ec2ed0fb1001e4028137076e00f41038006834b05cc12e40078fae069400387d3066202140418f5919260dac7bd41a5800e00f4040808500fe0eb41c0825f04c220a41b68ee31cc206940d380850106233c42f91a31c6621aa130c00704be0e041d68081010a01fc1b58ee31cc206940d38a0484bf020413040078102001c12f8261909e20b48ab91ad0d65097e01e800704be1f4c0408083068231a42fa85f9041a084c3fd8d6d1085097e04080830801001e3eb803d000e097c2718c5704c21e2c3e982a10fcd098630185e50102021404186e10e4a33ac268885b09be2c5a003c7d704be138c0408083000e09841c0882906da3b5a130c08101060c1a003c08101060d041b585f50bf217dc76b838107060ad476a8ed10616001c752425f8106097c130884f04c60e04414836d1ec5098e1988f5c84c3020c04082610bee0d043eb426190ee00f404182630102098467542638102) (ReplayFast.packedGroup 6 0x420c486405980660c3c18483051ada116c29a820d1d8a0f340b0860500e200042f3803100ce192c05182fb03be131c02c81590cf22bcc13c40a38b163eda033c8b30d5a019a019c53502c218146b68ec5000200cc152803108b63e840eb80330c0a14d42f3801b03be131c02c80a311661d1a056c09d006a0cd408f8051070242347bf4067914e3af43e14035806a01460008be8806b027401a85512072014403380ad054a180430291a7023e08342b685a1131636744d740ad806a01440339039079a15441ad809d00020f24056811f018e032430a80ef03b62f0c1a782cb0baa413c0f98001023e03bc10681f101fd03be19a84c71ca627ca064c35b02c215440ed873e818f02740568051145620c4060c00108e502b602880352072154430f80010bce0b9405680c10c2a0ef41df91ab17220c3401884c70242056a060c2e507f6058481c855106b6187c04e80010bce17cc060835502e6040c07d80f50caa04dc16985aa8183076c2a840ad85ca00d40f2855080cf0d6c1628067047e0b9422b406782c240e41ad82c500ce40bc100834f0e7e0ee42ed406782c240e416283fb0cf9014601a903907ba15441ad809d00a2019c32b893b0a121a241c2406780a200d40008ca7018d014601a835b20720f740b0809d0c7a2e1c3c48173204e095c28440358bbe14d401a88db03b6174429b80350182187c2f385350bba177c46d825700a202b4033912106b63c2c3c48179033e03d407d809d0efe069c19a83690dc63a5a028c5df0a6a00d406080c9013a174429b861f0bce177446d8257015a019c028907b209e12f40008bc3057a015c0c080e701de3e8c4794067813a047c0cf86570009014604e8405058a000429f80670436155402583e700a2131c7eb82e31bf9019e4f9840506b6019c195833513b231bc1d140c98a6e14d406085df006a236c12b835b0ba2177430f82c5013a00042f380ad0192019c195811f13d2413c0ed84bd09250326000821b000a032482789e88193000410d855507ce27141e684c720f6000447b819905b60602060c5df006a44840b1835b1e1614dc2e885dd058a02740008cbd0cce05cc10d80970f120f142aa828f00620f3483d904f018203244e28b4d1126414438740c981ce0db40c040c180020af42aa83cd0062027406081d90192039e02b89a2819340041c686f10e222a92060c9c5169a1c6437b838d134d02de000820509f900d604e818b106202dc1ad85df1e1614dc2ee818f20f6030401a84ef02f20d342f9828d18521552060c35b0bbe3c2c2ee8031034a1e2201ac5e718fe0d6c2ef8f0b000200d409484fc806b174430f85e70a6a17740c580c1015a0274418907b016e0d9c29b8001080a039c26380c9211200d2073c09d016e00040f585e718fe20c429b85df08b216d40738641052213f20c5c53506b6177c0e540ff81de3af407f88f282cf165c58641438bea079a09bc3fd03d6055a08cc5971702194458640c98b6603240008ad0819304a460786fc818f179c27e8c7e80cb168406380650d6d031e04e85a1041a031c498892506d6458465f86ca818f027400080c716762b1c5b680c915f1031e106809d018e26840b38aba818f02742d0820d021a0bdc36586d31fd21c5c08c83cd1d8a18da04ec131018e0abc2f3835f026e326415982d1018e00c40ff827d058218b422c8001013a068427e84730c9a3b1424d80df210619e40914137847a031e87e878908de0b1464c80150056116406385790dde116404e835f0bce068c38340c79932116487e8789002a0b14237809d05a20d7c15980c703c22cac0a1818a818f0acc00085e720de0b0431684fd181e16c204ec35f21fa027409b893b0a12000404f8541065a04dc1ce8c99013a0934000825d043235b412a8247008a17742438553025a031a10cc1371872326412690fd0002086c10c88b1048e14d42d68d091015091e09b8c390e2a13bc2298f02826f02741d090fd0002091c3c485bb1932121c1598bd9026e13ba123c14b065a091c12ec24d0f7e0a8a123c2d100021a84568423d8002027a11cd0570f1631aa10ec065065d07ce10682bd1356184c4c341f181ee0f3407381ed000225dc35c835d074a21fc16c85d5209e03bc0c089cf0bfa204c29789ad13ae1f7c4f340f781ce07b481c85d70bbe03dc315834f12ed07b620390ff0002091c09185b70b661e4c1e687f917c6120c3f4831681ef0bd43a580f683b303bc68141a786b6187c0d38a04838f058c42040e9842603a20cec5970f050606000897f00ae260a07fc00100ae23da07bc7930b6903be00089c500ae2702073c62f04421552038c0f722be03fc6b682190a6a039c03880ef02261da483f91610bce1814032860905e20bdc16c81811166000426385031fad01c607783df02261da483f8535000a08348b0819d0bce181410c843900e2188c8dd85e2833b01948b3886c80e3001410c80f7041a044c3b4907f00ca10e403890cb1d8a18546ac849d100217ca07bc60901de00c2038c5350bce181403880f70bc503fe07783de81ef178416c879d094d03be29a9039079a001460781130ed241fc10682f10b821c4403286ed091a049c000903f1389039e10d800480b3179c02c40c78eea2cca003c007038d008600380208157001c05540b3800e03ba050c0070c85003e003800e80ef)) (q (ReplayFast.packedGroup 6 0xe4089811e810704fc4a781cf0d622d52037c001158100e6041803900de27843b283670199020e01c806f13c21d941b380831de63e0c85786851dd9020e03789e10bda1aa4041406f908e00e6037803900ff45b454380a5054d01be037803980722782037c09d027e08342f680a5225a27ec4268a8a8073000c01c806f169e2a1c530894880df31e40018b34807331e44e183331a4e048c1ea803903320b6c4c0403992820ce441b894a804b000c5a74011807201bc008808b02aa116c03f841f004900460458039084e01fc03780390022179c31485e5013232c4012823b050e0804544814f065a021c4d740998116107c01c40259996355c2e485c50bca34ec2b78024811700e4008862901320cfc0454099a29e00e2045c03900de0554658807f0bce179411d40878022348467c838b192901fe052806f007205546ab406f807201bc2138d0c80df01bc2f285e9098e3432037c5e70bca17a423681231a260fa468280a50e9900e6037846d17d200e2037c06f177a00e428b86f880df00e403f806f08c2361203fc1230bce17a41f487f10072179428b84c680df179c2f483e90116048a01cc0391782357c09185e70bd2104c03740399a1e2f040088d53084216d467d8d331abe00e400d865f0d92054c64b875b1a4a0ae4284406f87d234ca036c0e316f100962ae89f2802316cc012807f0bce17940088627178a1f946ab4011804a01fc2f385e51d7e01b45e280a50022087c11d8b9a80db0374747402580da009403f85e70b921714561840708aa00b400885b30ad60aa43578793144602ba036c07f0246179c2f483e900da021c037408b9a62104c6ab4087810e02645da4087881a10445d8407f80fe009631485cd1e16021c009808b004a441c84c826d065a004c0458025010e441c2f38e89027e028a03fc0e517aa02c405685e500fe00442048bcb24663afc1f789f280ff004403f40b188da179c8b68ae313c502be19682c9014502b605680a51aae130406b8d5e815b11b42f38011043e179411d8be91965028e2f385e5043e20aa042c0e103d501fe2f385e50b0d01f608687b880e319c45d34067875a026c87b923c80cb10bc268405d8a6614c432d800e80b7055403e40599c2601fc4708e4e80af3d04287404f850204fa01ec3610336427a011c5971531000e028802318f2000c69383330079008e83d80010006008c40a80bf21fe008c0018a112132102426290630b76340c2ea85d1214e207c0b090390e9607ec3ab8b851f66013c39a803a809f340c85390e90be20d3c315804e8047008c00185b520f602fc22c800117ca19bc1038f030cd6063c12883570c56013c2628ad0809f340c827881f0ba634d2011c00320f602fc011833318f2349c01ec0fd0c2d008e83d803d098a008a01ec5b508b2000401e4023870222b2001c001013a00d4001804f0bae174429a8617010a0cc48318023159215341bf80f71785013e04e805b0006174402b904e80471554162836317c603ca001c0030aa2008c13f907b0b6a116400081f9007b2b242d840038aa2008c13f85b50b4240e4851908306c600d404e83cd058a0814210866d209e0a0c30185bb00060162011c09d207200d4011803d009e0174831881b0f1216ec2e980010842428c237806500a213ba032cc0101ea285202ec00100ba34248198496809f00f4011800109fa0274011907b009e00d41218a04809f418c05b8320807b00f41908542807b40e424d866d004600d4102849f06fa413c301809d0d0202141c090cf000241f4027883d0aa200f401a809d07020834702860f1c51008e01a80012072019483d8b51013a154410682c50a0616ec038866d0506019c1ee80a3004607f43fa85a10cda0f3485185b3000627544eb89a302862642001c381015a000c7da40ad87361c0a051c6830f11019e336806680e341ec26280af00cf40e4851809d070200040428bc3059607c401d81ec80cb45cc604405b806a000403240598002016c02c8065a0f606aa02dc09d154e24a402d820d0aaa0f3409e89331341016e04e8aed0b2e38a45534059807a027416e80590c32083402b8d0280b30b7402c81cf06d60e3c32786f1041a41fc54a8933024d01662cb894480af015c07389d718a623ca01ec035007a165c4cd403d806a0004019c7811329009e01a809d0002009c0b3805906d6165c4ab8118804f00d405682c5004e00cc01e84390c421ba402d90f51c52041c10685510aaa177c2e883e7173e2004095816319460d9c112832a80b72afc877921080b3165c569403d806a027401989f30bea00f456990ef033900f601e81670b2e0dac5b2895d11422d2a01ec6ed0c4243d437886d50dd2007c0bf836b0ffa0ada013c027017602c406040278066009c05d8171058a008c009817d013a02e40568051006a00f481c85df0ba201642148383079d016605c8383244d00f600d84211fad00ce0568051006a0b142f385351d8a35b4038860502c20f34106803300b615ac152841b083216b46078ecb007a019403385e105360224277403d881614d41348265030a00f4043801b1fc900f65c5831e80670274162803500a202b401986050a6a09a476285e7060a0c2402c8469181e028c0638e0f0079031e82685e30f761422051c035015a01c46b6820d1d8a0f3429a81610c0a0b142f3806700ca) (q (ReplayFast.packedGroup 6 0x1d41068103006a03f406e80a300da0d5406d80970e790376002865d0109036e01a82eb0445035e00681a50b0a3fca06ac00d006a03f4051835b204e058c0d2858881830d9c17290270c4240040b1869702b6007c0c94085810a2712051c0a3006a00f41b380fd057a400409440a38206091401a8005188a070204fc035000a040c04dc245108902164d08391023102060938319025101d61ad80bf127600f41c282e5144901b60368081007a435415e836700ea021401a8005007a040c06685952002268405189a2810301b401e91bc80db020401e838100da0c0c186809b0182053c04f80e308da11ac2908b7902460a5c31285b501ba070c11340c180da053c0c28081007a035c1b1828b200e0bec063408186b6020205cc00101c6142401881ea813f000404dc03d013501b601e806d0137038c0f583630103446411385b480db020406d846d08d601b41fe828914a62242040c46d08d614842da8123044e1edc040407586b602e201ec35f007a013c87e82d11932460c235847102f500f6034809d007a076400282d10206044c2948c99013e2b442d0824501b216343a8825480d304c4126835f03f213dc1d980c1020600f416a809b001a0d7c168838904ca43641948069008a48ec0eb846706ea159c1ce829500c210c4898824b00e9030e0938143037604da01ecc9901860d7c16884691e063efc01e866f01a900f61af803d016e06b45c790be818711bc64c85af21fa11a406141f982ea03cc0bcc103000a04be2ca8780819b033408180f3000a165409786b903f205e40cc81bb134507e61b181f9011606720fcc31902c2071e15090570f1504be08180f3000a03341b18595025e071c0458032838f16540d9c781031504be0798103000a165429480cd025e132c33a800c825f0d8c08189a30dd61de439787230116067417284cb001a06cc09781c709a103ce013836301e5001600289ee81af001406b4027800a009a0fac005077507ce0028398816b001405a41f1800a1e6a0f6c0050dc507a600289f283cf001411d41e5800a162a0f0c0051205076e002911683b300143cc41d1800a208a0e5c0050ff906de002908c803f001400f41b3800a1d220d5c00523bd069e00290ee834b00141ec41a3800a47920d0c0051175067e0028a82833b001455f419b800a2d720ccc0051565062e0028b008303001447f417f800a254a0bec005121505e60028a6a82eb00144f44173800a289a0b8c005147905b60028a1a82cf00145064161800a29620afc00515750576002887082b700144984153800a24920a1c005133904fe0028a2e826f00144ec412b800a25d2094c005135d049e002898a824300144a3411f800a273208cc005127d044e0028112822f1f543ae4113813a26ea081c00513e903fe2bb812281fb00144dd40fb800a00041eb89ee81ef05d400640f588fe0032058c61f05ca02c2079ce4701d5021e2a28122800b2b8c043800522da07444f64005800248ac8b689e3010e044c3b4907f000a083401a8312810f03cc08f815d0002021a079c34712da3a4c4c140ef94be0032066c03d17c50316273800c81772a5c6358b02807b013c1b0861f0c3a188c01e82d1050e077408b83ab075e0ca461c8505018a06d201ec62306c2077405d81dd0c3a187c0278361022e0eac194850505f60774311861d0c3e0d8401e827d075e05240da915b013a226205dc28103d206da027c1e309f20d840af816d08da02740668799010e08c402780ba819b0274236816d07d2033415d80450a9d039e3c8863481af1ff406b40e587a2048a070c3d3024500460088bb881bb004425440d780221ea2066c01107ed03260088310818f00443d840c180223d8205fc011146d02ee008834880e70044039400b8022002a05cc011201d02de008862c816300442f140af9b2a3bbc42440ad868a2762052d1b704ce0cf2007c1b3001d01de0688076810f45b4052813f041a44b41018a988107000431340818d9e3e7a006c083134a02bc040800d06c2021c63c8a13138a2c9c1b3906c810f02b409183d109160204006836103ba0ccc1d7808707d20b4410f89db23a63c5a057c08102be0032056c0811a4e020c4d240a3a2c635048bb408381460c642cd80828147020483d898081330b6c1b6864e81170dac15b408780060202041c0810006276a040c9df224e278203fc59b007323041938ba6804b0f4c040400d801a00e403f802513c22dfc18c8980810311b4091407f804a01fc006859b010101fe001859b13b501be1ea8122804b0094037912716dd01be03f811300de020c3b4824f15362ce2041c02500fe044c3b49057129101fe006800100fd01be8b6800d0002003427b801100fe044c3b4907f001a04fc106821d22c207d463f806e810300045b84057802231fa012c001001b00e402b8003010225245b3800d08be2a1a006c00316ce073c2808b35004a0434006408180ae41ec2cd88f50072188437b808106322a12040d1b3130100e601c89a480af00e402b8af90072047c0e88af680af00e402b8b6d023e07445b5405793c2020c02b8081006a00e408f81130ed2449c7a98a34810300e408f811301021da202bc039023e044c3b486ed014a021c2ca894d039e015a043c039023e044c3b8873720ce2522041c083041a021c714859716ed021e8b086d50ee6) (ReplayFast.packedGroup 6 0x2c405b408d811a02ea058c4f900ca0d7405f80b10186178400680bb1c8a006486f90ea818702c41ae8351204e0ac451240bf800a040c05f835d085e3c4c1098e9b20920bc412285c105b2146205fc0b700ca040c000800503ce197450b8172817302fc05bc20700cb00d400281030a52019405180b106ba166c03683510bc202ec2158cd280cb019401a800506ba040c2cd806d085e14a4669406582c6040c01a80050b363fec032408f8236113c08181a908ea133407a404f811e013c13b809d83ea0602027c4f9020e078c1b081b5009e05bc86f8015213602da047c107022d020e2b481e8810331e483e401b803619ec011403180f6031200dc3cd004600c4041842107c6105c23680050036166c040803d02563a1c0c086b9064a0824061408188da05d42cd801b0252020407582090649020e01880050106023c1e6809d142e040204ec4f70b36015c09b81e5226d023e002859b143a04a41e6817501d601fc224818509f608340f3808f0396059405b409982c602ea041c031007a079c00283cd007a04ac2ce88c10a52040a018d0a300460f340008c0f00622b24041803d0201020e6b6820d181e00c4000801b025202e40f9831b03be02640934023813a008c041817481ab3a1c0b8409d804603e406a8627020a027409441058c4e00c41e6810182563a1c0c040d5804607a41e683e1000a149c08081d101a9040607c8023007a04a207cc023079a03e4313803103023a1c079812a81f3008c04183cd07c2001403f80eb019a079a075c59b071207cc82f402381060f3401180eb084203e411c84350202082c2cd843511da112482f818d1ddd040611c89a681f303ac21084350006008c041820b13c626a422f88f881d7008c04180df81be03fc4f28c791356117c10588fa81bf000c4f180df18f226a206fc45f041623e2011c5010006008c21a84b901c5008e0418003041625e44c180df1226073c011905e81bf09ec73d40a981ea01ec251408388da020c0548ec70bd6180c06f800101c7261c07f898481bf000406e80ff13da26a42cb8dba81bb27ac2cd83191355036e207812281af0fe409140d3899210f2006c4e9001902ee276800c816305dc00640a389ea003203dc4f3001901e6278800c80e71874006406b800603aa02dc6ed0845016629a8605016101262cb8102808b0f7c0d381b90f0500be0be81cf02d9005e4ea8969058e274a004c017009200bc83d8003008a16840048059209e17ac4d589eb130e25c41b6859d21390166261806a801301142d080030012109c02d84c3024615dc02c86d713c500260228009002e413c2f585a1005e41ec0018079099d01662bb89d2801341ec06f8049008a40a402c800907f2048c23680731af22c847da855d1e7501ce7a4855d1fad0026022805920f6005c024800900e6230c7d6407381be0124004804500b2116400d80731e063eca039cb211f55016606f861b0292428c82785d3094a005c0248009005e41ec001805908da048c1fe826f07f23c7c039827480b341ec00b904f0ba6175422c804917d225dc128897706ce1684315866f031e0d5c27381630a5a0032022c049001241ec022805908da35ac5f4873480f3268c1b6897e80b341ec024804500b2186c0a490a3209e174c25280030bd6005c01791a3223a048c82785eb000601cc4d08195134501ce1b683f11309016600480df084e055403d80d30f0d01263368155106d011600b89ab005e25c483d898706da000c4f5859d13aa0e5488e4017805e41ec06f8435084e0554091807b07fa01142618837002e002411f804900b601643c389d5133227944c3837320d9016600185a10b66096c02c806b0aee25ba035c9d50dae2792024c43502aa41ec06f842700f6005c41b823f001205441ac83af075216cc1b384c30f0e275483689e4805f004c2a081550869004e851907b005e109c0aa8837001243fc06f83fd00260d6c022828f0b66187c039847310621e1c03c80dc805f037c30d81492146413c2e984a520f619b487f80090026015c1ad861f0006053c0178045009216cc051806b08e6416c4188fb30cda43fc39a807983623a844f8406b8a2a085c07c800d00d601e423d883b02c61cd44f8842f1fde1db439582330f1e02ea03cc9d51c5e10bc4eb406b91e61cd44ad89550466051a017d07b01be19b482785d52146004c1ad800900ae11a403c802f04a228442da402f86b61754785834f0e72096405183cb005d004e009842708da41ec234838112ee141c7d94013a0f6428c00180df00f60ff4022801700260064023867f01b60b2c2d9806b01c6126406b40e38ada0e0402d815501ba151c01d40d780d615b41c080d7087e3eca06ec12300b605544448f7881b70cec2da40d78246160c38181110085028681080a081ab079c46040c1932a455471440278006009a051c26102d5025e16e82db02c101d648d808680db01b403a81f880db00d407e803d06b6028c0368287051a023c16582d3057a265c03a8097018221fc08285e10696063c27740c1862a030411782e8812f040c01a80050a5203f401e835b014601b4143828d011e0b2c15e8367012e21fc060835b01460d9c01a8103000a14a404b902700da0c0402b409785b20b9406b406d807a0d9c03a820d020600d407e80dd01460d6c289806d02020352036c03d06ce)))) (q (q (ReplayFast.packedGroup 6 0x1ec315843500260a7415e904f0baa180c0008435020e00843368075063a00b4026801f0031008647c89a913c641044c2401f8b36000421a801f095e26b200fd1af00b6262200cc0dd130d005630d8000801b000400c800d0cda0f8c25280471235003600a84a5008e003200ac001179213ec27b8015093e012c040904f0c062582006c001003201543368086800b000c000c001000a03cc0134001806600340b680050b3e00040d9400d800a0004006801f0346009c07a807b0dd61bb4385873300421e04028817f079a02440778445020e10ac04c8d18804305f48338170803f0034013807b01ea007c0358004803f0224046400d834600340f491c50205003600680050ef23fa400f8c6b033e016423a80c2803f11ec061400d80660014013800d033a17dc3c1911d036e069c6078044801b0014013836b0ae60684029806b024100160568005016203f403285730285001600f800501fa00340f38048801b003400280fd026e019423d85890ef21c6c2fb8021096203b43918fdd004a0dc41b6805f0c421b54109910100720bc402083b505be02840924025807a007e019801f01fa009489b806d03390096019801f01fa01943bc8723001a018c012400d81fa01c40178033003e009c006806880e3009c03c802f804e03d40348de900d211b4019802f000a009c07a807b1c5900d62cd803480d301a4038803303c901e60398be280e301a4002806d11ba0672036c065000a01c401e81cb0b360ada034c00500d2084c013803300f20744070803880d3009c01980790162074400281db009101960198128804b0dac0ce402180ca008401280cd004d01960108025011e009a012c005004202c40128065004e0674109859d09f60fd4716921105ce174c2ee85a10ab2020a032c025050a0012012c033004202c4002816d02ce071c09f4021804200cc00f800500ca056c0cc859b0066009c4d1844b01ea00940d94065804200cc00f800500ca072c0a9859b011501960328071000901960108033003e050a031c2730205014e31086e90d8241240c387c4804b009c16e823720b1008601e81d100660014010816d06de0dc401986210dee1b0482486eb0e1605f40b681090092083c10a802500a60e4c0e682530885014e03184490ef61134065402580660092024c03300720096012802f82e200bc82f4021807a074400280270042048437586c10ef2074c82487230426012417880531fba09cc17082df088202fc0b4864880a7084c03f4021800a00cc0e88e87004a1bb439987791fd2188434b86f7012200f40298191038a14440c5819b06de0e4c15f8d71004203a2029c03303e500f60e89137026d00ce01e8033009e000408181e7000200140128cf080a303540bf4033804e01a4019404980f603d42a5403581c23b02019c12b02ea167c3c0403181ea00c2013c11f00a200d405b8027006600f41968097009201cc051857b020600140f387ca8093014401a80b70066009c1968097007a0124360904905e208340f385510a4a040201ac027006602741968049006a443408f40518002014c058805080a7014401384f903c60d84000803d00a606d40b181f080a700cc0a68027000200f410f81e708da07641f48f2080a311b40008027007a087c0f3804f03b20fa474887d103c238da019c027007a01240198001009e027a019c11f026e11dc013804902ea439c1d383610139009e094803300ca009c02487790dbe1bb437882dd1c520144052817280a3012471486fb0e2e1de436f86ed0de20b7481a80a5027d00ce029804900da02e4028803280db014c0138049023e46343c0817e80cb014c0248065003e00ca032c06500da04a2032c01f00a604a4024815f0356026c04240538252012403280b502e6007c0af809b00a502d60008005004e012405d40658092406c09480b5066e142c013804906d6030437687790df6188437886df0e2e352408680650179030600080050a1606148b082130c4202f616e86f70dd22aa48db8a47067a03440de829305861a7c0ea40b58002001405a80010162050a05ac0270092463401c81530426007c05a40bb842600e2013c0270251027e0f38d94804f009c08f409b86d601243a14027813602e40288049013e1de437f83cd07ae0014762855503d2092408181a702ba04e4013409f813602e402880490f02027c002806f08da0124060409f800205d2028c35d00a1026e1e6809b023e02ec04f80490f0101960a9806505ba029205dc0fb023d027e0bf817100922b644328005041a155204dc049003e026c0af805380a60462036c04900d9026e00f8049028601b687a810d06d6072c15b40518c3e233c058402780a2009c07b87d880cb458407582f6801b03d403d84bb015212841ed8d2f001900d6777819e801b02ec722800c803f00d400281030b2a019400f806d0d821c4c03c817902fe02f44e24079803e07e4036c07900ad007e036801f05ca027c46d401f8136058c01a8005020616540328105003e165431086d51ca21242082c35b0c3e0ecc0fc409b820601b401a800506b6026c1a9401f83da0c6400f41018b0a06947fc40db9eee036c7bc40f984ea2124322869c81d7054c086815e8173012405187790e4602e45e98102817313ec05c80a302be26841b5911d0b72030e7fe8102817f18842c885888163) (ReplayFast.packedGroup 6 0xdc00c805900a213dc29180010102174c03c8d39179202c400d8eff142e219c04c84d91cd206247734059806211b401b4019806200dc02880188063019402280090102174c250801b1f69000602890830002120469c4015808a0062008c0310b42005403c801f005e022c033804500b20044023806900de11dc81a87170e22170c2948cb500b5016600a802f003e011403c808b00ce00c42d0801100c6011c03480e5144100461b6807905b616d415e838d0de61b6c81b82290ada20bc00840158062001c00a8b83000e01642cb8318802b00c40038053002a27c2026c053195e25c2018c007006200e654b8a99005e3a845474031800e261c011c02f004326240978982800f007400385a31311001e01c80230ac6156c036852705b617d42ab804d05fa001c3af871d0962011a003c09108ea011c018847b00f6008475b8049000e02a2026cba900da00e42fa82db0a4e1d7c83f90f1020e0244023847b008a02a201cc02300c201dc2d385a90bea0db402f4023807201b416d8023009a01a4023806f0a4e0dea026c06d004603fc29382db0bea155c02380d70aca1d143af847508f601ec01080451f91008e03682db05f2168c2ab85a10046020c042803105e61cec04980690112174c03a8f4b009a16d2018c04708f611dc0348075015200c40248fc909563aea041c5f505fe194c3c88082812301a423b80468107458c02340238ab201b429382db0bea155c041806900ea002404485d300461282041c04708ee1d7c38e84ac80ef311c036c5a300da44fc03b85f50b4e024404f9049231e0844030855f0456020c58582db0e8243c434e81bf016602aa04fc78d18d5020e1b6808281230db416d903701071b6436d907f0de6463c1c682710dd901b6002806c80ef01dc002806a80ef0db42d385a90bea00143f7805f80be2c2c34e913f037e01da02fc65301cd00e616d836d0d8d006600c80090072128a003c141000d01360648006809304cc003402b8106001a013c149000d00660a280068017116422a800b0ad900562ca8318801b02dc11c88f8800f007400a804d004e001c00a800d008201140158005003201242d98787090608cc4f54019804e00540208045000a00a405e8018809300540208007200604ec09a819701b22b42015c405005604b2012c0a3013d005e2ce80a6800f009c00a804d004a02ec0578005000e017c8d18049015a09bc3768f170f16212404891dd002d02b635c8065014a101c05c4049800a012400a405f800a075c0c2826517c6027c1f4826f1ba202b40d7805e815b37440eb81850d0e055c0638e58800f02bc05d8025000a23543b581d7030a005410f831d04ca2f8c04f80ad04de028c6e88ead000e2e8402fc6871cb1001e6e88f69052a033c16186c915921014069805f01723e147c3844d000d02ee00a8045000a02bc05d80bf003300a400c806f1a2212542ca87190daa43c44c440bf8176009c01480bda332043447988fb11f217fc06b806f1e5502ee02680148173036c6e740218c722dcc06240198032008205bc01911d902d600c80f880cf006403340b18032160a000c397000102be6aa8000815b0fb400040a5803225da01bc019006d028600c81f6813f0fcc000409d9416000204dc2050001026600c85a480870064021403b803200ea04bc9ff0001024600c8274811f3b1c000408d98120002045d063000102268458000810f0064461408580321aaa041d14b00010206827800080ff180c00040798c02000203ac4b9000101c600c8afc80db0064582406b803226a2034c0191341019600c838080c7006457d405f80320e1202dc01915fd016600c8b0280ab00644d34053803226aa028c4b50001013e34c8000809b1314000404b8d4e0002024c04507d1011e00c89a28063000403d80f509420f6c3368397078200c2022c4bd000101062618000807b002485483c2807327f400040358cf60002017c9f9000100a60018019134208e44be801da0f60002001c0010006271a00cc0010666000400c802713aa349c00189d301fe00d200cc0010032349c013803d003a27240018029138e259c07f82c6803b0004693802f003a000c01c401d800200742ff8d27004e00bc38787190e361b546f588fb01ae367a01ec001003a006413b803d00810076000801d1a4e009c0178019008a25f44c388e9072a035c7618f22808b211c000401d80020064693802f11e627044bf81831322007409e404191e2271201ec04f005e00645274039a06a3c8c03788f8802f005c4e980ff13a900ce2fa85f713a900be0008277108e0d941b081dd075e0aac2a08207070d00a6428814b03920d9c6a54027906e0002005c0010482002c2ee8fce803331e400040138002000c06f80e2801b08fc014812c801300040048001001a413c2e980270026127c001860309ee13ec237802f003205646b4812c805f000421a81ea801b000482785d3004e0034009800309f613dc21a8a1d044641f400c40278002413c30185d500f613ec27b862b086a009c0128a412006424c83e8114805b468c057402780f613ec27b8001209e180c21a83810006087c07c829f12ee3c72012c0090001007e33680008033004c34080010c560a3c28080030026127c00c8f1b0442258200cc4690c560a3c4cb8b688027128469c84a50d7600340008005045a)) (q (ReplayFast.packedGroup 4 0x183c3c04021801e043401787b9004100360008029001e0074006801b1bd61b2c7f4801121f1006e0018038801b0074006891280330004001802911f601f44c3400f8002003c035846d00d20f5c023804f000201a40018a2100e1003e007802f0006014a007c05500d60004034806f1442011a003c01d005608d2001c00f0036000c0028007003a2612003c0050fde01ac003826521f236743c5907f1bd643c447c803f0216004c02e84790031003e00d85f5000e0014035896f003a2614007912f1b3a09c484e40038002000c00dc0070bea005200cc00711021b4200ac59b0f05004e0398024801f01ac1b68984801307bc0074001806a0004004809d004e023c03f8049002a014400c8d390036004c7ec9029010e03c2009c001000a023c03f80108013001402880191a72006c047807f0b6600447ec4001805a000400286b90012015c00e8045002602d410f8f2480130114004402d80ea002400c84a3010201fc0008057020e026c01640198ba601140404001803a006400080310136010c025803b0b36001c9084001803200042858037053e03d40258047014200cc31a87910dee023429d838e806f006403280a500ea00240408fb70ba6006c2504019808a020403c803d0012174c25080010a1601945f4801b1f6e02c47e440018062) (q (ReplayFast.packedGroup 3 0x400e80030022022c2f58014800700040278003000a27aa000c0050002001c00e89ed0036003c18c859912dd001e004801f0082003c006800900020074003801b1592002c08e8094801701e400540018002003400b801308f245ba00bc00100de005c004800f0032007401140198f2a0c62000c025001e000400e85950632009a004c0030052000c4f5801d00220034007806f003a000c4c387f705b61ee42fc912f21f2367466a804d021e042c14a878b0026002423c852b05dd0036007801d0042003400c40018002272a014c0011391009e000897c804b00044e34021800200a2006c01d001a008403c809711ee) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33208 : (runProg 6 (evenMask 217) (s33208,get4 s33208 0) p33208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h46 h47 h63 h64 h76 h79 h84 h90 h102 h104 h107 h116 h117 h118 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5218 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),Z6104,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z3046 121),Z6889,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4453 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R (R Z5477 u107 107) u117 117),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6302,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,Z7061,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z430 65),Z4925,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5636,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6534 u28 28),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3647,(R (R Z7483 u44 44) u47 47),Z3647,Z3647⟩⟩,⟨⟨Z650,(R (R Z5094 u20 20) u84 84),Z650,Z650⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5848 u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2722,Z6733,Z2722,Z2722⟩,⟨Z3877,(R (R Z7739 u28 28) u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4239 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z5269,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1855 104),Z6166,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z6926,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4570,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1146 7),(R Z5504 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z6352,Z2183,Z2183⟩,⟨Z3488,(R (R Z7170 u47 47) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z491 u90 90),Z4974,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1388,(R Z5694 u117 117),Z1388,Z1388⟩,⟨(R u104 Z2498 104),(R Z6586 u44 44),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3722,(R Z7542 u44 44),Z3722,Z3722⟩⟩,⟨⟨Z684,(R (R Z5117 u20 20) u84 84),Z684,Z684⟩,⟨Z1643,Z5980,Z1643,Z1643⟩,⟨Z2825,Z6784,Z2825,Z2825⟩,⟨Z4068,(R (R (R Z7766 u28 28) u47 47) u116 116),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4344,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z5299 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1931 38),Z6212,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3322,Z6962,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),Z4630,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),Z5560,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u76 Z2286 76),(R Z6410 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3545,Z7295,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z582 76),(R Z5021 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5774,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2567,(R Z6648 u116 116),Z2567,Z2567⟩,⟨Z3780,(R Z7614 u44 44),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z6018 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2947 57),Z6820,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4115,(R (R Z7815 u47 47) u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4400,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u117 117),Z5435,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2021 71),(R Z6256 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z368 71),Z4704,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5611,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2334,Z6468,Z2334,Z2334⟩,⟨Z3591,(R (R Z7360 u28 28) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5059 u20 20) u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1542 126),(R Z5805 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2631,(R (R Z6704 u47 47) u116 116),Z2631,Z2631⟩,⟨Z3837,Z7654,Z3837,Z3837⟩⟩,⟨⟨Z798,(R (R Z5170 u20 20) u84 84),Z798,Z798⟩,⟨Z1752,Z6056,Z1752,Z1752⟩,⟨(R u121 Z2963 121),(R Z6853 u47 47),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4195,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5230,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z6112,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3071,(R Z6897 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4474,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),Z5483,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2131 u107 107),(R Z6312 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3446,Z7073,Z3446,Z3446⟩⟩,⟨⟨(R u26 Z446 26),(R Z4933 u117 117),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1372,(R Z5643 u117 117),Z1372,Z1372⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6544 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3663,Z7506,Z3663,Z3663⟩⟩,⟨⟨Z654,(R (R (R Z5098 u20 20) u84 84) u117 117),Z654,Z654⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨Z2738,Z6757,Z2738,Z2738⟩,⟨Z3881,(R (R Z7744 u28 28) u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4315,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5277 u107 107),Z917,Z917⟩,⟨(R Z1868 u116 116),Z6176,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z3206 126),Z6934,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4591 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z5513,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2188,Z6368,Z2188,Z2188⟩,⟨Z3500,Z7218,Z3500,Z3500⟩⟩,⟨⟨Z519,(R Z4982 u107 107),Z519,Z519⟩,⟨Z1392,(R Z5754 u107 107),Z1392,Z1392⟩,⟨(R u57 Z2512 57),(R Z6596 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3738,Z7572,Z3738,Z3738⟩⟩,⟨⟨Z689,(R (R Z5121 u20 20) u84 84),Z689,Z689⟩,⟨(R Z1655 u128 128),(R Z5990 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u63 Z2843 63),Z6793,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4082,(R Z7774 u116 116),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4352,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z5419,Z1032,Z1032⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z6226 u116 116),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z3326,(R Z6978 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),Z4643,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,Z5570,Z1210,Z1210⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,⟨Z3550,Z7300,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z586 76),Z5030,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1484,Z5781,Z1484,Z1484⟩,⟨(R Z2582 u58 58),(R Z6660 u44 44),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3795,(R (R Z7627 u44 44) u47 47),Z3795,Z3795⟩⟩,⟨⟨Z758,(R (R Z5152 u20 20) u84 84),Z758,Z758⟩,⟨(R u65 Z1704 65),Z6026,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2951 121),Z6830,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4124 u20 20) u84 84),(R (R Z7828 u44 44) u116 116),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4406 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5439 u117 117),Z1079,Z1079⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6264,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3376,(R Z7020 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4906 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5617 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2344,(R Z6486 u116 116),Z2344,Z2344⟩,⟨Z3596,(R (R Z7393 u44 44) u116 116),Z3596,Z3596⟩⟩,⟨⟨Z615,(R (R (R Z5064 u20 20) u84 84) u107 107),Z615,Z615⟩,⟨Z1554,Z5818,Z1554,Z1554⟩,⟨(R Z2660 u116 116),Z6713,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3859,(R Z7689 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z804,(R (R Z5176 u20 20) u84 84),Z804,Z804⟩,⟨(R Z1759 u102 102),Z6068,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6857,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4203,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z881 26),Z5237,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1828,(R Z6130 u28 28),Z1828,Z1828⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6918,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u38 Z267 38),Z4490,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1129,Z5489,Z1129,Z1129⟩,⟨(R (R Z2160 u44 44) u58 58),Z6322,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3454,Z7087,Z3454,Z3454⟩⟩,⟨⟨(R Z462 u12 12),Z4954,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,(R Z5668 u117 117),Z1376,Z1376⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R Z6560 u28 28) u47 47),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3708,Z7516,Z3708,Z3708⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5964,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2744 u61 61),Z6764,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3886,(R (R Z7751 u28 28) u47 47),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z35,Z4330,Z35,Z35⟩,⟨(R Z941 u20 20),Z5286,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1885,Z6186,Z1885,Z1885⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6939,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4596 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5517 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2215 u47 47),(R Z6386 u44 44),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3506,(R (R Z7255 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z574 76),Z4989,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1430 76),(R Z5759 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2521 57),(R Z6614 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3758,(R (R Z7594 u28 28) u47 47),Z3758,Z3758⟩⟩,⟨⟨Z699,(R (R Z5128 u20 20) u84 84),Z699,Z699⟩,⟨Z1659,Z5998,Z1659,Z1659⟩,⟨(R (R Z2877 u117 117) u127 127),Z6807,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4092,(R Z7783 u44 44),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4374,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,Z5424,Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6238,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,Z6985,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z342 7),(R Z4659 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1223 120),Z5579,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6446,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3568,Z7320,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z590 76),(R Z5038 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1496,(R Z5791 u107 107),Z1496,Z1496⟩,⟨(R (R Z2608 u116 116) u118 118),Z6672,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3805,(R Z7633 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z778,(R (R (R Z5158 u20 20) u84 84) u107 107),Z778,Z778⟩,⟨(R u38 Z1723 38),Z6038,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2955 121),(R Z6840 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4134 u20 20) u84 84),(R (R Z7837 u44 44) u47 47),(R (R Z4134 u20 20) u84 84),(R (R Z4134 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4416,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1089,Z5448,Z1089,Z1089⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6278 u44 44),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3385,(R (R Z7032 u44 44) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4911 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5625,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R Z6496 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3615,Z7437,Z3615,Z3615⟩⟩,⟨⟨Z625,(R (R Z5068 u20 20) u84 84),Z625,Z625⟩,⟨(R u63 Z1563 63),Z5826,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2664 u116 116),Z6720,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3863,(R Z7714 u44 44),Z3863,Z3863⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u102 102),Z6078,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z3021 57),(R Z6865 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5243 u117 117),Z897,Z897⟩,⟨Z1846,Z6148,Z1846,Z1846⟩,⟨(R Z3120 u128 128),(R Z6922 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z294,(R Z4556 u107 107),Z294,Z294⟩,⟨(R u7 Z1139 7),(R Z5495 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z6340 u47 47),Z2171,Z2171⟩,⟨Z3469,Z7146,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z477 76),Z4964,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1381,Z5682,Z1381,Z1381⟩,⟨Z2487,(R Z6568 u28 28),Z2487,Z2487⟩,⟨Z3715,(R (R Z7528 u28 28) u47 47),Z3715,Z3715⟩⟩,⟨⟨Z680,(R (R Z5110 u20 20) u84 84),Z680,Z680⟩,⟨Z1635,Z5972,Z1635,Z1635⟩,⟨(R u62 Z2781 62),Z6779,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R (R Z4052 u20 20) u84 84),(R (R Z7756 u28 28) u47 47),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,Z5292,Z961,Z961⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6196 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3318,Z6953,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z325 71),(R Z4615 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5547 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2282,Z6398,Z2282,Z2282⟩,⟨Z3522,(R (R Z7287 u44 44) u47 47),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z578 76),(R Z5012 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1459,(R Z5764 u117 117),Z1459,Z1459⟩,⟨(R u121 Z2542 121),Z6632,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,Z7599,Z3763,Z3763⟩⟩,⟨⟨Z703,(R (R Z5132 u20 20) u84 84),Z703,Z703⟩,⟨(R u65 Z1689 65),Z6006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2940 57),Z6812,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4102,(R Z7796 u116 116),Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z87,(R Z4387 u107 107),Z87,Z87⟩,⟨Z1054,Z5429,Z1054,Z1054⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6246,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4687,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1235,Z5590,Z1235,Z1235⟩,⟨Z2325,(R Z6456 u28 28),Z2325,Z2325⟩,⟨Z3574,Z7337,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z594 76),Z5045,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1530 126),(R Z5797 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2619,(R (R Z6696 u44 44) u116 116),Z2619,Z2619⟩,⟨Z3823,(R Z7646 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1732,Z6046,Z1732,Z1732⟩,⟨(R u121 Z2959 121),Z6848,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4140 u20 20) u84 84),(R (R Z7851 u44 44) u116 116),(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4439,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1105,(R Z5469 u117 117),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6292,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3413,Z7056,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4915 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5630,Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R Z6518 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,Z7461,Z3620,Z3620⟩⟩,⟨⟨Z644,(R (R Z5089 u20 20) u84 84),Z644,Z644⟩,⟨Z1581,(R Z5839 u117 117),Z1581,Z1581⟩,⟨Z2674,(R Z6727 u44 44),Z2674,Z2674⟩,⟨Z3873,(R Z7734 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u65 Z840 65),(R Z5213 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z6094 u116 116),Z1773,Z1773⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6871 u47 47),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4182 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5220,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z6106,Z1814,Z1814⟩,⟨(R u121 Z3048 121),(R Z6891 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R Z5479 u107 107),Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z6304,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R Z7064 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,Z5638,Z1368,Z1368⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6536 u28 28),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3649,(R (R Z7484 u44 44) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5095 u20 20) u84 84),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5853 u117 117),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2723,(R Z6738 u28 28),Z2723,Z2723⟩,⟨Z3878,(R Z7740 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4240 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5271,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1857 104),Z6168,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z3198 126),(R Z6928 u44 44),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4575 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1148 7),Z5509,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,Z6356,Z2185,Z2185⟩,⟨Z3489,Z7173,Z3489,Z3489⟩⟩,⟨⟨Z493,(R Z4975 u117 117),Z493,Z493⟩,⟨Z1389,Z5696,Z1389,Z1389⟩,⟨(R Z2503 u128 128),(R Z6588 u44 44),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3733,(R Z7548 u44 44),Z3733,Z3733⟩⟩,⟨⟨Z685,(R (R (R Z5118 u20 20) u84 84) u107 107),Z685,Z685⟩,⟨Z1644,Z5982,Z1644,Z1644⟩,⟨(R u63 Z2836 63),Z6785,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4071,(R (R Z7767 u28 28) u47 47),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4347,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5301,Z969,Z969⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z6218 u44 44),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z3323,(R Z6968 u47 47),Z3323,Z3323⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4632,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5561,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u76 Z2287 76),(R Z6412 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3546,(R Z7297 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z583 76),(R Z5023 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5775 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,Z6650,Z2576,Z2576⟩,⟨Z3782,(R Z7615 u47 47),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5149 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z6020 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6822,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4116,(R Z7821 u116 116),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4402,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u117 117),Z5436,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2022 71),Z6258,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,Z7010,Z3372,Z3372⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4715 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1248 57),Z5612,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z6472,Z2336,Z2336⟩,⟨Z3593,Z7364,Z3593,Z3593⟩⟩,⟨⟨Z599,(R (R Z5060 u20 20) u84 84),Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z5809 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,(R Z6708 u47 47),Z2632,Z2632⟩,⟨Z3840,(R Z7657 u47 47),Z3840,Z3840⟩⟩,⟨⟨Z800,(R (R Z5172 u20 20) u84 84),Z800,Z800⟩,⟨Z1753,Z6060,Z1753,Z1753⟩,⟨(R u121 Z2964 121),(R Z6854 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4196,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z5231 u117 117),Z859,Z859⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6898 u47 47),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4483,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5484 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2136,Z6314,Z2136,Z2136⟩,⟨Z3447,Z7074,Z3447,Z3447⟩⟩,⟨⟨(R u26 Z450 26),Z4935,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1373,Z5645,Z1373,Z1373⟩,⟨Z2454,(R Z6548 u28 28),Z2454,Z2454⟩,⟨Z3675,(R Z7508 u44 44),Z3675,Z3675⟩⟩,⟨⟨Z657,(R (R Z5100 u20 20) u84 84),Z657,Z657⟩,⟨Z1614,Z5958,Z1614,Z1614⟩,⟨(R Z2740 u61 61),Z6758,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3882,(R (R Z7745 u28 28) u47 47),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4316,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R Z5279 u107 107),Z932,Z932⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨(R u126 Z3209 126),(R Z6936 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4592 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5514,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,Z6370,Z2204,Z2204⟩,⟨Z3501,Z7232,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z522 76),Z4983,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,(R Z5755 u107 107),Z1393,Z1393⟩,⟨(R u57 Z2515 57),Z6600,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3739,(R Z7588 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z692,(R (R Z5122 u20 20) u84 84),Z692,Z692⟩,⟨(R Z1656 u128 128),(R Z5992 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2848 u56 56),Z6795,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4083,(R Z7778 u44 44),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4356 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z5421,Z1038,Z1038⟩,⟨Z1977,Z6232,Z1977,Z1977⟩,⟨Z3328,(R Z6979 u47 47),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),Z4644,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1212 120),Z5572,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2313,(R Z6434 u44 44),Z2313,Z2313⟩,⟨Z3563,(R Z7303 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z587 76),Z5031,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1485,(R Z5784 u117 117),Z1485,Z1485⟩,⟨(R Z2585 u58 58),(R Z6664 u47 47),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3800,(R (R Z7628 u44 44) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z762,(R (R (R Z5153 u20 20) u84 84) u117 117),Z762,Z762⟩,⟨Z1706,Z6028,Z1706,Z1706⟩,⟨(R u121 Z2952 121),Z6831,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4130 u20 20) u84 84),(R Z7829 u44 44),(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4407 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5441,Z1082,Z1082⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6268,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3378,(R Z7024 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4907 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5619 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,(R Z6488 u116 116),Z2345,Z2345⟩,⟨Z3609,Z7404,Z3609,Z3609⟩⟩,⟨⟨Z618,(R (R Z5065 u20 20) u84 84),Z618,Z618⟩,⟨(R u63 Z1557 63),(R Z5819 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2661 u116 116),Z6715,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3860,(R (R Z7694 u28 28) u47 47),Z3860,Z3860⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z5178 u20 20) u84 84),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1760 u102 102),Z6070,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z3018,(R Z6859 u44 44),Z3018,Z3018⟩,(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4216,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z882 26),Z5239,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1834,Z6134,Z1834,Z1834⟩,⟨Z3107,Z6919,Z3107,Z3107⟩⟩,⟨⟨Z268,Z4506,Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5490 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6328,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3455,Z7109,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z467 76),Z4960,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1377,Z5670,Z1377,Z1377⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3710,(R Z7518 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5107 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5966,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2745 u61 61),Z6772,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3935,(R (R Z7752 u28 28) u116 116),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4332,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5287,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,Z6188,Z1897,Z1897⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6942 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4602 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z5519,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2279,(R Z6390 u47 47),Z2279,Z2279⟩,⟨Z3517,(R Z7274 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z575 76),Z4997,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),Z5761,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2522 57),(R Z6618 u47 47),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3759,(R Z7596 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z700,(R (R (R Z5129 u20 20) u84 84) u107 107),Z700,Z700⟩,⟨(R u1 Z1663 1),Z6000,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6809,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z4095,(R (R Z7791 u44 44) u47 47),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4375,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,Z5425,Z1047,Z1047⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6240,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3339,(R Z6988 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z361 71),Z4667,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),(R Z5582 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6448,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,Z7323,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z591 76),Z5040,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1497,(R (R Z5792 u107 107) u117 117),Z1497,Z1497⟩,⟨(R Z2611 u118 118),(R (R Z6690 u44 44) u47 47),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3806,(R Z7639 u44 44),Z3806,Z3806⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1724 38),Z6040,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2956 121),(R (R Z6844 u28 28) u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4135 u20 20) u84 84),(R (R Z7838 u44 44) u116 116),(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4422,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1095,(R Z5450 u117 117),Z1095,Z1095⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6280 u44 44),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3386,(R Z7035 u47 47),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5626,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z6500,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3616,(R Z7446 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z631,(R (R (R Z5069 u20 20) u84 84) u117 117),Z631,Z631⟩,⟨(R u63 Z1566 63),(R Z5828 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2665,Z6722,Z2665,Z2665⟩,⟨Z3864,(R (R Z7727 u44 44) u47 47),Z3864,Z3864⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5185 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u102 102),Z6080,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z3022 57),(R Z6866 u47 47),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4232,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,Z5245,Z909,Z909⟩,⟨Z1848,(R Z6154 u44 44),Z1848,Z1848⟩,⟨(R (R Z3123 u116 116) u128 128),Z6923,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),Z4559,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1141 7),Z5497,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,(R Z6342 u116 116),Z2173,Z2173⟩,⟨Z3470,(R Z7154 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z479 76),Z4966,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1384,Z5685,Z1384,Z1384⟩,⟨(R u104 Z2489 104),Z6572,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3716,Z7532,Z3716,Z3716⟩⟩,⟨⟨Z681,(R (R (R Z5111 u20 20) u84 84) u117 117),Z681,Z681⟩,⟨Z1637,Z5974,Z1637,Z1637⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6780,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z4056,(R (R Z7757 u28 28) u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4340,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5294 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6198,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3319,(R Z6955 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),(R Z4616 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,Z5549,Z1177,Z1177⟩,⟨(R u76 Z2283 76),Z6400,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3524,(R (R Z7288 u44 44) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z579 76),Z5013,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1461,Z5766,Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R Z6638 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3775,(R Z7601 u44 44),Z3775,Z3775⟩⟩,⟨⟨Z704,(R (R Z5133 u20 20) u84 84),Z704,Z704⟩,⟨(R u65 Z1692 65),Z6008,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2941 57),(R Z6814 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4104,(R Z7799 u44 44),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z88,Z4391,Z88,Z88⟩,⟨Z1070,Z5431,Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z6248,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R (R Z6997 u28 28) u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z365 71),Z4688,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5594 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2326,Z6460,Z2326,Z2326⟩,⟨Z3575,(R Z7340 u47 47),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z595 76),(R Z5047 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1535 126),(R (R Z5798 u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2620,(R Z6698 u44 44),Z2620,Z2620⟩,⟨Z3830,(R (R Z7648 u28 28) u44 44),Z3830,Z3830⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5166 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1740,Z6048,Z1740,Z1740⟩,⟨(R u121 Z2960 121),Z6849,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4142 u20 20) u84 84),(R (R Z7852 u47 47) u116 116),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4443,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1107,Z5471,Z1107,Z1107⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R Z7058 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4916 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z5632,Z1352,Z1352⟩,⟨(R u126 Z2393 126),(R Z6522 u47 47),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3642,Z7462,Z3642,Z3642⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z5090 u20 20) u84 84),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1584,Z5841,Z1584,Z1584⟩,⟨Z2680,(R Z6728 u47 47),Z2680,Z2680⟩,⟨Z3874,(R Z7735 u28 28),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z843 65),Z5214,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z6096 u116 116),Z1788,Z1788⟩,⟨(R u57 Z3032 57),(R Z6872 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4183 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5222,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),Z6108,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4463,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,Z5481,Z1119,Z1119⟩,⟨(R u121 Z2126 121),Z6308,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3441,Z7070,Z3441,Z3441⟩⟩,⟨⟨Z436,(R Z4928 u107 107),Z436,Z436⟩,⟨Z1369,(R Z5639 u117 117),Z1369,Z1369⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6538 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3651,Z7492,Z3651,Z3651⟩⟩,⟨⟨Z652,(R (R Z5096 u20 20) u84 84),Z652,Z652⟩,⟨(R (R Z1604 u79 79) u127 127),Z5855,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2731,(R Z6744 u44 44),Z2731,Z2731⟩,⟨Z3879,(R Z7741 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4247,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z5273 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1859,Z6172,Z1859,Z1859⟩,⟨(R u126 Z3199 126),(R Z6929 u47 47),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4583,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5511,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,(R Z6362 u28 28),Z2186,Z2186⟩,⟨Z3495,Z7176,Z3495,Z3495⟩⟩,⟨⟨(R Z514 u12 12),Z4977,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,(R Z5703 u117 117),Z1390,Z1390⟩,⟨Z2507,(R Z6590 u47 47),Z2507,Z2507⟩,⟨Z3735,(R (R Z7562 u44 44) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z686,(R (R Z5119 u20 20) u84 84),Z686,Z686⟩,⟨Z1649,Z5984,Z1649,Z1649⟩,⟨(R u63 Z2839 63),(R Z6789 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4074,(R (R Z7768 u28 28) u116 116),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4348,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5303 u117 117),Z1023,Z1023⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6220 u44 44),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z3324,(R Z6972 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z334,(R Z4635 u117 117),Z334,Z334⟩,⟨(R Z1206 u56 56),(R Z5562 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2288 76),Z6416,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3547,Z7298,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5025 u107 107) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1476,Z5777,Z1476,Z1476⟩,⟨Z2579,Z6652,Z2579,Z2579⟩,⟨Z3786,(R Z7621 u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5150 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z6022 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2949 121),(R Z6825 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4121 u20 20) u84 84),Z7822,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4404,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5437,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6260,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z7018 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4716 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1274 121),(R Z5613 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,(R Z6478 u44 44),Z2339,Z2339⟩,⟨Z3594,(R Z7379 u44 44),Z3594,Z3594⟩⟩,⟨⟨Z606,(R (R Z5061 u20 20) u84 84),Z606,Z606⟩,⟨(R Z1547 u90 90),(R (R Z5812 u107 107) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2637,(R Z6710 u116 116),Z2637,Z2637⟩,⟨Z3854,(R Z7676 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5173 u20 20) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1754,(R Z6062 u28 28),Z1754,Z1754⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6855,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4199,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z5233,Z864,Z864⟩,⟨Z1821,Z6122,Z1821,Z1821⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6901,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4486,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),Z5486,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6316,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3451,Z7075,Z3451,Z3451⟩⟩,⟨⟨(R u26 Z459 26),Z4952,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1374,(R Z5648 u117 117),Z1374,Z1374⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64),(R (R Z6554 u28 28) u44 44),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3677,(R Z7510 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z663,(R (R Z5102 u20 20) u84 84),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5960,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2741 u61 61),(R Z6760 u44 44),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3883,(R Z7748 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R (R Z5281 u107 107) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1876 38),Z6182,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6937,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4594 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5515,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6374,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3503,(R Z7249 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4985,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u76 Z1426 76),(R Z5756 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2516 57),Z6602,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3741,(R Z7590 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z693,(R (R (R Z5123 u20 20) u84 84) u117 117),Z693,Z693⟩,⟨(R Z1657 u128 128),Z5994,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 Z2857 120),Z6799,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4087 u107 107),(R Z7780 u116 116),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4364,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,(R Z5422 u107 107),Z1041,Z1041⟩,⟨(R u7 Z1990 7),Z6234,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3331,(R Z6980 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z339 7),Z4651,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),(R Z5573 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6440 u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3564,Z7308,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z588 76),(R Z5032 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1487,(R Z5789 u107 107),Z1487,Z1487⟩,⟨Z2596,(R Z6666 u116 116),Z2596,Z2596⟩,⟨Z3801,(R (R Z7630 u47 47) u116 116),Z3801,Z3801⟩⟩,⟨⟨Z772,(R (R Z5155 u20 20) u84 84),Z772,Z772⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u121 Z2953 121),(R Z6835 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4131 u20 20) u84 84),(R (R Z7830 u47 47) u116 116),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4408 u117 117),Z141,Z141⟩,⟨Z1083,(R Z5445 u107 107),Z1083,Z1083⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6270,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3382,(R Z7025 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4908 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5621 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,Z6490,Z2346,Z2346⟩,⟨Z3610,Z7416,Z3610,Z3610⟩⟩,⟨⟨Z620,(R (R Z5066 u20 20) u84 84),Z620,Z620⟩,⟨(R u63 Z1560 63),Z5821,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2662 u116 116),Z6716,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3861,(R (R Z7695 u28 28) u116 116),Z3861,Z3861⟩⟩,⟨⟨Z811,(R (R (R Z5179 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨(R Z1761 u102 102),Z6074,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6860 u47 47),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4218 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z884 26),Z5240,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6136,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6920,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z287,Z4508,Z287,Z287⟩,⟨(R u7 Z1135 7),Z5492,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6334 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3456,(R Z7114 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z470 76),Z4961,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1378,(R Z5674 u107 107),Z1378,Z1378⟩,⟨(R u104 Z2482 104),(R (R Z6564 u28 28) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3712,(R Z7520 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5108 u20 20) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1633,Z5968,Z1633,Z1633⟩,⟨(R u62 Z2777 62),(R Z6775 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R (R Z4050 u20 20) u84 84),(R Z7753 u28 28),(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4334 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5288 u117 117),Z943,Z943⟩,⟨Z1908,Z6192,Z1908,Z1908⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6949 u28 28),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4604 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5528 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,(R Z6392 u47 47),Z2280,Z2280⟩,⟨Z3519,(R Z7275 u47 47),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z576 76),(R Z4998 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5762,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z6620 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3760,Z7597,Z3760,Z3760⟩⟩,⟨⟨Z701,(R (R Z5130 u20 20) u84 84),Z701,Z701⟩,⟨(R u1 Z1666 1),Z6002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6810,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,⟨Z4099,(R (R Z7792 u44 44) u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4383,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z5426,Z1049,Z1049⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6242,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3341,(R Z6990 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z362 71),Z4676,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1228 120),Z5588,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6452,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3570,(R Z7333 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z592 76),Z5042,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1498,(R Z5794 u107 107),Z1498,Z1498⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6692 u44 44) u47 47),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3808,(R Z7641 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1726,Z6042,Z1726,Z1726⟩,⟨(R u121 Z2957 121),(R (R Z6845 u28 28) u47 47),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4136 u20 20) u84 84),(R Z7842 u116 116),(R (R Z4136 u20 20) u84 84),(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4431,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1101 u30 30),Z5452,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R Z6284 u47 47),Z2083,Z2083⟩,⟨Z3388,Z7037,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4913 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5627,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2384 126),Z6508,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3618,(R (R Z7451 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z632,(R (R Z5071 u20 20) u84 84),Z632,Z632⟩,⟨Z1574,Z5830,Z1574,Z1574⟩,⟨Z2668,Z6723,Z2668,Z2668⟩,⟨Z3866,(R (R Z7728 u44 44) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z6086 u44 44),Z1765,Z1765⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6868,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5250,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1849 104),(R Z6158 u47 47),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6924,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4566,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1143 7),(R Z5499 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6348,Z2177,Z2177⟩,⟨Z3471,(R Z7155 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z481 76),(R Z4970 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1386,(R Z5689 u117 117),Z1386,Z1386⟩,⟨(R u104 Z2491 104),Z6576,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3718,(R Z7536 u47 47),Z3718,Z3718⟩⟩,⟨⟨Z682,(R (R Z5113 u20 20) u84 84),Z682,Z682⟩,⟨Z1638,Z5976,Z1638,Z1638⟩,⟨(R u62 Z2790 62),Z6781,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4064,(R (R (R Z7763 u28 28) u44 44) u47 47),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4342,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z5296,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6200,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3320,(R Z6957 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z328 71),Z4623,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5555 u107 107) u117 117),Z1182,Z1182⟩,⟨(R u76 Z2284 76),Z6404,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3528,(R (R Z7290 u47 47) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z580 76),(R Z5017 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5770 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6644 u47 47),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,(R Z7603 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z6014 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2945 57),Z6817,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4107 u117 117),(R (R Z7812 u44 44) u47 47),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4392,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),Z5433,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),Z6252,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R (R Z6999 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z366 71),(R Z4694 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5596,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2330,Z6462,Z2330,Z2330⟩,⟨Z3579,(R (R Z7358 u28 28) u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z596 76),(R Z5052 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1536 126),(R Z5800 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2623,(R Z6700 u44 44),Z2623,Z2623⟩,⟨Z3833,(R (R Z7649 u28 28) u47 47),Z3833,Z3833⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5167 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1741,Z6052,Z1741,Z1741⟩,⟨(R u121 Z2961 121),Z6850,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z4447,Z194,Z194⟩,⟨Z1108,(R Z5474 u107 107),Z1108,Z1108⟩,⟨(R u57 Z2097 57),Z6298,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3424,Z7059,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5633,Z1358,Z1358⟩,⟨(R Z2396 u102 102),(R Z6524 u47 47),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3644,(R Z7470 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z5092 u20 20) u84 84),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1590,(R Z5843 u117 117),Z1590,Z1590⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6729 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3875,(R (R Z7737 u28 28) u44 44),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z845 65),Z5216,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z6098,Z1791,Z1791⟩,⟨(R u57 Z3033 57),(R (R Z6878 u44 44) u47 47),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4184 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5229,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),Z6110,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6894,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),Z5482,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6310 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,(R Z7072 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z440,Z4931,Z440,Z440⟩,⟨Z1370,Z5641,Z1370,Z1370⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),(R Z6542 u28 28),(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3656,(R Z7502 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z653,(R (R Z5097 u20 20) u84 84),Z653,Z653⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5858 u117 117),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2735,(R Z6745 u47 47),Z2735,Z2735⟩,⟨Z3880,(R Z7742 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5275,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),Z6174,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u126 Z3205 126),(R Z6930 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4584,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R Z5512 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,(R Z6364 u28 28),Z2187,Z2187⟩,⟨Z3498,Z7195,Z3498,Z3498⟩⟩,⟨⟨(R Z515 u12 12),Z4979,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,(R Z5753 u107 107),Z1391,Z1391⟩,⟨(R u57 Z2509 57),(R Z6592 u47 47),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,Z7569,Z3737,Z3737⟩⟩,⟨⟨Z687,(R (R Z5120 u20 20) u84 84),Z687,Z687⟩,⟨(R Z1654 u128 128),Z5988,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u63 Z2842 63),(R Z6790 u47 47),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4075,Z7769,Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4350,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R Z5308 u117 117),Z1027,Z1027⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6224 u47 47),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z3325,Z6973,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z335 7),(R Z4636 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5564,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2289 u107 107),Z6422,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3548,Z7299,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z585 76),(R Z5027 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1479,(R Z5779 u117 117),Z1479,Z1479⟩,⟨(R Z2581 u58 58),(R Z6658 u44 44),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3793,Z7622,Z3793,Z3793⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5151 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z6024 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2950 121),(R Z6826 u47 47),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4123 u20 20) u84 84),(R (R Z7827 u44 44) u47 47),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4405 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5438,Z1077,Z1077⟩,⟨(R u104 Z2061 104),Z6262,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3375,(R Z7019 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z387,(R (R Z4904 u20 20) u84 84),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5615,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2342,(R Z6484 u47 47),Z2342,Z2342⟩,⟨Z3595,(R Z7381 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z609,(R (R Z5063 u20 20) u84 84),Z609,Z609⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨Z2658,(R Z6712 u116 116),Z2658,Z2658⟩,⟨Z3858,(R (R Z7683 u44 44) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1758,(R Z6064 u28 28),Z1758,Z1758⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6856,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z873 26),Z5235,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1822,Z6124,Z1822,Z1822⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6905,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4487,Z247,Z247⟩,⟨(R Z1128 u118 118),Z5488,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6318,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3452,(R Z7078 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u26 Z460 26),Z4953,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1375,Z5667,Z1375,Z1375⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R Z6558 u28 28) u47 47),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3707,(R Z7512 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5103 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5962,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2743 u61 61),(R Z6761 u47 47),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3885,(R (R Z7750 u28 28) u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z5283 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1879 38),Z6184,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z3229 63),Z6938,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4595 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5516,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6380,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3505,(R (R Z7254 u28 28) u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z573 76),(R Z4987 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1427,(R (R Z5757 u107 107) u117 117),Z1427,Z1427⟩,⟨(R u57 Z2518 57),Z6608,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R (R Z7593 u28 28) u44 44),Z3756,Z3756⟩⟩,⟨⟨Z696,(R (R Z5125 u20 20) u84 84),Z696,Z696⟩,⟨(R Z1658 u128 128),Z5996,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2858 120),Z6806,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4091,Z7781,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4371,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5423,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6236,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3333,(R Z6982 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z340 7),Z4654,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z5577 u117 117),Z1222,Z1222⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6442 u116 116),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3566,Z7309,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z589 76),Z5034,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1495,(R Z5790 u107 107),Z1495,Z1495⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6668 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3803,(R Z7631 u47 47),Z3803,Z3803⟩⟩,⟨⟨Z774,(R (R (R Z5157 u20 20) u84 84) u107 107),Z774,Z774⟩,⟨(R u38 Z1713 38),Z6032,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2954 121),(R Z6839 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4132 u20 20) u84 84),(R Z7831 u47 47),(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4415,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1088,Z5447,Z1088,Z1088⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6272,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3384,(R (R Z7031 u44 44) u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4909 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u26 Z1296 26),(R Z5623 u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2347,Z6492,Z2347,Z2347⟩,⟨Z3613,Z7427,Z3613,Z3613⟩⟩,⟨⟨Z623,(R (R Z5067 u20 20) u84 84),Z623,Z623⟩,⟨(R u63 Z1562 63),(R Z5824 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2663 u116 116),Z6718,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3862,(R Z7701 u44 44),Z3862,Z3862⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5181 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z6076,Z1762,Z1762⟩,⟨(R u57 Z3020 57),Z6863,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4165 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4219 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z5242,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1845 104),Z6146,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6921,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z290,(R Z4555 u107 107),Z290,Z290⟩,⟨(R u7 Z1137 7),Z5494,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,(R Z6338 u47 47),Z2164,Z2164⟩,⟨Z3458,(R (R Z7134 u28 28) u47 47),Z3458,Z3458⟩⟩,⟨⟨Z473,(R Z4962 u117 117),Z473,Z473⟩,⟨Z1379,Z5681,Z1379,Z1379⟩,⟨(R u104 Z2485 104),(R Z6566 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3713,(R Z7523 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z679,(R (R Z5109 u20 20) u84 84),Z679,Z679⟩,⟨Z1634,Z5970,Z1634,Z1634⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6776 u47 47),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨(R (R Z4051 u20 20) u84 84),(R (R Z7755 u28 28) u44 44),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4336 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z5290,Z958,Z958⟩,⟨(R Z1919 u102 102),(R Z6194 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6951,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4607 u107 107) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5530,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2281 76),(R Z6394 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3521,(R Z7276 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z577 76),Z5000,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1447,Z5763,Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R Z6622 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,Z7598,Z3762,Z3762⟩⟩,⟨⟨Z702,(R (R Z5131 u20 20) u84 84),Z702,Z702⟩,⟨(R u1 Z1672 1),Z6004,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2939 57),Z6811,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4100,(R (R Z7794 u47 47) u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,(R Z5427 u117 117),Z1051,Z1051⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6244,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3351,(R Z6992 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),(R Z4679 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5589 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2323,(R Z6454 u28 28),Z2323,Z2323⟩,⟨Z3572,Z7334,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z593 76),(R Z5043 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1499,(R Z5796 u107 107),Z1499,Z1499⟩,⟨Z2613,(R (R Z6694 u44 44) u116 116),Z2613,Z2613⟩,⟨Z3820,(R Z7643 u28 28),Z3820,Z3820⟩⟩,⟨⟨Z782,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z782,Z782⟩,⟨(R u38 Z1729 38),Z6044,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2958 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4139 u20 20) u84 84),(R (R (R Z7849 u44 44) u47 47) u116 116),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4435 u107 107),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1103,Z5465,Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R Z6288 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3390,Z7055,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4914 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5628 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z6512,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3619,Z7454,Z3619,Z3619⟩⟩,⟨⟨Z635,(R (R Z5088 u20 20) u84 84),Z635,Z635⟩,⟨Z1580,(R Z5833 u117 117),Z1580,Z1580⟩,⟨Z2669,Z6724,Z2669,Z2669⟩,⟨Z3868,(R Z7733 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z830 1),Z5210,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1770,(R Z6092 u47 47),Z1770,Z1770⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6870 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4169 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4237 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5254 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),(R Z6162 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6925,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z297 u102 102),Z4567,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1145 7),Z5501,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,Z6350,Z2180,Z2180⟩,⟨Z3472,(R (R Z7168 u44 44) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z484,Z4971,Z484,Z484⟩,⟨Z1387,Z5691,Z1387,Z1387⟩,⟨(R u104 Z2495 104),Z6580,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3719,Z7539,Z3719,Z3719⟩⟩,⟨⟨Z683,(R (R Z5115 u20 20) u84 84),Z683,Z683⟩,⟨Z1640,Z5978,Z1640,Z1640⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6782,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z4067,(R (R (R Z7764 u28 28) u44 44) u116 116),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4343,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z5298,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u117 117),Z6208,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3321,Z6959,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z329 71),Z4627,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1196,(R Z5557 u107 107),Z1196,Z1196⟩,⟨Z2285,Z6408,Z2285,Z2285⟩,⟨Z3531,Z7294,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z581 76),Z5019,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5772,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2560,(R Z6646 u116 116),Z2560,Z2560⟩,⟨Z3778,Z7612,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5136 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z6016 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2946 57),Z6818,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4108 u117 117),(R (R Z7813 u44 44) u116 116),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4399,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5434 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2019 71),(R Z6254 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,Z7002,Z3357,Z3357⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4696 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5609,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2332,Z6466,Z2332,Z2332⟩,⟨Z3589,(R (R Z7359 u28 28) u47 47),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5058 u20 20) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1541 126),(R (R Z5803 u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2626,(R (R Z6702 u47 47) u116 116),Z2626,Z2626⟩,⟨Z3835,(R (R Z7650 u28 28) u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1746,Z6054,Z1746,Z1746⟩,⟨(R u121 Z2962 121),(R Z6852 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4450,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R Z5475 u107 107),Z1113,Z1113⟩,⟨(R u121 Z2115 121),Z6300,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,Z7060,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4919 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5634 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2429,Z6532,Z2429,Z2429⟩,⟨Z3645,(R Z7472 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1600 u79 79),Z5845,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6732,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3876,(R (R Z7738 u28 28) u47 47),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z847 65),Z5217,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,Z6100,Z1797,Z1797⟩,⟨(R u57 Z3034 57),(R (R Z6879 u44 44) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33208 ok33208)
