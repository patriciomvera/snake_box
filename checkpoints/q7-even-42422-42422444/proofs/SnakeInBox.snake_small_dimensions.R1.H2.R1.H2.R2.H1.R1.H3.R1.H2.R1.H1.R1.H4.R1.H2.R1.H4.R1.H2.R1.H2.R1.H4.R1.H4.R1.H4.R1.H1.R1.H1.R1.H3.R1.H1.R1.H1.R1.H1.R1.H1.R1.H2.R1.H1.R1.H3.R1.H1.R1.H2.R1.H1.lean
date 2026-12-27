import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131951865233436) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 1026919678201331764) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 1130500273559961622) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007253) (lf 7231979437793722482700) (lf 2007253) (lf 2007253))) (node (node (lf 79174032212100) (lf 14630469704) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 954865381221662778) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 1130514568553513002) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244321) (lf 882806692101259286) (lf 3244321) (lf 3244321))) (node (node (lf 1450129) (lf 864776895194464284) (lf 1450129) (lf 1450129)) (node (lf 3557179428) (lf 1035951066443415624) (lf 3557179428) (lf 3557179428)) (node (lf 6510280736) (lf 7305577260705321746440) (lf 6510280736) (lf 6510280736)) (node (lf 13691347020) (lf 765702103586127908) (lf 13691347020) (lf 13691347020))) (node (node (lf 4228128799) (lf 9150566939844758159404) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 9150621013826612281444) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076604459) (lf 7453367386077380771848) (lf 61030076604459) (lf 61030076604459)) (node (lf 864793392365174842) (lf 909835988728627270) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 1597573) (lf 12080037940) (lf 1597573) (lf 1597573)) (node (lf 11879637157) (lf 954868679756480566) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 138001460477978) (lf 42336164282380) (lf 42336164282380)) (node (lf 16779215084) (lf 855765297221812244) (lf 16779215084) (lf 16779215084))) (node (node (lf 81000834017446539126980612) (lf 14227947604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8855464078357723643962) (lf 4228243495) (lf 4228243495)) (node (lf 5973385289) (lf 138002266783818) (lf 5973385289) (lf 5973385289)) (node (lf 3178801) (lf 8191327228716233981974) (lf 3178801) (lf 3178801))) (node (node (lf 46732801122309) (lf 8855473069064303984668) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953526453) (lf 954875278302806092) (lf 12953526453) (lf 12953526453)) (node (lf 15504007331) (lf 101164196773896) (lf 15504007331) (lf 15504007331)) (node (lf 16643981323) (lf 8781442903887011250214) (lf 16643981323) (lf 16643981323))) (node (node (lf 53330676293661) (lf 1008905279020384308) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1130494775062216712) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929871) (lf 5534689831825006821388) (lf 62129856929871) (lf 62129856929871)) (node (lf 1080969471201902599) (lf 7969885257028256448574) (lf 1080969471201902599) (lf 1080969471201902599)))) (node (node (node (lf 4630585349) (lf 13690830902) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 981901273039798326) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1130512368859136032) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 385041) (lf 131956697071716) (lf 385041) (lf 385041)) (node (lf 62126769446929) (lf 954868681233039424) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 1130525565414785092) (lf 1794139) (lf 1794139)) (node (lf 3293511) (lf 107764488110106) (lf 3293511) (lf 3293511))) (node (node (lf 3691175955) (lf 1008900880973873196) (lf 3691175955) (lf 3691175955)) (node (lf 137451504287914) (lf 1008922871877861460) (lf 137451504287914) (lf 137451504287914)) (node (lf 57731273482279) (lf 6494001586253917896712) (lf 57731273482279) (lf 57731273482279)) (node (lf 864785695783780396) (lf 891803992664358950) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 1008911880453079184) (lf 954862082686779444) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 137998104739852) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974385) (lf 675616911664529420) (lf 1974385) (lf 1974385)) (node (lf 119856096428122) (lf 999906876395864132) (lf 119856096428122) (lf 119856096428122)))) (node (node (node (lf 13221798021) (lf 126456320278586) (lf 13221798021) (lf 13221798021)) (node (lf 837765199746654346) (lf 1080989262411497526) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 745555) (lf 1130500274633703462) (lf 745555) (lf 745555)) (node (lf 3178773) (lf 891794097059708948) (lf 3178773) (lf 3178773))) (node (node (lf 1187857) (lf 8855211860285916020764) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 1116998268758081600) (lf 16174686353) (lf 16174686353)) (node (lf 6376087631) (lf 138004682096744) (lf 6376087631) (lf 6376087631)) (node (lf 1105931) (lf 891813892027105312) (lf 1105931) (lf 1105931))) (node (node (lf 1286173) (lf 981879282807144492) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 9150612001129799385178) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870067985174806694) (lf 792708308187611144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1035926879670681652) (lf 891806191687614506) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 12013887651) (lf 8412670159695316156468) (lf 12013887651) (lf 12013887651)) (node (lf 126457193447558) (lf 137998641610772) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007267) (lf 720652913172807692) (lf 2007267) (lf 2007267)) (lf 131950724382826)))) (node (node (node (node (lf 286727) (lf 102266124582956) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 9150666023434607001652) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 1103490770423824406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 868424) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 8043699252721969889338) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098997070630109332) (lf 1130534359763107882) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227941) (lf 999900282413105174) (lf 3227941) (lf 3227941))) (node (node (lf 1812127763) (lf 85769021095964) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 1035953265466703944) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272225) (lf 666607518621007880) (lf 15101272225) (lf 15101272225)) (node (lf 14630871130) (lf 972878685588357156) (lf 14630871130) (lf 14630871130))) (node (node (lf 6375596059) (lf 8486529189186280128556) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1080990361923174502) (lf 5033730115) (lf 5033730115)) (node (lf 60480320782378) (lf 7453376393276635529224) (lf 60480320782378) (lf 60480320782378)) (node (lf 981886982677020730) (lf 1071965575314260038) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 1597575) (lf 112162266251316) (lf 1597575) (lf 1597575)) (node (lf 11879637129) (lf 1035933474257109046) (lf 11879637129) (lf 11879637129)) (node (lf 13758980237) (lf 138002265882650) (lf 13758980237) (lf 13758980237)) (node (lf 770110) (lf 81370839990292) (lf 770110) (lf 770110))) (node (node (lf 95118293049477) (lf 125358956118106) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 9150620990736868098106) (lf 11879702695) (lf 11879702695)) (node (lf 8120901705) (lf 138004682702958) (lf 8120901705) (lf 8120901705)) (node (lf 3309873) (lf 909815090625380378) (lf 3309873) (lf 3309873))) (node (node (lf 117110136283283) (lf 7527082324569524437036) (lf 117110136283283) (lf 117110136283283)) (node (lf 136352328261812) (lf 9150593979034708475980) (lf 136352328261812) (lf 136352328261812)) (node (lf 57181383442500) (lf 999873890375385096) (lf 57181383442500) (lf 57181383442500)) (node (lf 85771235541020) (lf 909828290939273254) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 10625756967207516225552) (lf 837768491569725492) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530236715075) (lf 1130507969201946632) (lf 55530236715075) (lf 55530236715075)) (node (lf 7584211023) (lf 6124985642184786214924) (lf 7584211023) (lf 7584211023)) (node (lf 119856096297032) (lf 7969903271426765963326) (lf 119856096297032) (lf 119856096297032)))) (node (node (node (lf 2483200005) (lf 15301640246) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 1080980466318344246) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174915729) (lf 1130534359092019232) (lf 16174915729) (lf 16174915729)) (node (lf 3326217) (lf 7453250299084138692628) (lf 3326217) (lf 3326217))) (node (node (lf 647215) (lf 136354877866086) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 981890278997311552) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51683154083914) (lf 1103500669249847366) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244363) (lf 999903577189629978) (lf 3244363) (lf 3244363))) (node (node (lf 86871553228934) (lf 7084387488397454164012) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592315) (lf 9150611997831264501844) (lf 4362592315) (lf 4362592315)) (node (lf 61029808365607) (lf 7305658325498614562824) (lf 61029808365607) (lf 61029808365607)) (node (lf 94565113888779) (lf 7010555475006696325162) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 2885984291) (lf 98963160629300) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 1130496974353940492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584202800) (lf 792710503452590092) (lf 7584202800) (lf 7584202800)) (node (lf 1117012563684425818) (lf 972886378143219782) (lf 1117012563684425818) (lf 1117012563684425818)))) (node (node (node (lf 319495) (lf 12885491776) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 1117019159478976566) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1130511269750145062) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 999880488116797460) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 810733701947621404) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1026932871938015304) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195679) (lf 5903588682303826657288) (lf 123710025195679) (lf 123710025195679)) (node (lf 11543863340) (lf 8191237162221244547104) (lf 11543863340) (lf 11543863340))) (node (node (lf 18143888187405) (lf 918828889097732140) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1117012562409242714) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642343) (lf 909828288926007304) (lf 66528037642343) (lf 66528037642343)) (node (lf 1080962875944468532) (lf 891817192172601406) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 55528894341157) (lf 9150539922645040398388) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745223) (lf 1130496974890811412) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023651) (lf 828753600296828940) (lf 2023651) (lf 2023651)) (lf 98966515908636)))) (node (node (node (node (lf 286739) (lf 116559775957036) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 954865381221548086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981896882577490058) (lf 137998776467478) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905775325369) (lf 5903633724897170210836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1663115) (lf 119860458373196) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 954865382698156090) (lf 1433647) (lf 1433647)) (node (lf 6376071239) (lf 1130512369932877872) (lf 6376071239) (lf 6376071239)) (node (lf 3260711) (lf 7969849206241004863510) (lf 3260711) (lf 3260711))) (node (node (lf 12013707411) (lf 981870487788011548) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 126450951569480) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7181475939) (lf 7010438362724686807048) (lf 7181475939) (lf 7181475939)) (node (lf 15301959780) (lf 8191237164420267802660) (lf 15301959780) (lf 15301959780))) (node (node (lf 10805829783) (lf 1035922479409578028) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1130480481410842632) (lf 13356277955) (lf 13356277955)) (node (lf 16175177901) (lf 8781541966586139164680) (lf 16175177901) (lf 16175177901)) (node (lf 102263641948218) (lf 118759604682840) (lf 102263641948218) (lf 102263641948218)))) (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 116553870278710) (lf 12416491657) (lf 12416491657)) (node (lf 13758931085) (lf 1130493677161185312) (lf 13758931085) (lf 13758931085)) (node (lf 3219847) (lf 7305631310497920057364) (lf 3219847) (lf 3219847))) (node (node (lf 6346382602072256233604) (lf 136354072559706) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 981890277923422272) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 1130522266477199422) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 765702099425329178) (lf 3350935) (lf 3350935))) (node (node (lf 117110136283269) (lf 8412526040109193527340) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 8855473095452583051340) (lf 32439015923739) (lf 32439015923739)) (node (lf 125909316706469) (lf 7453205256490795139080) (lf 125909316706469) (lf 125909316706469)) (node (lf 954848892238331932) (lf 1071957877524906022) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 123708011454623) (lf 864790089333997620) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 1130514566271811592) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960495) (lf 7010429357724455305228) (lf 7449960495) (lf 7449960495)) (node (lf 112157300195339) (lf 8781623061066245931070) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 10000343173) (lf 16643981366) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1035947767908483126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16107798672) (lf 138001058660388) (lf 16107798672) (lf 16107798672)) (node (lf 3260685) (lf 882806691967041556) (lf 3260685) (lf 3260685))) (node (node (lf 1302673) (lf 6641602571436743295004) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 8855446067257749012544) (lf 12953460911) (lf 12953460911)) (node (lf 137453853434058) (lf 138001997692998) (lf 137453853434058) (lf 137453853434058)) (node (lf 3318163) (lf 7305649331493499338784) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 9150422824656682041388) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576148527) (lf 1117009263874359380) (lf 34638576148527) (lf 34638576148527)) (node (lf 127008828350631) (lf 6494019600652427411464) (lf 127008828350631) (lf 127008828350631)) (node (lf 1116987274916986924) (lf 891813892698193962) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 6644129827) (lf 8043699249423435006004) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 1130511268005314572) (lf 1630279) (lf 1630279)) (node (lf 16175177905) (lf 972854491231764492) (lf 16175177905) (lf 16175177905)) (node (lf 1117015860944044043) (lf 999910174930747466) (lf 1117015860944044043) (lf 1117015860944044043)))) (node (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (node (lf 26391299309604) (lf 7527136375461634375738) (lf 26391299309604) (lf 26391299309604)) (node (lf 46734814781461) (lf 1130525563401519142) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293463) (lf 972859988789903382) (lf 3293463) (lf 3293463))) (node (node (lf 10805715085) (lf 954848888547098652) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 1026937269984591944) (lf 12550840499) (lf 12550840499)) (node (lf 15034212510) (lf 7010393326728413020168) (lf 15034212510) (lf 15034212510)) (node (lf 1138742) (lf 8191246169420499304480) (lf 1138742) (lf 1138742))) (node (node (lf 87971467526284) (lf 8486457131592242069548) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738289045536) (lf 9150612004428334268512) (lf 35738289045536) (lf 35738289045536)) (node (lf 62129454227529) (lf 1071957875511640072) (lf 62129454227529) (lf 62129454227529)) (node (lf 105562444922934) (lf 104465953521726) (lf 105562444922934) (lf 105562444922934))) (node (node (lf 11611185315) (lf 981883681927544884) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 1130514567077117972) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056403) (lf 7453250294686092181516) (lf 2056403) (lf 2056403)) (lf 10469572636)))) (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 102261695397942) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 137999849668634) (lf 1679437) (lf 1679437)) (node (lf 136905573990584) (lf 675621314945531924) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 42333143932933) (lf 119860995244116) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449485359) (lf 981886980462428218) (lf 7449485359) (lf 7449485359)) (node (lf 6375923735) (lf 1130534360165761072) (lf 6375923735) (lf 6375923735)) (node (lf 3195179) (lf 7969885235038023893014) (lf 3195179) (lf 3195179))) (node (node (lf 945853788350218387) (lf 1026906484061798428) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 34638307680279) (lf 136347495776328) (lf 34638307680279) (lf 34638307680279)) (node (lf 15504023779) (lf 8191029983444245594120) (lf 15504023779) (lf 15504023779)) (node (lf 1138794) (lf 7305676356389798494246) (lf 1138794) (lf 1138794))) (node (node (lf 14966579351) (lf 1116987273641803820) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 1130485978969063432) (lf 13624729795) (lf 13624729795)) (node (lf 1080994217999302828) (lf 972852293282758664) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 981890281211904064) (lf 130854232637544) (lf 981890281211904064) (lf 981890281211904064)))) (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (node (lf 96768164659336) (lf 136347495497782) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 138001058627616) (lf 5302214727) (lf 5302214727)) (node (lf 3285391) (lf 720657311219318804) (lf 3285391) (lf 3285391))) (node (node (lf 7527046286980775231620) (lf 131956428636256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 8412634137495366893632) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007636) (lf 1103490773510832196) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342661) (lf 855775192826560538) (lf 3342661) (lf 3342661))) (node (node (lf 954862087049461892) (lf 94562832269356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32438948806682) (lf 981901274113589332) (lf 32438948806682) (lf 32438948806682)) (node (lf 1099004218327990436) (lf 6493992579054663139336) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1080949681804935196) (lf 855775195645329446) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 123708011454609) (lf 8265006135112823734324) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 137997836943368) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957436235950) (lf 7969660049559096819724) (lf 131957436235950) (lf 131957436235950)) (node (lf 1008922873824018516) (lf 7969885260326791331908) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 11074117765) (lf 116560715481146) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 123152416636982) (lf 102815948431523) (lf 102815948431523)) (node (lf 696403) (lf 1130525563267301412) (lf 696403) (lf 696403)) (node (lf 3244303) (lf 8191237155624174780436) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 8043555121041219354652) (lf 1302663) (lf 1302663)) (node (lf 132504104607917) (lf 1035933474525855808) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338139) (lf 1130534361910591562) (lf 6510338139) (lf 6510338139)) (node (lf 3342703) (lf 765699904562872352) (lf 3342703) (lf 3342703))) (node (node (lf 85231410240267290920763402) (lf 8412580083304722071596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 8855446081551400173658) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108016365720846502) (lf 7010555456314998652936) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 98965106786356) (lf 7453340383171314171946) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 15235063971) (lf 8855355988668131672116) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1130525561656688652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 7305631306099873546252) (lf 679987) (lf 679987)) (lf 1117018061242564708))) (node (node (node (lf 9740205138888510980100) (lf 131954281152576) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 8486367067296275890234) (lf 97318390292621) (lf 97318390292621)) (node (lf 396363501956268052) (lf 138001058709546) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083))) (node (node (lf 11879456905) (lf 837755297430192156) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 1008926169741606984) (lf 12550824083) (lf 12550824083)) (node (lf 6510329944) (lf 5534689829625983565832) (lf 6510329944) (lf 6510329944)) (node (lf 1105992) (lf 828753601907441700) (lf 1105992) (lf 1105992))) (node (node (lf 87971467526284) (lf 8412697176895033917484) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691323553) (lf 1117015860944126048) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282160193960349040712) (lf 8191210127429340741640) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 126453166161974) (lf 972885284000301124) (lf 126453166161974) (lf 126453166161974))) (node (node (lf 125906229436579) (lf 8486511179185817124916) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1130491477466808342) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 792710507210866700) (lf 1728691) (lf 1728691)) (lf 123155772080156))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 8855464075059188760628) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 138001058545686) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007221) (lf 7305766414088694906892) (lf 2007221) (lf 2007221))) (node (node (lf 1138699) (lf 15033172040) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 981886979388538938) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 1130522265135022122) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277089) (lf 891813891356016662) (lf 3277089) (lf 3277089))) (node (node (lf 1204243) (lf 8043645193033766928412) (lf 1204243) (lf 1204243)) (node (lf 3557179412) (lf 123152416637000) (lf 3557179412) (lf 3557179412)) (node (lf 15101321433) (lf 7453151213295266594824) (lf 15101321433) (lf 15101321433)) (node (lf 14228185172) (lf 7010555471708161441828) (lf 14228185172) (lf 14228185172))) (node (node (lf 6375612447) (lf 1008900881645305900) (lf 6375612447) (lf 6375612447)) (node (lf 106115221553312) (lf 1080989262411546724) (lf 106115221553312) (lf 106115221553312)) (node (lf 58830516477995) (lf 7969876220142187741192) (lf 58830516477995) (lf 58830516477995)) (node (lf 102263910105146) (lf 972886383511928902) (lf 102263910105146) (lf 102263910105146)))) (node (node (node (lf 1138823) (lf 102266661453876) (lf 1138823) (lf 1138823)) (node (lf 12416508069) (lf 981890277923356726) (lf 12416508069) (lf 12416508069)) (node (lf 5167939596) (lf 138001863180314) (lf 5167939596) (lf 5167939596)) (node (lf 7449862207) (lf 891794094777647124) (lf 7449862207) (lf 7449862207))) (node (node (lf 81000834017453136398098442) (lf 131955623329876) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 9150611983537613340730) (lf 7449468967) (lf 7449468967)) (node (lf 8120901717) (lf 138003206307928) (lf 8120901717) (lf 8120901717)) (node (lf 3211569) (lf 765699900402040858) (lf 3211569) (lf 3211569))) (node (node (lf 10182981046450943836164) (lf 1080949679992946716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184565) (lf 9150539935839179931724) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 855758700152045576) (lf 1876069) (lf 1876069)) (node (lf 16644137080) (lf 855785095410728998) (lf 16644137080) (lf 16644137080))) (node (node (lf 10625612834976808796176) (lf 98963160481844) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 1130496974085505032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929839) (lf 666609712409772044) (lf 62129856929839) (lf 62129856929839)) (node (lf 1116998270033264704) (lf 8191246185913173721150) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 1409392645) (lf 14227767350) (lf 1409392645) (lf 1409392645)) (node (lf 25841543503907) (lf 1008922871206674486) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449862223) (lf 1130514567882424352) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 6494019607249497178132) (lf 3227913) (lf 3227913))) (node (node (lf 647185) (lf 136354743648356) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 8265123235300205346880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905947) (lf 138001863475268) (lf 52232909905947) (lf 52232909905947)) (node (lf 3342663) (lf 108863999754266) (lf 3342663) (lf 3342663))) (node (node (lf 3691241495) (lf 94565113970732) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 828753600028393480) (lf 61029942616135) (lf 61029942616135)) (node (lf 981879282806915079) (lf 909818391173873702) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 1008911880453062800) (lf 981883680853655604) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182341) (lf 1130491476795719692) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856913457) (lf 738667307118837772) (lf 62129856913457) (lf 62129856913457)) (node (lf 1080983766665396314) (lf 909835983359918150) (lf 1080983766665396314) (lf 1080983766665396314)))) (node (node (node (lf 1105927) (lf 12483117114) (lf 1105927) (lf 1105927)) (node (lf 837764100167843978) (lf 1117018059967332406) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698586323) (lf 134702523793446) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 7969903248337021779988) (lf 3195157) (lf 3195157))) (node (node (lf 1140957193) (lf 810733699665920028) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 954875276826345544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 778331) (lf 5460866824533992112136) (lf 778331) (lf 778331)) (node (lf 136348770959367) (lf 101165808025632) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 18143888236565) (lf 1008900880974020652) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935485086) (lf 1035947768177016922) (lf 105565935485086) (lf 105565935485086)) (node (lf 62129454243941) (lf 855785093397463048) (lf 62129454243941) (lf 62129454243941)) (node (lf 98965107064884) (lf 8781541985277836836906) (lf 98965107064884) (lf 98965107064884))) (node (node (lf 15235113123) (lf 8486457135990288580660) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1130491477332590612) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007251) (lf 7010501415318493364236) (lf 2007251) (lf 2007251)) (lf 136348770959466)))) (node (node (node (node (lf 548871) (lf 105564659515436) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 864793387331960886) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 1130512368188047382) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121024600) (lf 7969885229540465754124) (lf 8121024600) (lf 8121024600))) (node (node (lf 614411) (lf 16107044936) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 918836585679126586) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9002984002601856041108) (lf 138001058758704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162407) (lf 101165136936982) (lf 3162407) (lf 3162407))) (node (node (lf 3422773267) (lf 918820093004709916) (lf 3422773267) (lf 3422773267)) (node (lf 99517816152213) (lf 125351439925320) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709958062240) (lf 675614712641273864) (lf 123709958062240) (lf 123709958062240)) (node (lf 15033491552) (lf 101166076461092) (lf 15033491552) (lf 15033491552))) (node (node (lf 4228112407) (lf 1026915280154820652) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1117019159479009382) (lf 5033746499) (lf 5033746499)) (node (lf 58830449360938) (lf 7969885227341442498568) (lf 58830449360938) (lf 58830449360938)) (node (lf 1026922978950807610) (lf 972888582535184458) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 1204363) (lf 116560312827956) (lf 1204363) (lf 1204363)) (node (lf 12416508041) (lf 105560230330422) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 138003608223770) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162371) (lf 6272613642368306118676) (lf 3162371) (lf 3162371))) (node (node (lf 112710479093893) (lf 126458467762266) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 1116994970223198266) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 1130511271360757822) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244351) (lf 972865486348091418) (lf 3244351) (lf 3244351))) (node (node (lf 99516339626117) (lf 7822230229749414133804) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 8486529206778466173004) (lf 1531963) (lf 1531963)) (node (lf 57181383442468) (lf 74773770223624) (lf 57181383442468) (lf 57181383442468)) (node (lf 837755301926486044) (lf 972878685722574886) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10625756967207516209168) (lf 8043618184630142189620) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 46734412161093) (lf 1130511267736879112) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960551) (lf 6272559594774731063308) (lf 7449960551) (lf 7449960551)) (node (lf 126452897726536) (lf 909831585313407038) (lf 126452897726536) (lf 126452897726536)))) (node (node (node (lf 4630683653) (lf 15435874358) (lf 4630683653) (lf 4630683653)) (node (lf 58827831894059) (lf 1117009263874179126) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079569) (lf 1130494776941264932) (lf 16175079569) (lf 16175079569)) (node (lf 3178765) (lf 7010555462912068419604) (lf 3178765) (lf 3178765))) (node (node (lf 81605370723245044590002182) (lf 16107044970) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333661712) (lf 8855419045659984740416) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 51683154083866) (lf 1130522267014070342) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260747) (lf 972886377069330458) (lf 3260747) (lf 3260747))) (node (node (lf 10134634630) (lf 837764093523214380) (lf 10134634630) (lf 10134634630)) (node (lf 35738356211759) (lf 1035944469642133588) (lf 35738356211759) (lf 35738356211759)) (node (lf 56631493189671) (lf 7453232278088559411208) (lf 56631493189671) (lf 56631493189671)) (node (lf 94567328989228) (lf 7305703380186586021930) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 2886000675) (lf 1080962874132201524) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 1130500272888872972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584153648) (lf 855760899175301132) (lf 7584153648) (lf 7584153648)) (node (lf 1026943869403299936) (lf 999907975907491910) (lf 1026943869403299936) (lf 1026943869403299936)))) (node (node (node (lf 581639) (lf 112163071557696) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 136347495776310) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1130512369261789222) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 765694402843852822) (lf 3211543) (lf 3211543))) (node (node (lf 3288473609) (lf 837755296490635292) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 1117004865827602504) (lf 3557187603) (lf 3557187603)) (node (lf 15034212570) (lf 6051162634893771505672) (lf 15034212570) (lf 15034212570)) (node (lf 12080021515) (lf 882793494874718240) (lf 12080021515) (lf 12080021515))) (node (node (lf 15944663597068) (lf 9150503889449974857772) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738289045536) (lf 9150666044325327929434) (lf 35738289045536) (lf 35738289045536)) (node (lf 62129454243913) (lf 972878683709308936) (lf 62129454243913) (lf 62129454243913)) (node (lf 1116991672695062580) (lf 909831590682116158) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 10773132750418740527108) (lf 8265123228703135580212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 1130507970007253012) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023635) (lf 6494019602851450667020) (lf 2023635) (lf 2023635)) (lf 10469425180)))) (node (node (node (node (lf 548883) (lf 119858310889516) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 981886979388424246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112163810721930) (lf 1130534358420930582) (lf 112163810721930) (lf 112163810721930)) (node (lf 136905708437720) (lf 6272568606372032331796) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1155085) (lf 125358016593996) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 9150539925943575281722) (lf 3288719403) (lf 3288719403)) (node (lf 6376071191) (lf 1130514568956166192) (lf 6376071191) (lf 6376071191)) (node (lf 3309863) (lf 8191210135125922136086) (lf 3309863) (lf 3309863))) (node (node (lf 14161191059) (lf 9150566931048665137180) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 1080990361923141704) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181492323) (lf 7231799291609604079624) (lf 7181492323) (lf 7181492323)) (node (lf 15436144742) (lf 8191246171619522560036) (lf 15436144742) (lf 15436144742))) (node (node (lf 12819112095) (lf 8855473077860397006892) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1103463281693196296) (lf 13624713411) (lf 13624713411)) (node (lf 15906676941) (lf 8191264170624869285896) (lf 15906676941) (lf 15906676941)) (node (lf 102263910383674) (lf 1071975470918910040) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (node (lf 12416589961) (lf 123151745351734) (lf 12416589961) (lf 12416589961)) (node (lf 15906480269) (lf 1130494776672829472) (lf 15906480269) (lf 15906480269)) (node (lf 3227907) (lf 7453205263087864905748) (lf 3227907) (lf 3227907))) (node (node (lf 7526974222789667537028) (lf 125359358771296) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 1008911876090298432) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930389) (lf 1130525565012131902) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178821) (lf 792723697592205338) (lf 3178821) (lf 3178821))) (node (node (lf 810733704834072708) (lf 810742498040643628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34088820293674) (lf 1117004865827848268) (lf 34088820293674) (lf 34088820293674)) (node (lf 130307497435301) (lf 8191075019440519381000) (lf 130307497435301) (lf 130307497435301)) (node (lf 1026906486007955484) (lf 7305766428382346068006) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 106113677893777) (lf 7527136372163099492404) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 1103500665089097736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 110620845065368920025317422) (lf 7231790286609372577804) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 112159515033676) (lf 999903577860980798) (lf 112159515033676) (lf 112159515033676)))) (node (node (node (lf 11074084997) (lf 105565599039546) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 119853881704502) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 131956429389968) (lf 1130507971080994852) (lf 131956429389968) (lf 131956429389968)) (node (lf 3293453) (lf 891813891221798932) (lf 3293453) (lf 3293453))) (node (node (lf 1433745) (lf 774704902646890524) (lf 1433745) (lf 1433745)) (node (lf 16174686383) (lf 1026926275271098432) (lf 16174686383) (lf 16174686383)) (node (lf 137453652033738) (lf 1130534361642156102) (lf 137453652033738) (lf 137453652033738)) (node (lf 3342697) (lf 738678306798600224) (lf 3342697) (lf 3342697))) (node (node (lf 50031738724379) (lf 864785691287486508) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 8412724223781565628506) (lf 4228341815) (lf 4228341815)) (node (lf 135805726941351) (lf 7010528434717234380808) (lf 135805726941351) (lf 135805726941351)) (node (lf 98965375074356) (lf 972878685991010346) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 11208532131) (lf 8265060178308352278580) (lf 11208532131) (lf 11208532131)) (node (lf 5302198343) (lf 1103490769752735756) (lf 5302198343) (lf 5302198343)) (node (lf 132507124990128) (lf 76972793479180) (lf 132507124990128) (lf 132507124990128)) (node (lf 125351439925259) (lf 1071967769371410506) (lf 125351439925259) (lf 125351439925259)))) (node (node (node (lf 1630343) (lf 125357211287616) (lf 1630343) (lf 1630343)) (node (lf 26391299309580) (lf 7822284280641524072506) (lf 26391299309580) (lf 26391299309580)) (node (lf 48933972254741) (lf 137999850209318) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162395) (lf 999881586956779542) (lf 3162395) (lf 3162395))) (node (node (lf 11879456909) (lf 1026906483658768412) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 116555346772040) (lf 12148170915) (lf 12148170915)) (node (lf 14967062686) (lf 7305541231908302716936) (lf 14967062686) (lf 14967062686)) (node (lf 12482723851) (lf 891800694129475616) (lf 12482723851) (lf 12482723851))) (node (node (lf 10738704532) (lf 954857686116761644) (lf 10738704532) (lf 10738704532)) (node (lf 4362469408) (lf 1035951066711900256) (lf 4362469408) (lf 4362469408)) (node (lf 66527500738633) (lf 7305766411889671651336) (lf 66527500738633) (lf 66527500738633)) (node (lf 9060286518) (lf 1071961177267748926) (lf 9060286518) (lf 9060286518))) (node (node (lf 12148056227) (lf 8855419039062914973748) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 1130525562193559572) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056371) (lf 765688909446594572) (lf 2056371) (lf 2056371)) (lf 112160655638556)))) (node (node (node (node (lf 1138821) (lf 11543593004) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 1080966172666970166) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 138000118136858) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056411) (lf 738671705165348884) (lf 2056411) (lf 2056411))) (node (node (lf 42334217805837) (lf 123159530176596) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 8855419042361449857082) (lf 3154468903) (lf 3154468903)) (node (lf 51682952757318) (lf 138001461477438) (lf 51682952757318) (lf 51682952757318)) (node (lf 3244331) (lf 8191246163922941165590) (lf 3244331) (lf 3244331))) (node (node (lf 1220629) (lf 8855464061865049227292) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1117024657037197384) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 675614717875765256) (lf 15369789635) (lf 15369789635)) (node (lf 16107233392) (lf 8781415882289246978086) (lf 16107233392) (lf 16107233392))) (node (node (lf 14966841503) (lf 9150666019036560490540) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 137997836304392) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 8781623031379431981064) (lf 1957999) (lf 1957999)) (node (lf 1026926277485690944) (lf 7969876249829001691198) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 872488965) (lf 12482723894) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 954875276826345526) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 1130507970812559392) (lf 6375989323) (lf 6375989323)) (node (lf 3293443) (lf 6272631656766815633428) (lf 3293443) (lf 3293443))) (node (node (lf 139275) (lf 136354475212896) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 918839884214009920) (lf 1450033) (lf 1450033)) (node (lf 16644776148) (lf 1130512371275055172) (lf 16644776148) (lf 16644776148)) (node (lf 3162439) (lf 792726996127137818) (lf 3162439) (lf 3162439))) (node (node (lf 7822230220957683957892) (lf 918828887084285996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078634) (lf 8855419056655101018196) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9003074083391570215076) (lf 7305649318299359805448) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 810742500255236140) (lf 8781505954281794551846) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 864779649745649808) (lf 864790091615698996) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182403) (lf 1130534357481406472) (lf 125908377182403) (lf 125908377182403)) (node (lf 16108085422) (lf 8191020978444014092300) (lf 16108085422) (lf 16108085422)) (node (lf 1035947770123173978) (lf 8191246189211708604484) (lf 1035947770123173978) (lf 1035947770123173978)))) (node (node (node (lf 13221601413) (lf 119859250413626) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 1080987063388209206) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 137999715991588) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 7453376399873705295892) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 8412490002516081475612) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 8855473088855513284672) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510338139) (lf 1130534362850115672) (lf 6510338139) (lf 6510338139)) (node (lf 3252619) (lf 7305703374689027883040) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 864785693569187884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 9150593986731289870426) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1071983720075411622) (lf 7305703361494888349704) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 918833289358835764) (lf 7969849217236121141290) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 11476983971) (lf 9150503893848021368884) (lf 11476983971) (lf 11476983971)) (node (lf 13356253318) (lf 137998105378828) (lf 13356253318) (lf 13356253318)) (node (lf 6577340466) (lf 7453205258689818394636) (lf 6577340466) (lf 6577340466)) (lf 126453166194790))) (node (node (node (lf 9740205138888510980100) (lf 136352327729216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 864793390150582330) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734747664404) (lf 1130507971483648042) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293467) (lf 7305703369191469744150) (lf 3293467) (lf 3293467))) (node (node (lf 1187977) (lf 7527109337371195686940) (lf 1187977) (lf 1187977)) (node (lf 837768498751226002) (lf 119853881704520) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332622901280) (lf 666607513386516488) (lf 53332622901280) (lf 53332622901280)) (node (lf 1138760) (lf 7010528450110397169700) (lf 1138760) (lf 1138760))) (node (node (lf 1302559) (lf 8486484153190006341676) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 9150666047623862812768) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282196226605860028488) (lf 855758702970912776) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 9060565046) (lf 999906881764573252) (lf 9060565046) (lf 9060565046))) (node (node (lf 12148121765) (lf 1008905279691817012) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 1130493676490096662) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056518695862450) (lf 855785093665898508) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125354795368476))))) (node (node (node (node (node (lf 286725) (lf 98967589650476) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1080962874132480052) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1130507970141470742) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 7453340366678639755276) (lf 16712130791) (lf 16712130791))) (node (node (lf 106507) (lf 15301640264) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 1008908577555415098) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 1130525563669954602) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178789) (lf 909828289865531414) (lf 3178789) (lf 3178789))) (node (node (lf 1543675923) (lf 864776897476165660) (lf 1543675923) (lf 1543675923)) (node (lf 29140413874196) (lf 1080987063388209224) (lf 29140413874196) (lf 29140413874196)) (node (lf 123710025179297) (lf 7969660047360073564168) (lf 123710025179297) (lf 123710025179297)) (node (lf 14228217940) (lf 7305703376888051138596) (lf 14228217940) (lf 14228217940))) (node (node (lf 2080595991) (lf 8855446056262632734764) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1117018059967381604) (lf 1597507) (lf 1597507)) (node (lf 60480320979018) (lf 8191237149027105013768) (lf 60480320979018) (lf 60480320979018)) (node (lf 918836587893719098) (lf 999907981276201030) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 1008911876090232886) (lf 11208532105) (lf 11208532105)) (node (lf 13758980293) (lf 134703462531098) (lf 13758980293) (lf 13758980293)) (node (lf 901214) (lf 909808493555564564) (lf 901214) (lf 901214))) (node (node (lf 95118293082253) (lf 136353669906516) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 1035930175990972474) (lf 7449600047) (lf 7449600047)) (node (lf 6510288969) (lf 138003608961118) (lf 6510288969) (lf 6510288969)) (node (lf 3244337) (lf 855771894291628058) (lf 3244337) (lf 3244337))) (node (node (lf 99516339626131) (lf 1116978477548781596) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 9150566957436944203852) (lf 16711622837) (lf 16711622837)) (node (lf 57731139264581) (lf 891787497707880456) (lf 57731139264581) (lf 57731139264581)) (node (lf 774704907143184412) (lf 882806693175001126) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 10625756950164884652048) (lf 1116991671687888948) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 1130500272620437512) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 5903624713299868942348) (lf 7584211047) (lf 7584211047)) (node (lf 116553870278663) (lf 891817186803892286) (lf 116553870278663) (lf 116553870278663)))) (node (node (node (lf 2483134469) (lf 14630469686) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 1026937269984591926) (lf 32438747504683) (lf 32438747504683)) (node (lf 16175079629) (lf 1130525562998865952) (lf 16175079629) (lf 16175079629)) (node (lf 3260681) (lf 7010528441314304147476) (lf 3260681) (lf 3260681))) (node (node (lf 647175) (lf 15435907174) (lf 647175) (lf 647175)) (node (lf 11216124826914795126800) (lf 8412697187890150195264) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 1130534361507938372) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162443) (lf 118759604551706) (lf 3162443) (lf 3162443))) (node (node (lf 10256632915856606773254) (lf 1080958476085542956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 1026937270387376212) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 7010510420318724866056) (lf 61029942616103) (lf 61029942616103)) (node (lf 981879286095626284) (lf 8781559997477323096102) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 1335331) (lf 1008905279020531764) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 1130493675819008012) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584202856) (lf 747674506507796492) (lf 7584202856) (lf 7584202856)) (node (lf 1117012562409111559) (lf 8781560015069509140550) (lf 1117012562409111559) (lf 1117012562409111559)))) (node (node (node (lf 73735) (lf 131953878499386) (lf 73735) (lf 73735)) (node (lf 837765199679471754) (lf 126450951569462) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916739) (lf 138001058676774) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 909808495569223700) (lf 3227925) (lf 3227925))) (node (node (lf 2214731789) (lf 7822230220953321111580) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 981896874993221704) (lf 1466419) (lf 1466419)) (node (lf 6376087631) (lf 5534653800828964536328) (lf 6376087631) (lf 6376087631)) (node (lf 10470088732) (lf 855771897110446112) (lf 10470088732) (lf 10470088732))) (node (node (lf 18143888236557) (lf 94565114118188) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844126878) (lf 8855473103149164445786) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755045) (lf 882806691161735176) (lf 66527500755045) (lf 66527500755045)) (node (lf 98965375500340) (lf 972878686393663536) (lf 98965375500340) (lf 98965375500340))) (node (node (lf 1351717) (lf 954862084163272756) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1130493676355878932) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007219) (lf 7305649320498383061004) (lf 2007219) (lf 2007219)) (lf 1117024658312331376)))) (node (node (node (node (lf 286731) (lf 11543314476) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 102259413696566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 1130514567211335702) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991336) (lf 891789699013197836) (lf 991336) (lf 991336))) (node (node (lf 1155211) (lf 16643981384) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 8265096210403906191418) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098995421161226388) (lf 1130507971886301232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211559) (lf 1071957876451164182) (lf 3211559) (lf 3211559))) (node (node (lf 5570256915) (lf 8412670146501176623132) (lf 5570256915) (lf 5570256915)) (node (lf 101716973625493) (lf 1080989262411497544) (lf 101716973625493) (lf 101716973625493)) (node (lf 1859683) (lf 6272568599774962565128) (lf 1859683) (lf 1859683)) (node (lf 15033524320) (lf 7305766427282834440228) (lf 15033524320) (lf 15033524320))) (node (node (lf 6375596055) (lf 8855464070661142249516) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 9150666050922397696102) (lf 5570650179) (lf 5570650179)) (node (lf 16175177957) (lf 8191246156226359771144) (lf 16175177957) (lf 16175177957)) (node (lf 1035930177937129530) (lf 111063023288394) (lf 1035930177937129530) (lf 1035930177937129530)))) (node (node (node (lf 1335435) (lf 119858847760436) (lf 1335435) (lf 1335435)) (node (lf 12416589989) (lf 1116998268757737526) (lf 12416589989) (lf 12416589989)) (node (lf 130305886871693) (lf 16845176858) (lf 130305886871693) (lf 130305886871693)) (node (lf 3187075) (lf 828750302298767380) (lf 3187075) (lf 3187075))) (node (node (lf 112711552835717) (lf 14630600794) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 9150666026733141884986) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 1130512370872401982) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277119) (lf 999887084514967578) (lf 3277119) (lf 3277119))) (node (node (lf 117108525670533) (lf 8043591158634331406380) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115739) (lf 1026932872340865100) (lf 34638576115739) (lf 34638576115739)) (node (lf 55531914428452) (lf 7231844327605877866504) (lf 55531914428452) (lf 55531914428452)) (node (lf 864776899690758172) (lf 999900283486847014) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 106113677910173) (lf 8412553066105004310580) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 1103490769484300296) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076833871) (lf 6493920523659648335884) (lf 61030076833871) (lf 61030076833871)) (node (lf 136348502523976) (lf 8191327250706466537534) (lf 136348502523976) (lf 136348502523976)))) (node (node (node (lf 4630814725) (lf 868406) (lf 4630814725) (lf 4630814725)) (node (lf 58827831861283) (lf 1008926169741606966) (lf 58827831861283) (lf 58827831861283)) (node (lf 16107962572) (lf 1130496975964553252) (lf 16107962572) (lf 16107962572)) (node (lf 3195149) (lf 7453277320681902964756) (lf 3195149) (lf 3195149))) (node (node (lf 1187979) (lf 16643981418) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 9150566950839874437184) (lf 11879702701) (lf 11879702701)) (node (lf 50033282596890) (lf 1130525565549002822) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293515) (lf 108858631045146) (lf 3293515) (lf 3293515))) (node (node (lf 10604437638) (lf 8043618180232095678508) (lf 10604437638) (lf 10604437638)) (node (lf 35738356211743) (lf 8855473099850629562452) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029808136231) (lf 747672311913824264) (lf 61029808136231) (lf 61029808136231)) (node (lf 1080958477897957420) (lf 792726999885283370) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 3422871587) (lf 1116991671688036404) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 138001058463756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194349) (lf 891789696731136012) (lf 16175194349) (lf 16175194349)) (node (lf 1117015860944044039) (lf 1071965570348154950) (lf 1117015860944044039) (lf 1117015860944044039)))) (node (node (node (lf 1122439) (lf 116561118134336) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 1117024657037197366) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1130514568285077542) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 101165136298006) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 864776894657511452) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 981901273039798344) (lf 3959873587) (lf 3959873587)) (node (lf 123160269373598) (lf 6272523563778688778248) (lf 123160269373598) (lf 123160269373598)) (node (lf 12080734260) (lf 7453376406470775062560) (lf 12080734260) (lf 12080734260))) (node (node (lf 17594132365324) (lf 8265096202707324796972) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584112) (lf 8486529217773582450784) (lf 4362584112) (lf 4362584112)) (node (lf 66527500755017) (lf 999900281473581064) (lf 66527500755017) (lf 66527500755017)) (node (lf 1116991672963498036) (lf 972881985465417790) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 10773348923200854310916) (lf 8412697181293080428596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1103489670777962516) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023603) (lf 7010528436916257636364) (lf 2023603) (lf 2023603)) (lf 102265050841116)))) (node (node (node (node (lf 548899) (lf 123156845821996) (lf 548899) (lf 548899)) (node (lf 10847144912192639614982) (lf 1026922976333217846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119860459298954) (lf 137999446966298) (lf 119860459298954) (lf 119860459298954)) (node (lf 136905708437688) (lf 7010438369321756573716) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 24740957921293) (lf 126457528238156) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 8265123232001670463546) (lf 3288719399) (lf 3288719399)) (node (lf 5973270551) (lf 1130525564072607792) (lf 5973270551) (lf 5973270551)) (node (lf 3326247) (lf 855766399552307222) (lf 3326247) (lf 3326247))) (node (node (lf 12013723795) (lf 8412724189696705167388) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 1117019159478976584) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7181459523) (lf 7453160220494521352200) (lf 7181459523) (lf 7181459523)) (node (lf 15435874315) (lf 891802893152731172) (lf 15435874315) (lf 15435874315))) (node (node (lf 14966595743) (lf 9150620983040286703660) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1130484879457419272) (lf 14161584323) (lf 14161584323)) (node (lf 15906676909) (lf 909801898499457032) (lf 15906676909) (lf 15906676909)) (node (lf 1080966174479351866) (lf 122058139566174) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 1597603) (lf 12080463924) (lf 1597603) (lf 1597603)) (node (lf 828759099600830600) (lf 125351037042742) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886822541) (lf 1130496975696117792) (lf 130305886822541) (lf 130305886822541)) (node (lf 3252619) (lf 7969714097152671875092) (lf 3252619) (lf 3252619))) (node (node (lf 7527046280383705464964) (lf 126458870415456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 105560230395968) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007636) (lf 138001460822078) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195205) (lf 765703198936973338) (lf 3195205) (lf 3195205))) (node (node (lf 954848892909928580) (lf 9150395803058917769260) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34088820293658) (lf 8265123246295321624660) (lf 34088820293658) (lf 34088820293658)) (node (lf 1099008066820260036) (lf 720650714149552136) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1035913685531148316) (lf 7969849215037097885734) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 123705863938193) (lf 7822284277342989189172) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681115941660810297348) (lf 1130522262853320712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507192058031) (lf 7305577262904345001996) (lf 132507192058031) (lf 132507192058031)) (node (lf 1080976068271767563) (lf 8781650082664010203198) (lf 1080976068271767563) (lf 1080976068271767563)))) (node (node (node (lf 13221568645) (lf 12482838586) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 1080983764853276726) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16107962512) (lf 1130512369127571492) (lf 16107962512) (lf 16107962512)) (node (lf 3162383) (lf 101165002719252) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 7527046286976412385308) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 8855464081656258527296) (lf 12953460909) (lf 12953460909)) (node (lf 1126021967331868874) (lf 1130525565817438282) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3285391) (lf 828753601639006240) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 7822284272944942678060) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 8486511200076538052698) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143297191) (lf 7305676339897124077576) (lf 131407143297191) (lf 131407143297191)) (node (lf 837768496066019380) (lf 101166479114282) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 11476967587) (lf 8412634130898297126964) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1130512367516958732) (lf 56630151028807) (lf 56630151028807)) (node (lf 811091) (lf 6272613637970259607564) (lf 811091) (lf 811091)) (node (lf 1080989262411497483) (lf 999917871512141912) (lf 1080989262411497483) (lf 1080989262411497483)))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (node (lf 24741830492172) (lf 8043645209526441345082) (lf 24741830492172) (lf 24741830492172)) (node (lf 48384216547396) (lf 1130534359494672422) (lf 48384216547396) (lf 48384216547396)) (node (lf 3195163) (lf 82470351618070) (lf 3195163) (lf 3195163))) (node (node (lf 1187981) (lf 1035913683047727132) (lf 1187981) (lf 1187981)) (node (lf 12148170899) (lf 1080980466318344264) (lf 12148170899) (lf 12148170899)) (node (lf 1843297) (lf 7453115184498247565320) (lf 1843297) (lf 1843297)) (node (lf 12483387450) (lf 909815092638990368) (lf 12483387450) (lf 12483387450))) (node (node (lf 10738704524) (lf 9150539918246993887276) (lf 10738704524) (lf 10738704524)) (node (lf 106115691389105) (lf 8855473106447699329120) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642313) (lf 7453340364479616499720) (lf 66528037642313) (lf 66528037642313)) (node (lf 116557561364534) (lf 891820490707484740) (lf 116557561364534) (lf 116557561364534))) (node (node (lf 15369281699) (lf 9150566944242804670516) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745161) (lf 1130534358286712852) (lf 57730333745161) (lf 57730333745161)) (node (lf 1859795) (lf 7010555458514021908492) (lf 1859795) (lf 1859795)) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 131952938975276) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 1116994970222805046) (lf 15503581351) (lf 15503581351)) (node (lf 5167988804) (lf 138000520839194) (lf 5167988804) (lf 5167988804)) (node (lf 2056379) (lf 765693303332225044) (lf 2056379) (lf 2056379))) (node (node (lf 80999653353768227677749252) (lf 125358553464916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 1008908578226700346) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 138001864130628) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 891795196571336726) (lf 3260715) (lf 3260715))) (node (node (lf 46732801122323) (lf 9150611967044938924060) (lf 46732801122323) (lf 46732801122323)) (node (lf 34088551858214) (lf 8265096220299510841420) (lf 34088551858214) (lf 34088551858214)) (node (lf 15369789603) (lf 720650709317664776) (lf 15369789603) (lf 15369789603)) (node (lf 16107266160) (lf 828759099599880230) (lf 16107266160) (lf 16107266160))) (node (node (lf 999903581619609750) (lf 918833285130797108) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 15235342531) (lf 1130491476527284232) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929895) (lf 999873891047030792) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035933476740448320) (lf 8191237178713918963774) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 1409359877) (lf 12885426230) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275464) (lf 1008918473160097846) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 1130511269347491872) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 139271) (lf 126459138850916) (lf 139271) (lf 139271)) (node (lf 62126769446957) (lf 8043735284817523802176) (lf 62126769446957) (lf 62126769446957)) (node (lf 16644833497) (lf 1130514570298343492) (lf 16644833497) (lf 16644833497)) (node (lf 3211591) (lf 855777391849848858) (lf 3211591) (lf 3211591))) (node (node (lf 954862087519248516) (lf 954857684640120876) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 137451705688242) (lf 9150566961834990714964) (lf 137451705688242) (lf 137451705688242)) (node (lf 1099008066820014244) (lf 8191093033839028895752) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 837764092583575559) (lf 7453376409769309945894) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 1008894837821505680) (lf 9150449850652492824628) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377247941) (lf 1130484879725854732) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235950) (lf 666609717644263436) (lf 131957436235950) (lf 131957436235950)) (node (lf 1035947770391609434) (lf 891820485338775620) (lf 1035947770391609434) (lf 1035947770391609434)))) (node (node (node (lf 11074183301) (lf 123157785346106) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 1117015860944044086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704933443) (lf 1130534359360454692) (lf 5704933443) (lf 5704933443)) (node (lf 3293455) (lf 7969885233938512265236) (lf 3293455) (lf 3293455))) (node (node (lf 1433759) (lf 8486276978811053899804) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 9150620994035402981440) (lf 12953460881) (lf 12953460881)) (node (lf 794719) (lf 138003608305758) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 792721502327144480) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 9150449846254446313516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583406) (lf 1026940568922259546) (lf 105565935583406) (lf 105565935583406)) (node (lf 1108012517094375590) (lf 7453277314084833198088) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 981883684142137396) (lf 855777394668585002) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 12013854883) (lf 8043735278220454035508) (lf 12013854883) (lf 12013854883)) (node (lf 126457193447558) (lf 1130534357749841932) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023669) (lf 7969714092754625363980) (lf 2023669) (lf 2023669)) (lf 1080990363735162982))) (node (node (node (lf 1188989884648439812) (lf 13690830920) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739125925) (lf 8855301948771138011194) (lf 130303739125925) (lf 130303739125925)) (node (lf 48384216432660) (lf 1130511270018580522) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178785) (lf 7969786155846221561878) (lf 3178785) (lf 3178785))) (node (node (lf 11879587985) (lf 8043618171436002656284) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 1117012562409111624) (lf 1482805) (lf 1482805)) (node (lf 6510329888) (lf 5903624711100845686792) (lf 6510329888) (lf 6510329888)) (node (lf 13690830855) (lf 7305676355290286866468) (lf 13690830855) (lf 13690830855))) (node (node (lf 2214846491) (lf 981879283881033772) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 1035953265735155812) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076801099) (lf 8781505937789120135176) (lf 61030076801099) (lf 61030076801099)) (node (lf 9329000502) (lf 107764488405060) (lf 9329000502) (lf 9329000502))) (node (node (lf 11611185285) (lf 8855446060660679245876) (lf 11611185285) (lf 11611185285)) (node (lf 58829174317131) (lf 1130494776001740822) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040053) (lf 891813890684928012) (lf 2040053) (lf 2040053)) (lf 126454307012636))))) (node (node (node (node (node (lf 548869) (lf 11543167020) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 1116991671688314932) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 1130511268676403222) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16645021926) (lf 8191210129628363997196) (lf 16645021926) (lf 16645021926))) (node (node (lf 221195) (lf 15435874376) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 1035930175722291258) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070630109380) (lf 138000118644778) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195173) (lf 972878684648833046) (lf 3195173) (lf 3195173))) (node (node (lf 1812111379) (lf 981870486714122268) (lf 1812111379) (lf 1812111379)) (node (lf 3557064724) (lf 1117015860944044104) (lf 3557064724) (lf 3557064724)) (node (lf 15101321377) (lf 8191020976244990836744) (lf 15101321377) (lf 15101321377)) (node (lf 14630838362) (lf 792723701350400036) (lf 14630838362) (lf 14630838362))) (node (node (lf 4228112411) (lf 9150593961442522431532) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 9150666049822886068324) (lf 4765294659) (lf 4765294659)) (node (lf 60480320978986) (lf 882780300735184904) (lf 60480320978986) (lf 60480320978986)) (node (lf 981886982408585274) (lf 108864000032838) (lf 981886982408585274) (lf 981886982408585274)))) (node (node (node (lf 1335431) (lf 12080185396) (lf 1335431) (lf 1335431)) (node (lf 12416589991) (lf 1026926274868150326) (lf 12416589991) (lf 12416589991)) (node (lf 15906480331) (lf 138001997414426) (lf 15906480331) (lf 15906480331)) (node (lf 901182) (lf 972858889278275604) (lf 901182) (lf 901182))) (node (node (lf 112710479126669) (lf 123159932829786) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 8855473085556978401338) (lf 11879702699) (lf 11879702699)) (node (lf 8120967257) (lf 16845832296) (lf 8120967257) (lf 8120967257)) (node (lf 3260721) (lf 891800691847462938) (lf 3260721) (lf 3260721))) (node (node (lf 117108525670547) (lf 810742495758942252) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 8855446073854818779212) (lf 16711688377) (lf 16711688377)) (node (lf 57731139018789) (lf 972852292208508936) (lf 57731139018789) (lf 57731139018789)) (node (lf 810733704162213916) (lf 891813892429758502) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 87046201075363972919820304) (lf 7084387492795500675124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336097181763) (lf 138001058430984) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129856897103) (lf 6051198665889813790732) (lf 62129856897103) (lf 62129856897103)) (node (lf 116557561364552) (lf 8781541996272953114686) (lf 116557561364552) (lf 116557561364552)))) (node (node (node (lf 4630618117) (lf 15033172022) (lf 4630618117) (lf 4630618117)) (node (lf 58827026571307) (lf 116555346772022) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101173905) (lf 137999447556128) (lf 15101173905) (lf 15101173905)) (node (lf 3293449) (lf 7305676346494193844244) (lf 3293449) (lf 3293449))) (node (node (lf 647199) (lf 131956831289446) (lf 647199) (lf 647199)) (node (lf 91882494649641645491191824) (lf 8486484164185122619456) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 50033349713947) (lf 1130514570432561222) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195211) (lf 891817184522125338) (lf 3195211) (lf 3195211))) (node (node (lf 86871553228934) (lf 1116987273641377836) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244527) (lf 8855464092651374805076) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273252903) (lf 7231871349203642138632) (lf 57731273252903) (lf 57731273252903)) (node (lf 1035922481624170540) (lf 8191327237512327004198) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 2617548835) (lf 1035926877187407924) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 1130494775330652172) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129789796400) (lf 765688905285713932) (lf 62129789796400) (lf 62129789796400)) (node (lf 1117012562409111563) (lf 8191327255104513048646) (lf 1117012562409111563) (lf 1117012562409111563)))) (node (node (node (lf 188423) (lf 136351925076026) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1080990361923141686) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1130507971215212582) (lf 14295916691) (lf 14295916691)) (node (lf 3326229) (lf 972858890352525332) (lf 3326229) (lf 3326229))) (node (node (lf 3288473613) (lf 8412526031313100505116) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1008918473160097864) (lf 3691421747) (lf 3691421747)) (node (lf 778319) (lf 630578716367486984) (lf 778319) (lf 778319)) (node (lf 10470121500) (lf 7305793446681575456800) (lf 10470121500) (lf 10470121500))) (node (node (lf 15944730714125) (lf 8486421102795223040044) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1080983764853407834) (lf 1581121) (lf 1581121)) (node (lf 57731273498697) (lf 891813890416492552) (lf 57731273498697) (lf 57731273498697)) (node (lf 1080962875676033076) (lf 7969849220534656024624) (lf 1080962875676033076) (lf 1080962875676033076))) (node (node (lf 29140078338083) (lf 8855392017465150701620) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 1130494775867523092) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 738667311682322444) (lf 2056439) (lf 2056439)) (lf 94568469331996)))) (node (node (node (node (lf 548875) (lf 112161729380396) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 918836583665713206) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1130525562327777302) (lf 120410282221763) (lf 120410282221763)) (node (lf 991320) (lf 675621309711040532) (lf 991320) (lf 991320))) (node (node (lf 1400971) (lf 116561923440716) (lf 1400971) (lf 1400971)) (node (lf 1062946280693858444) (lf 8412670162993851039802) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098997070629994644) (lf 1130511270421233712) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227943) (lf 7305766419586253045782) (lf 3227943) (lf 3227943))) (node (node (lf 10134659219) (lf 954848890023739420) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 1117018059967332424) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6913040483) (lf 6493929528659879837704) (lf 6913040483) (lf 6913040483)) (node (lf 15301927012) (lf 7453340379872779288612) (lf 15301927012) (lf 15301927012))) (node (node (lf 6375858207) (lf 9150611975841031946284) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 1117024657037197418) (lf 6644392003) (lf 6644392003)) (node (lf 16175177933) (lf 891787499989942280) (lf 16175177933) (lf 16175177933)) (node (lf 1035930178205564986) (lf 999917876880851032) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1597579) (lf 123157382692916) (lf 1597579) (lf 1597579)) (node (lf 11879620745) (lf 112155286896694) (lf 11879620745) (lf 11879620745)) (node (lf 15906480325) (lf 138004682096666) (lf 15906480325) (lf 15906480325)) (node (lf 3195139) (lf 7010483405318030360596) (lf 3195139) (lf 3195139))) (node (node (lf 112711552966797) (lf 131956025983066) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 954868679756546112) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 1130514569895690302) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309887) (lf 87967909806106) (lf 3309887) (lf 3309887))) (node (node (lf 117110136348821) (lf 8264952087519248678956) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 9150611993433217990732) (lf 34638576050203) (lf 34638576050203)) (node (lf 57181383196708) (lf 7305631303900850290696) (lf 57181383196708) (lf 57181383196708)) (node (lf 85771235688476) (lf 101166210678822) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 123705863954589) (lf 837768493851426868) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 1130512367248523272) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960527) (lf 828743704692031500) (lf 7449960527) (lf 7449960527)) (node (lf 1026932871938015243) (lf 972881980096708670) (lf 1026932871938015243) (lf 1026932871938015243)))) (node (node (node (lf 9463472261) (lf 16107044918) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 1026940568519524406) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15034056848) (lf 1130500274499485732) (lf 15034056848) (lf 15034056848)) (node (lf 3244301) (lf 855785094202769428) (lf 3244301) (lf 3244301))) (node (node (lf 1187975) (lf 136355548954736) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 1008911876761583680) (lf 132503030849709) (lf 132503030849709)) (node (lf 137453853434066) (lf 134703462809670) (lf 137453853434066) (lf 137453853434066)) (node (lf 3342667) (lf 118754235842586) (lf 3342667) (lf 3342667))) (node (node (lf 32437539397651) (lf 837764095804915756) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592311) (lf 1080980466318524500) (lf 4362592311) (lf 4362592311)) (node (lf 495453140528414790) (lf 8781397851398063046664) (lf 495453140528414790) (lf 495453140528414790)) (node (lf 1116987274648551468) (lf 855785095679164458) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 3422904355) (lf 7822338320538517733428) (lf 3422904355) (lf 3422904355)) (node (lf 1026937276964839556) (lf 1130507969470382092) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175194289) (lf 909804095509053452) (lf 16175194289) (lf 16175194289)) (node (lf 1117015861950873696) (lf 972888577166475338) (lf 1117015861950873696) (lf 1117015861950873696)))) (node (node (node (lf 1237127) (lf 119859653066816) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 864793387868880954) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369429) (lf 1130522264866586662) (lf 48933972369429) (lf 48933972369429)) (node (lf 3277079) (lf 855766396733440022) (lf 3277079) (lf 3277079))) (node (node (lf 9731940489) (lf 85766739247132) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 1008922871206674504) (lf 3959840787) (lf 3959840787)) (node (lf 123160269373598) (lf 6493884492663606050824) (lf 123160269373598) (lf 123160269373598)) (node (lf 1105974) (lf 7969885240535582031904) (lf 1105974) (lf 1105974))) (node (node (lf 88521223348365) (lf 8412670155297269645356) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362584096) (lf 1026943867457142880) (lf 4362584096) (lf 4362584096)) (node (lf 66528037642341) (lf 101164197412872) (lf 66528037642341) (lf 66528037642341)) (node (lf 102263909990454) (lf 999903583229689918) (lf 102263909990454) (lf 102263909990454))) (node (node (lf 10773348927598900822020) (lf 8486484157588052852788) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 1130512368053829652) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056419) (lf 7305676342096147333132) (lf 2056419) (lf 2056419)) (lf 105563585773596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125355869110316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1035930175722176566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119860392116362) (lf 137999715434522) (lf 119860392116362) (lf 119860392116362)) (node (lf 1121531563521802424) (lf 7305586274501646270484) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 42334217707533) (lf 136353133035596) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228259887) (lf 8486484160886587736122) (lf 4228259887) (lf 4228259887)) (node (lf 6376022039) (lf 138000521297968) (lf 6376022039) (lf 6376022039)) (node (lf 3162411) (lf 882787997316579350) (lf 3162411) (lf 3162411))) (node (node (lf 14161207443) (lf 1008892085552283676) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 131948912394312) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181459491) (lf 7969669054559328321544) (lf 7181459491) (lf 7181459491)) (node (lf 15436177510) (lf 828755801064947750) (lf 15436177510) (lf 15436177510))) (node (node (lf 12819095703) (lf 1080958476085968940) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1103464381204840456) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 8191327221019652587528) (lf 15906480301) (lf 15906480301)) (node (lf 1116994971498381370) (lf 1071978769453793374) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 7158066364012550996100) (lf 131953475846196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166882275492) (lf 7114129462) (lf 101166882275492) (lf 101166882275492)) (node (lf 1062962225558880396) (lf 1130500274231050272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3260675) (lf 8191075026037589147668) (lf 3260675) (lf 3260675))) (node (node (lf 7527046286980976582794) (lf 15033253984) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 8043699256020504772672) (lf 16040452263) (lf 16040452263)) (node (lf 15034163412) (lf 1130534361105285182) (lf 15034163412) (lf 15034163412)) (node (lf 3227973) (lf 101166210138138) (lf 3227973) (lf 3227973))) (node (node (lf 954862087519248530) (lf 864785690750533676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34088820228122) (lf 8412697198885266473044) (lf 34088820228122) (lf 34088820228122)) (node (lf 1099008066820260004) (lf 6272631650169745866760) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 85771235967004) (lf 8191210143922015158310) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 123708011454621) (lf 8043645206227906461748) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 1130525561388253192) (lf 117111747289283) (lf 117111747289283)) (node (lf 16108085478) (lf 7453151215494289850380) (lf 16108085478) (lf 16108085478)) (node (lf 1117004867103031372) (lf 1071961172301643838) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 10000375941) (lf 112162668904506) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 1117012562409111606) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 1130514568150859812) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535))) (node (node (lf 1433739) (lf 7822194192156302082076) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 9150611986836148224064) (lf 16174686381) (lf 16174686381)) (node (lf 1826911) (lf 138002266128458) (lf 1826911) (lf 1826911)) (node (lf 3309935) (lf 7305658338692754096160) (lf 3309935) (lf 3309935))) (node (node (lf 50031738707987) (lf 8043645201829859950636) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405487) (lf 1008926170412744794) (lf 106115691405487) (lf 106115691405487)) (node (lf 1108016365720846534) (lf 8191120055436793167880) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 864790093830291508) (lf 7305766430581369323562) (lf 864790093830291508) (lf 864790093830291508))) (node (node (lf 12013838499) (lf 918833287144243252) (lf 12013838499) (lf 12013838499)) (node (lf 6912811079) (lf 1130514566540247052) (lf 6912811079) (lf 6912811079)) (node (lf 811059) (lf 7010483400919983849484) (lf 811059) (lf 811059)) (lf 1117018060974129252))) (node (node (node (lf 1188959098322862084) (lf 12885770304) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390292645) (lf 8412580091001303466042) (lf 97318390292645) (lf 97318390292645)) (node (lf 48384216547348) (lf 1130500274902138922) (lf 48384216547348) (lf 48384216547348)) (node (lf 3244315) (lf 7305631311597431685142) (lf 3244315) (lf 3244315))) (node (node (lf 10805715081) (lf 7084387479601361141788) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 1117009263874179144) (lf 12550824099) (lf 12550824099)) (node (lf 53332690018337) (lf 8190984947447971807240) (lf 53332690018337) (lf 53332690018337)) (node (lf 12886040640) (lf 999887085186564128) (lf 12886040640) (lf 12886040640))) (node (node (lf 10537304204) (lf 8265123224305089069100) (lf 10537304204) (lf 10537304204)) (node (lf 106115691389089) (lf 1080987063388291168) (lf 106115691389089) (lf 106115691389089)) (node (lf 13282196226605860044900) (lf 7969849198544423469064) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 126452897726518) (lf 909834889216999492) (lf 126452897726518) (lf 126452897726518))) (node (node (lf 125905692565667) (lf 8412724202890844700724) (lf 125905692565667) (lf 125905692565667)) (node (lf 396356904081195016) (lf 137998775828502) (lf 396356904081195016) (lf 396356904081195016)) (node (lf 1859763) (lf 7305703363693911605260) (lf 1859763) (lf 1859763)) (lf 119857237147676)))) (node (node (node (node (lf 1335429) (lf 136350985551916) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 105557948629046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167988748) (lf 16845832218) (lf 5167988748) (lf 5167988748)) (node (lf 2056429) (lf 792714901499101204) (lf 2056429) (lf 2056429))) (node (node (lf 81000833945388945089052676) (lf 126458065109076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 1026922976736215098) (lf 7449468971) (lf 7449468971)) (node (lf 6510288981) (lf 138001998348358) (lf 6510288981) (lf 6510288981)) (node (lf 3309867) (lf 909809595080851478) (lf 3309867) (lf 3309867))) (node (node (lf 46732801187861) (lf 1035913683316555804) (lf 46732801187861) (lf 46732801187861)) (node (lf 34088551858198) (lf 8412670172889455689804) (lf 34088551858198) (lf 34088551858198)) (node (lf 15504007363) (lf 792708304429334536) (lf 15504007363) (lf 15504007363)) (node (lf 16644104312) (lf 7969786164642314584102) (lf 16644104312) (lf 16644104312))) (node (node (lf 1318945) (lf 981883680853508148) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1130493675550572552) (lf 14161633475) (lf 14161633475)) (node (lf 7584211051) (lf 1071931485487693832) (lf 7584211051) (lf 7584211051)) (node (lf 105562445267008) (lf 882809987549134910) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 2483101701) (lf 589878) (lf 2483101701) (lf 2483101701)) (node (lf 101166882259080) (lf 1117004865827602486) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 1103490771094913056) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 6272640663966070390804) (lf 3178761) (lf 3178761))) (node (node (lf 253969) (lf 15301689444) (lf 253969) (lf 253969)) (node (lf 62125695672337) (lf 8412670166292385923136) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354476007636) (lf 1103500669115629636) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227975) (lf 104465953177626) (lf 3227975) (lf 3227975))) (node (node (lf 1237015) (lf 981879282806997036) (lf 1237015) (lf 1237015)) (node (lf 137451705688234) (lf 8412724220483030745172) (lf 137451705688234) (lf 137451705688234)) (node (lf 1892455) (lf 6272640657369000624136) (lf 1892455) (lf 1892455)) (node (lf 837764098019508268) (lf 8191246172719034187814) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 1008911880453079196) (lf 918833285130944564) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111747289221) (lf 1130485979237498892) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040902830) (lf 8781316788803793485836) (lf 16040902830) (lf 16040902830)) (node (lf 119855827992666) (lf 972885278631592004) (lf 119855827992666) (lf 119855827992666)))) (node (node (node (lf 13221666949) (lf 125356808634426) (lf 13221666949) (lf 13221666949)) (node (lf 783720904639398026) (lf 125351439925302) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933395) (lf 1130496976098770982) (lf 5704933395) (lf 5704933395)) (node (lf 3326223) (lf 8191246162823429537812) (lf 3326223) (lf 3326223))) (node (node (lf 783713206245867654) (lf 774704904928591900) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 16174817457) (lf 1080969471202246720) (lf 16174817457) (lf 16174817457)) (node (lf 6510338079) (lf 1130534363252768862) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 855785095008075808) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 918828887084433452) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583390) (lf 8855464095949909688410) (lf 105565935583390) (lf 105565935583390)) (node (lf 1108016365720617126) (lf 7969786148149640167432) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1026919680147488820) (lf 8781505956480817807402) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 15235080355) (lf 8265096207105371308084) (lf 15235080355) (lf 15235080355)) (node (lf 15436669062) (lf 1130485979774369812) (lf 15436669062) (lf 15436669062)) (node (lf 2056437) (lf 8191075021639542636556) (lf 2056437) (lf 2056437)) (lf 1117019160754192486))) (node (node (node (lf 1188989885118226438) (lf 14227767368) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 130303739125901) (lf 9150449853951027707962) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 1130512369530224682) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211553) (lf 855785094336987158) (lf 3211553) (lf 3211553))) (node (node (lf 1319057) (lf 837755299711893532) (lf 1319057) (lf 1319057)) (node (lf 29140480991253) (lf 1026943867054456904) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332622901280) (lf 828743704423596040) (lf 53332622901280) (lf 53332622901280)) (node (lf 13691314252) (lf 7453250307880231714852) (lf 13691314252) (lf 13691314252))) (node (node (lf 2214846487) (lf 8855419034664868462636) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272032) (lf 8855473108646722584676) (lf 106115624272032) (lf 106115624272032)) (node (lf 61030076801067) (lf 7305793433487435923464) (lf 61030076801067) (lf 61030076801067)) (node (lf 136348770959414) (lf 1071964475802632260) (lf 136348770959414) (lf 136348770959414))) (node (node (lf 15369347237) (lf 9150593965840568942644) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 1130496975025029142) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007269) (lf 101164465848332) (lf 2007269) (lf 2007269)) (lf 10469851164))))))
set_option maxRecDepth 524288 in
private def p35152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fdc6068c0f04d21604262897c848f019c82e8581048e265c2d28990848f160421e861b048e09a460b8c5918b613142e18b66848f30dc60e8ba5192a03a4123400b80162ffa82ec29f0112324c62b8c4319aa09a4076844320a9002e61a8c771836321464080ed0532021c0848443098a002a82cc61d21551d0e30f861d0e86425c046905d20b20ad483982892157076c13250a5839202242188429198a33640268389002d421e30e9086a0b341743a1861f0c3a42940bd90591892422c14490a985620d92853d011058542968528c9920e71874839835ca14b417463a874304ce187c15d8289056230bc04390a5214603b462490851951429630e82b1212e023413280272082411c06f819b19bd428e14a80690c3a427482a505da0ba05ec84b874304f63224044828119320a4c0cd8cdf208e065c60980670326312407680cb0caa18b435082670586428630e909d86ce0d7282ec61d20ba0ad41b2505da12e1d0c1408c99213a2eec075827b191231d40e5806920ba058461780592082023405982930112099c30e835d06ce0b0c350862d086210a43158697198a336412780410712053c00b5069a0d21a2a830c61b20aa411c830509f830a051282ed05d213e42745dd509fa12e1d0c13d8c8920de0ad463a81cb0502326414980890c3a0d741b383d4a13b08c4654509b8dba1a2a84bd09701aa426a84bcbdd0e8642548458c4901ca021430f909719120a3484d819b032e337c6098c2f02ca019c82390592102032c14d822118e9426e3a19095055618748398360a1331b7c33a509797ba1d0c84a908b1892039482c82ab010a099c30e861b04ee099462e8035008a30bc0b2809d0c9618b4339909706c2066c0cb841719be304c66c8109098a056a84bc74320e6425630f861d05160a3c04782b12121424e147909183aa0992847c6dd0d75423633a86398dbe195a005c15b0cea19e431886390cae1b2c065800b080d422e0c9861d05560de41b047438e8632a2123c10900ce022430e861b2102032c122824702b22a6433984db0c5a422633e81a4a1030424840504ba09605940468bdca0ff0d9415583828e87187483f90850e863264843c37506b9421630e819306ee0d823a1d07119121d0c1348c5d04d62f7402c808d20fe31241188bbb210a058482080b0a10b0194076905905260224837819b032e337c6098c2f208e420e08480cb2103195432b862d0c6219f433a81a509b2056a83fc74320e23224044861d01a6035c14882b5055631d464c81cb04d209ac62e8bdd00b202c40b0835d06ce0ddc62483d504622eea83ec10f028d0f56076905900d2068c33e86810c5a18d432a868b0c86032c109807f00ee14fc1ea804119a63fec662507b8cde1b543485077828a01dc33490698dba18fa82fc67f11b31b7c33147438c3a41a446c874306b9236630d874520be03440cd81970326337c6098c2f0212236483b504d8832101a3a1c61d06ca0d9c8388c890c361874834894d12fa092c3a2874320be02248265069a0e241a4644504d81a60aac64c904d18920ddc6545079898a41de66c90190932334a839c375195141c630e9063811e418a834d06506ce41a482f861b011241cc66f906f01a6035c14882b5055631d464c806920e141ce044906506ce41a482f861d06ca411c30d80d705220ad41558c75193230bc0349055098a039c8398cd8a0eb10a420a5073882a10a45ee5071a09a3fe4624506f8c3a0d92836c63d0d2541ae2888584a0d3066c2718cdea0cf1a4c065863d0cb9419630e835ca0c70ac413050619ff2337a82fd05920bb3124654905b8c3a0ddc1ae505982fa30ba82bc1cb04214156161905381964146350904f8dba1952826c61b01da0b0c35086a70c5a18e432a86830196411c66f84ef09ea069c8258c2e91b330bc624904b208e021c30d84c511b2056c0ba81730cf2015c05a863908321b2c203838908623312825c16102c605945fa8bdd2093015c05850478c3610fc21d904599a6406466c50438c3a036406d8364a083187406880d306c940fe254880ca07b080c80b435f8bde179c2ac435d86be03741ae503b857216fa0efc1dd03be17ea30ac5fd064e185224dc3d7093540e62fe8614a06f076401b503583420dba309c5fd0c2540ce30e833d067e0bdc12f5031814e06d40ba502f8366029c0ba502d8bde1784310502b855e097a814c5e90bc212cc3095027869e0c72812c4a12047116423a5021803a00cc1e341d783ae07541a0501f867a0d0480ec08f03aa0ac412f501b8732104280cc0910732105a80bc60306420c3a80ac10f0265404e16290118d16403e36e86a0868318741a0500d8daa19ba805c2f1061d07660eb81d90bf5402603983daa00f0c34099500580e6184c30283e0a00703dc800c06d0101070e2608ff91ffd06fe0e180d1037d18662fe8618882302442084fff976213145db4ffd8c06080c29e4ff381220e4c7f94ffb80e60e441ee4ff9832a141c2774ff780da0f727fac06d01f602027f9c42508213fc610581f9006d3fbe2f885e30c413fb620084c89fd7076c12e4fe9880216227f3c5f10bc63f962cb86209fc710042664fe18aaa3f6a2d1c46508ce00da2d0c5a10b46032a7efc2bd0b953f76176834506653cde7da8fa30a9a3cda7edc1db055e087a7ecc4d908c213227ebc2bd04e1) (ReplayFast.packedGroup 6 0x41941bb90ac8c5b1d0c4908581225e18c488f843d011602ec14c800b0c6a05fc0c2862d215a0ddc30f85ef0bce174c2ac9131057a2e242a28c2ca2632b642d290be8c5b072c30e82510d2e18b4350909d058542b630f85ef0bce174c2ac9041188d18d603482990c3a032c32a86590c5a18d4350868f21ba0d741b385a5059124863a180bb223e2484838800b0c3e17bc2f385d30ab2321c598c5c30a8a231a490c631223e01a43a1843d0116436c05d82990c3e099c49082890462321c5d185c301d642b48294921a12a099c897911f0e8610f404580bb0016187c30d85ef0bce0ac488e9131214603b460a85d30ab2311c2e1854516ca24845c48401015e2cc2898c17f030a3052897d11f0e8610f404590db0176002c30e912f17fe023c1588261223a099c5fc80ed17ee05f4851512f8b0244aa896c699218a0b12895c61f0bde179c2e98559182241062e18545171118c686d8c030c62061460f4631a1b6430c88e82b101ae18741ae83672082447c3a1843d011602ec14c861b18f241745e68c1f02123fe465284c50c6203ac5d39129809e400a318c0692146032c13382690cae314431880590cea02c40b0815aa24f09a45e2512580a2400a891c03d00ed44860c28c18a23f1d0c00580bb21b6447c62f85810c3e174c63985c31195447e5fe8067087a022c14c861d011e0ac413082671832061488e8c3301da414c2e18c72a23b1874867511b98da1534663464d8dbe1932829d05305894466635854318e5445e0739115991e2f1a889c54d0a8a3342888c61b183230a42a69019184d443e07a910d80b202c2885c08900d2072c86e82510d1a442636f8698a20f15645b15105809e020285ed0bd0d1d440e0db8382a20301a486e40c59322167c06250ff82fa0594065809f21fb195436e864aa1f7023402780b0a1f318742cf8aa49243187430d8b65154e054c49050f780de020487ac04f00a205da859c43d0882331a31ec68b0d2618b431e863f0d8242ca879c63521e3196406550ef8196195432c862d0c6a18fc35f90b3a16601ea876c0cb07b21964875c6db0d7d43a60cb906ea1cf1a4c36886c0a1c701a40358c6aa1bf0714132505b988a416c65250dd8396084a05dc0bb21b7065c83ac06f0299323e046861b20e902ee86f80bb174a03a486e8c368177002c3a190db017642a486f80e11916013c6308c77011a187c2f785e70bbe08c42ac8c97189e14dc1448545016a10c42148c8f1926149c2c08b7c8177300486f80e10176436c3a1800b18c20a8c2f785e701ba066c0c98c95183a30dc08480e9174a430c1188559192e151487150c38c3a430a871c04f011a01a430f861d189e071c109868d0c6218bc8718035070a099400b8289009a02d42188c8ea1c73fdc870c4991921437e86d808d0e8643640058c61054601a430e90df01ba05ec60e80870196196431a868f192e151410981c50396099463b50df801631843a190df215231dc0e582a300d2438460e90d9054601a434786350cb2032c0c490d1192942a630e90a8a1bf021c60e50dd8c3a43741ae50db8e8643640058c61054601a484a8bcb20e2021463b90df21c6436c065861b183a0624872c4f31929438e0e582a300d2196431a868f21c3084c2a28c96a1bf18741ae8bcb01ca30dc86ec3771915436e042817b0326032c0728c36a1b3186c21e844121af324c80c8c90a1ab037c0158148a1a716041c584c50819434630d84f28017187415a800b20e705ec1b240c5932616ac4cb400b8e8641cc00582b50c3a0314867c19306c9031630e90c3053e022484a9071056a1874111822b06ba0d941b3819b032e0314867905d17862efc5e290971721433e61b8c4f174a425c600505d811209ac0738008818b186c062843d0886110482e90cda0323332839c00b212a41c415a87430c3a41cc1b250cb8c36110c7fc8c84a193309c80c8c28a18f01dc0018144a17342e406550c58dbe1a8a85dc09101bd002e00582230c3a42ec0c990c387060d72860c6db0cd942fe56f85ab15b542f636d8658a1770ad483750b98cba0b1c85bc63d0d5142d685a8c2b031a2fda85ac1850312303a859c00707b1002614c861b05864154350800900ce01ac3168bff18161a5c80c82512163160460650af810e022460d400b856a18740058364a15b306c0c28bfea1571b74334400b8c3e0ad4046905905121d0c068817b0336065c0c9907301120a7c0058c4f17f6305c6188c5901da110c8418be5811a05840b180b100ae2f92005c743056a023482c9073053e02240c98197033605ec0058c3718023254221909721562e92841c067210542ae1158c8aa12f019c01f80e9209f01dc123c0cb017b413c31f400b8e860ad40469059001641cc0e4829f0112064c0cb819b02f6187c14480710c3a186c2f785e704d202f41ae821f06ce0b0c2ab86a1203218b434b82510b023034033905c817b023430d80bd01da091c83a8c42a0e7064c0cb819b02f631dc60d8bff190a30d414c808700ce110c07680cb0caa18b435082990c3a0d741b382c90b86321a62dc6d50cf1091e14f80890c3610f42c0897d04a21a643188657019603b460a84c51889002e01a801f0c3e0ad4046905905121d0c30e861b04360d74820836506ce02d4058817b0336065c0c9841902c2105c1c1822b0ba6002c1238c0117f6)) (q (ReplayFast.packedGroup 6 0x195c065508d865e032c8468158a2ff31dc1978c8ca2fb023c8b0517b82c205948b18bcca2f31874047827704c545de88a81a2a2eb0d4c5335173865e05628b8c109028945be197824ea2db11848b5c4d9099545a6044824ea2c318748b050c180ca03a40bf81a3028a430434051678d3e45963688652a2c702340798281221945860ed82af04c918ee34f80170da218ea8adcc0f0c46304a05ec0cb017a01e28a9c5cf0b7541ce8459094a0b30ba41814997932e32da807c417195d2b666598a2b893232b24cbc5c31969250e1118c9a8ef7099463d474b86ce18743a542ef95b2187461082ef06ce1d2e515915a85df0bbc56c8c211286265c60e82970c3e2a7c1be874b183642bc8b08289183208c40e58b9b04a203ac34bc697201e0b0a3a5c99715b2308454f83810e960acc617861b0ef52a7e30e90728ef7188c7fc8c2a8e972b64610899705de1d2c60c91530ef62a7c1c0474b8e9641648b0cc210c3e250c1448223183d250e30e8943129d1dee17789970e962b648a9836706fa0c9c3bd474b8c3e023c046828b0e952a7e30d8191032a06c45fb8c2b0636294c26d8a588ef7265c60e8ad918420a5c1778a9f0ef643a434586dd0d420b0c07080dea2bf30bc3118c2a953f2a7c56c835318412a7e4cb8c1d15b2308414b82ef0c3e18744a7879114322aac18d8bf7028e00c41328c1b0512442c0ff8c2d0aca2a7a8a9cad9184218748ae8ad914563082874c0690c3a415c10890df183541ce5158a7a95b318741ae899705de307456c8009229618741b3907318320a54034914b0c3641bc842817b0336305489f8c2b01da4064614808b0876415256cc2cb212a02348a5861f20b243a41118288932f0bbc4cb861d06ba0dd460f4997a2a6265c51582d512870d4c4a14a2b86a60d245154997a2c20aec65a836d0bde177c116861f0a6e265c11385e712b62b4c16b82cd15be158c8af8ad8932f0b5419382df132e262c2b78998a2c3454c8b082d522c6250a8b0d15322c228ac8b1c353193545868a983491935457e2dd8558a2bb29ec8adc34f143145660db838085df0bbc8a9515784aa1a6c34c86db0dbe1a3c351905721ba0d3c29f9155859217042db51538c3a218a8a8c4dd0c51453e64d8223044e314c1348c8ca29b447c6574337995e10f465b42ef866e0bba4d1c3f3008201ea19bc35310990bbe19a833705de0bb4174824513462e6c60f8233046230741348c169347308403280890c3a452c4d1836102f6065c0cd819317ee30ac60a80e9028a19a433786dd0daa18fc32d80cb087e10ec8998c289347307c19089a2a2970ae41558008a2930bb41a98334a28f10c405a46638cc61b7c320514598361604614514388b6176a7ffcfff17350b2e16590e8a27f17bc2f3913d8aba16fa89dc293052a317a874c2bb00120ae430e906520e7433c1c142cba0e20aec30e907300120ae484290e920de05ec0cd85bf0b7642bc2e0913b04561554318835d06ce0b2c35286db0c8644fc5ff8b99181e0a4c032913d20a544fe318806722820a4c829913d199a2edc89f8cdca283019c5d18c8718fe44fe1f6807ea27b10fc21d8baf2266331a89dc61b0bde179c5fe8c5f186631c42ae8067052603b480c9053087631b205dc43f087602ea824c0d101aa41225f1cbe322762ef40b18bc0a27705a40b28be097c72f8c60a8167178544de0768bc2a0e744ec0369073226a0ae4842907120de44dc06880e701da44145e1513ba0e644d415c908520e218c489bc2b9052a083c03485ef0bce41bc0cd85bf0b7617042ae90af07a244dc829912b0876321289cc06f032e051a89bc2b9052a01a42df85bb0a7e170480990dca0e744d415c861d20e544d615d8008a24f0ba41805117a22e449c5e45133a23e44be01d8076a257186c640901918fd448e30d8415223e106401d809ea2431b6c347511784de09ac62651158d02430e36d8642a16b058c0d14b318c362ec480c8bae8c6b01a4891462d8b0231b2062c61b087a110405dcc6d203231aa004c61d06ba0314005862d18da1d0c05d90db166242d462f80890c36406463584410bce17bc2b0911717fa18d430f861d06ce0ddc619817f0012174c63982490b86150c5534b318c364064635844117fa1874861835d223a0d9c158912118be417488a40c58c6a18b43a180bb0016187c2f785e70ba615640628b3119ad031630d9019222644ac0628c8f212944ae30d9019222642d446385c321f2092464350b58122187430d90b4a15b03fc490c509038118d630e835d0c5a436c30e861b0c6a24846068bff012242d2490c6350c5a02ec00587430c3a186c2f785e71242024480c8561215a317c85ac2b104ca00d420b50ad8c36406485682b118fe153446250ad8c364064048861d06ca066c20b803504ca31fc851c4991909248630e8c8118da023c1588261223a099c62180ed02fe30a41b280870336428c2218cd48c6b18b431a8ca121b618d486183670e8602ec30d90190482323c7fc90b51242447c666844320b92486120844120ba2f3231ac0890c5a436c05d800b0e86187c30d85ef0bce0ddc2e98559124244ac82090ad02fe335c076863520321104668511f8c36024480c841508522f52490c61b18da31cc80c85c318d6150c5c4463181da03ac5ce462d8176002c3a1911f0c6224842c0862d01da) (q (ReplayFast.packedGroup 6 0x169c8438c648b4f03140cd8215000231c4074817b01ba01942f785e7001216fc639855d07aa01fc03b91b107ea00e401d803d18d231bc5e38be708620e4424283c687ab190c36d868109ba06a2000c19b01d201943349081134e1a0434186db0daa190c347865b0d4e01dc06e80d900ca00048488c950536437424c853f07be3242000c03b000a000401c80e902f603740328295218e0b24065821302c217042d385bb07a9431e0bd80d101ba035414a82c30592032c10982670b82169c05885bb17b9269e0bd80e9034605840d490810cd2066c06880d500ca431c0b289a70d4a137436d8bd918b2190c02c80b300ee01042188cc0a18f1374615500780ba401a840c61d0cd203a40bd80dd01aa0d4432186db0d021a940d481a3134e307414a82c304ce09a41308c1a934f05840cd816302ca137464a8bd917e60a541618267209119a60cd80e901b201948438c1f194a021c084866918a200fc0e383510c7e1b743158017070a12641ed8c9e8cd3307c04380e902f60354032917922f631e40d1908105361a0c06586d5087610fc328912319410d4603291c2818b0854074817b00ca03141a891cb134e3084646810922e24304334816102ca1b748e68bcf0c7e01e48b1803f18a5269e0bd80c506a203a48cf4351818a067c09f819d042a03a40bd80dd00ca3064633810922e2431c860866d178e05840b186db17ce1aac82491d318be0a741a3c32f06a903160cf813f033a085407480dd00ca18741a38c1918ce0c648638bc706a205840b18be72092474c62f832f134e031442949a79832319c62f832f17ce319430f861d07020a241868303134d474e13380650d5e09ec6308c4b052e00fc161807723a3430c3524351a18e2f1c60c821501d205ec06e80d50c3a068c1e9868306a20cbc36a8c5f0d4e0984357826705863182863cc19010e0854074817b01ba035430e816503460f4c341832f0daa317c328826104ce00ec04e40c5810e05ec06e86af22c6317c625829d065e07241e9816317ce412413382d9049e16ec34c8c750dbe03148c043d38212021c8e28158868f067c074817b01ba0364032831b1842326c3bd808702120d1c0b08175218e068c1c086810d061abc36d86d518f618cc321865b0536032c8e88079002e0f4c1c283db1959474601f822d18a50d1e18d91d0842b18741b3821506ba0d1c18d90c723a31dec8e68c210212021c0cf813f033a03a406a80650c36474c03c863f0dba18ac00b8385082e13ac65784f523a1474e06880d5007200ec0208bcf239e32aa8e8cc21010e03a40bd806500f218fc32186dd0db618ac3408017034a0e248e88caa8ef7037406a861d038a072c3bd51cd833e04fc0ce861b239a32ac1f88cb10a0613aa8e6c19f027e47340ce51d181a203540b1816517d62f3c02b91cf886202ca8e6c0d90c3613ac2818cb1092a473c65650c78c3a0d7418d819f027e0674074817b01b2186c0b090c7034a1a0436d8643239a13ac2818cb1092a0fc46568cab239f0e441ed50c7833e18741ae813f033a186c86351cd81d24726032807ea38b186c33a86df0cfe46fe0d290c789ea13aa1a3c3670c3a08541ae834f18cd0856074817b00ca0d1c10a8c19010e45c4334866f0dba1b5431f865b218e032c8df8c4b238700fc03b51bf81d2034406a806500ee00e401d8bc722c602c4630827b227544be01d91c8a18f037430d85ef0bce031405d8c7518e216fc0cd8c67232e1d2c2018c6d2032157210ac0e902f6472c8978c1d042a305c8bc91c318350856074817b01ba01940e39077218e0a8c3688c2f0d260852897c17b239646fc074806522e219a436e863f238a44bc5e551cb81d20a5483b51c580ca05ec8b8866f0daa1a4433486dd0c7e03a406e91c520ee01dc1518005007e471c10ac2150a7e16fa8e4c1650139471e644917918b947160bd80e923870a6c83b51c18b7e32621a3c347033e05d48dfc06502f646fc8b886690dba18fc33786d50d2203a40bd80dd00ca41dc03b829505360a8c002803f21220854357853f0b7e32228dfc0e902f6037483b8295053630743578c1a868f067c0ba816101d205ec0328c19010e04248b8866f0cda1b5436d865b0cee05640ad8347191e31b21a3c08702f61314638819b18ce1d2c1a38403019546f6032904ea3770a741498c8ca373037421c843d199a337c8dbc5550b7d46d666f91b38b0233528d8c065134502ee30d80baa35f0a9464451ada2fa187c2e085d30aaa31fc6488c41195a0a7407591ab86d20b228d4c61b18ae406424c8c54a34f126489551a58c3632bc515d0191455468e84b8c4c995331741118ca8a3430f9c1ec50df81ba035430e90570422437c5ff519f854241da8cec0dd01aa187482b82112337437c61a507780ca431c3688693042200440029076a18f01943238671218d46662219046a17b42f410b51978c3618741a48a12a32b310c80c8c40a327454c60951918d5e2efa8c7c61b087610fc606901918154636646831b180118e600b80cb0c7218ba8c5c65d049e1a7e368869ea12318746278c77011e42428c4c10f2311461e8c38c2ea2f307548bc518980de06640a45187865e32228c2c417192519ee0c380870cf51ade36d86b6a307043c89c46c38d621b0a357c08d0c3a09e4130467b86aa056435786d10cf543f687e80caa303) (ReplayFast.packedGroup 6 0x6440cb821501ba186c30e80e901d6038c60a8c3b188a312461b8bc30d5e323c61a835598860cbc2c084c51531000610a800102f6037406a80650c3a2fdc5fe8c0f010e0dac8c7835517fe099401a866f18260a8c355865301d6038c8c88c008d57036429f854d07c2302a337c00117ee085460780d50c3a03741aa8bff17fa09848c7836b010e05ec03285bf0b7614fc2d68653052a0b5c6004653a0ce084a1aac001042a303c8c78bfd06d62fdc043817b01ba019414d8355182616fc2dd853f04261a4c368865d019616b607585cf18010d560008bfd05360854607918f17ee021c0bd80dd00ca186c30e8355181a13142c08a990c460cc4602911d17f203a406586570dbe1b1c20685a1871a0e3c2ed435586d62fdc043817b01aa019430d9019082a105c6058419006600841c283930a9a301c02083e707b21aec35e86bf0dba1b7c36d86b30c5e19641d98017019611b408380e901c62f7c5fc8bbf02de04d210ac00103322ff40cd8c05032a2fe406e821506d21d2c2d38c0123260dac5fb8087054203a40bd806506aa1a4c368865d0c8e032c2018441226630321aac2a1042615146084215800206645fe836b17ee021c0cd8c05054206545fc80e902f60374032861b042a084c29f85a10b7e3004609854d18164064606843d0196195432b86dd0dbe192c34c835517fe0cbc2c082548b430dac5fb808717f203a4602817b00ca0aec1c08a9f2336304c2d6910c86d7037406a861d038a072c1328bfe842b01940008199033630145fb8bfd032a2fe40748215010e0a840bd80dd0d261a2c36886dd0cba1a841b5918d07020b2454f85c10b4216ec609436b833200040ca8bf901d22fdc0438bfd03363014150817b00ca1a4c368865d01961a3c36d869b0ca603741aa8bff03960cbc12a85af23250d560cc8bf7010e06545fc80e901ba035430e82610d5e099c8978bbe842b021c150817b01ba035430d861d21be1a4c345868f0da21b7436d865d0d421aac0658355065e2ffc1328261006a099c20b82c3181a300421e91928003000410a836b134e0c6c863866f18de0c6c1a1813f033a417418d9164a32f188c64451658c361374271866903622932840c31b233d418630d843d0882465282ec3430c3a06746528c9506f619a48408a0a8cdf000410a836b134e0c6c86382a100ca03ac808866f18de417466f4c6f863631bc863505d810e0a8430d861d20ba32141978a1322ca286282ec17b01ba035430d861d04ca098401a8267082e415421e8cd48cdf0194150831b01d64044863808702f6037406a866f20ba188c30e9061230e43a61338260a02303742df85bb0a7e17048088216a18f0a8406e80d5144643a434586dd0d42188c61785bb0b82424460e80eb0591424606e9152a0bb186c30e8a2b89c6284a4d3c9a71842000461d82150ef604fc06e917b218e0dac0329091193641745158cb7232e4634075919aa32f03742dd85bf01aa186c2f785e70c3a157480c8caf098a29d456482d704c2255c1248c7a94573084043877b027e05ec06e80650c360a8c221910d231a465c10986930da219740658a2b01c632bc5e784c50d5e2b24898c58118f54436151806501d6032c32a86590dba1b6c350868f0592084c2e0859d0a7e44c282ecc21010e1dec0bd80d101ba0354032861d035a0dec8c680eb052a466c65b844320aa099c1308c7b20ba09a45e7910d18a5466e14a80dd0b7e16ec29f85c10426404680882c8934f0374000836b042a447483289a7052a0a6c1518c37186a312483882d90b75269e06e80d500ca187461c8375186e03ac4d38c490b7e16ec29f85c105921a9436d868f042643748cd519d84ca30d24d3c59b00110dae00080dd134e45ec1b58c21223a30528bdc195033630ea1b5c0dd027e00044d390c706ce085406a861d20ca42441b5829505360a8c8bd918c86d71dec032919d04261a4c3688a2b195e10ec1b54a2b8c3628aa8cec0dd0a7e16fc65b91978a8a32d21b5c08702f6019432e80cb01d60daa848c77b02f601948cb90910421465e06e80d50c3a0a5414d82a3191a45ee63d8cb704c20b5c2dd466f80ca05ec33750918d261b4484850c79966447462249a7842a00043a589a7144631bc863516582f6037430d9165042e1a4c368865d0196100c2d78cd519be406489f516581ba4592863c31b054205ec06e8065218e1b44349821722cb14fc2d585bf19bd431e03290918ce245c2840c0870542037406a80650c3a0cbc0a98c8504ca098435781c504ce2f6410880e3007602748b2869298df0c6c150817b00ca0654337c66f22e12f9e133824e8cdf19bc36a86912339288e61581951829269e18d84e3232d085600080dd0c363064619911d032a319c63882150b4e13146369019093231aa2d3c34f232d08560008c33032a31c405d80dd223a319c60c808702f60354032861b0c3a085463a85bb0b82169c62f826504c200d4133841718da131433482d918c203ac14b90b88cd3186c30e8a2306a629d22d3c0011866065463880dd223a319c60c861b0c3a0cbc2d384e314e9169e06e800118664474633829d042a31d42dd85c1032a31c405d81ad0b4e31841bd8c648b4f3064043817b01a2035403280eb2172099c1358269178e44346254215800230cc0ca8c7101ba4474062c62318cd000610a80c50002)))) (q (q (ReplayFast.packedGroup 6 0x32241348ca882af067c00080dd00fe16ec005838122fa186c30e82c70d462b2c53e8adf0492322460d8c7b0c46055c0a98353190a06648608bfe8d4745f41b4914f18f50b1e000917d01ba01fc2dd800b07aa067c1c0817b00ca187c3518369058e3084049816502ea0a2c47046a3a15e187485c8a7d15be16bc8c38cb6858f0da465b82c7087a11048a642c7800245f4857817b00ca414a03fc61f00fe174a062d0b319a610e466c40bb99660664602407f818a00048be90af02f6037403285bf0aaa0b1c13386a3052609ac05d819b19ba2f6403f8c8f0c7e335436e91b90c87195406540bb858e1a8c1358267000203742df85550b8245f4857817b00ca190c03f8cd101762f6c21c8c8f19ad190e16386a304d60a4c00080dd0b7e17040cf917d215e05ec032863f0c861b7436d86550d4a032c8d691ab08722f3c3bdcc8f195d01fe06880d500ca01fc8d8807707da32ec01c914717a91a8e00080dd0b7e155406285c122fa01d4642819b03320f5463d8bff235647448a042c78c3e000406e85bf0aaa03142e0917d215e05ec03288d30516323c1638c8518fe32040cd843907aa414a163c61f000245f4469828b191e03742df8555018a1704857817b00ca0a4c351819b0ef60b1c1b48c27185210e485c46a3800203742df855522fa42bc0bd8065199a335421c9052858f0a4c30f800122fa234c1458c8f01ba16fc2aa85c1033e42bc0bd80650c3618741c0877b06d20cbc85c82c714ea29ec35286a308061b6c36f8cd7198e190c34c83ed049e001403d48d3800217040cf917d0c3a0b2c1c083d50ef60da44a48353126d1dee00080dd0b7e15540328cb5195a0fb416286a900fe1b4432343dd86d20cbc4a440c5833e00048be80dd0c36187c0628443087610fc8649047225616fc2aa8cc719a2323c7f9911f02ea0a2c65d816504d60fcc46940c58b82187c2e9800122fa42bc0bd8065018a0f5406582150caa1b7435091ab12850f568dd829718f5085606590530caa1b7435091ab18f609a462940c5800203742df855522fa42bc0bd806520ca0d9c062829320a2032a062c00120ca0d9c0cb917d02f601d45ff83d5228102ee8be8c870526032c32a86dd0d4246ac16490a1196900060bd80dd00ca08540008197032203142dd85c107ba1dec60c8c3318ce31c405d808701d2032c32a86dd0d42437c8d58c60a1bf03748a980c48ef7037406280010322085406a80650c3a1dec86f8c4501d2424464a8369233607140e582651909437e1ee80dd018a16fc29f8001032205ec06a80650c36187486f8c1501d243248868265006a071420b8653011630a2886d0af1836072c32950c98c3610ec21f90c8a1bf0f7406e80c50b7e14fc2dd8001032205ec032861b010e437c886911d0ca610ec21f9194a23b03ac2e78c36a21b037406a861d038a072c8ce50df810e1dec1ee80dd018a16fc29f85bb02f60354032861b0bde179c30e80e90aba0f4480c90df038a00140e58265225610ec82750df8b82194c109843b0d161b742e786a12356324a866c0cb06d2414682882c88ef70f7406e80c50b7e14fc0008191032e08540bd8065184230ec3bd8cb3010e03a4329905d8c3610ec21f8caf0d0b406465643dd81ba03142dd8001032e035430e868505420a5414d8c7b07ba3232342c0dd018a16ec000819701aa1874633829d052e317c63083dd85ae0982062c001032e03141b5c36b05460a94633436b98ea0a8465b40c586d600040c88197042a05ec06e80d500ca18740628c75185e312465b8cdf208e021c06586550dba18fc34283dd1912099413081c503aa099c62e803f0ca601ec0f6856719c10f76617808702f6019482380cb0cae1b7c34c867501a2035430d832f0396093c133904b02b2057400184c519b2105420c90ff191e2f72062c36b0002065c10a861b018a31c46598c2b07ba3214197905d087a1104863d0cd19a941761ee8c85039630ac043817b01aa019430d80cb0cae196436f86db0d321afc12a858119aa406420b8ccd070a0e4c2a686bba34233021eecc2b010e05ec06e80d901aa019430d861d04ca00d40e2841719aa10f4329853f0a9a0f7466640c586d600040cb86bb20ba031486381970c461dea863c44302f6019404381970ca61534311853f01ba036406a861d195a31ec132803507c1419e2628c92a0bb00040cb862318411aee0008197032241741c0844302f6022435d8c191842305460e81cb06d2443282ec44306d605ec06a80650c3641741778c1920ce42bc60d91450196160480c84170cb24444613838507261b6c61186bf2341419e0bd80dd01b20354032861d04ca1abc01a81c517820214329853f0a9a0f74613505d8002064406e80d901aa187435d905d186a0994018814aa0bb110c1b5817b00ca021c06586bb0caa1b743258001032e188c04380dd01aa187463d82610d5e099c8978bce934f188c63d46bb88860dac0bd8065010e032c32c86db0d1e1afc32b86df0d8e195436e864b000206440cb80d50c361aec80c8415082e10641c28393191e269c833905d17aa05948915067810e31a45e3804102ca027a82ec06518df153486e49a780ca30cc6208c3d0a9a468235dc0870886186c30e8623195e1314355c5811532103419885a0862f0c5c2ed43558c3618741aa8c3a8cdf160454c436b8002) (ReplayFast.packedGroup 6 0x48be90af11f205ec0328a230196195c36f867501b2035401b810302be418447086b321420cbc0bd800122fa42bc47c80651446032c32b86df0cea03640e880d5006e040c0ac816120f21b1c34c90c119aa2f641c590ca83a3238435990a1000245f485788f902f6019451180cb0cae1b7c36386990cea0f442f785f100420e141d19047065e419486081d1032206546078cd5021216040e7815e83a30cbc000917d215e05ec03280cb0cae1b7c34c861b0c3a250c0cc81d119a9250e197800122fa42bc0bd80650196195c36f86990686186c30e819d128607446064943865e00048be90af02f6019406586570dbe1b1c34c8675021205640b0907912862f0c62190cb8b02094c04d8408928701fc000817b12854306197807f000205ec66f819503323124609894307a6058483c5065a0ca0644859c6232147126460950a1800245f4848c2ef228a30ba832c34302f641940b09079212205941aa8c48a1232f5c5ee84c5081b1604206507981a203548e75065865e0574830c4c520a3188c66c50478bde0f4435985f107460084000917d215e23e40bd806511c2288c06586590db619b432a86dd0cfa034406a8c89179a30d4603843101660584807cbd1188f188c6424c11865a176a5e8c00122fa306c0bd806517a1301e000917d186a306c0bd8065179205943118c8517a306645ff917107a60d140d14bcd8322065456cd0a317fd288e14e91ae8d6723e4470800122fa42bc0bd80d500ca186c20a8417084a323c20c86b3191231f4152899701951ace1c28021006623e4000917d215e05ec032829d01961acc4cb8c2317a200ec51190ff032230f2511c499180d265e32a86dd0c7e01944a546b3800245f485788f902f6019414e80cb0caa1b7431f86b3032a252c66046b3800245f485788f902f6019414e80cb0caa1b74359864b02ea265c61e8bc300820f9c1d9809f08da04d45f14997853a23e4000917d215e01944cb8199185633045118bd8932f0a741a188f9000245f48578065033a265c6038bbf17ee288e02090fe932f00048be90af11f205ec032829d0196195436e863f00fe250c611894b808225261f3807892870cbc1e98165044e2f3247cc8e107a200048be817b088210fc0628c2f19121d0c66f8c8f196e06540cc8bdd065e3124609816507a52386848807e91a7105c64046bb89323012202d17b1966064c62242c7a10e329203fc00101ba01fc1638c8d032e066c0058c01192a46dc87042c7800245f403f8c77183a037430e832f058e436464c91b7192e32441f6843f087232546498195191e30dc0ba8bcb02ca23e2163c00122fa01fc63b829d183a0cbc857817b01ba019430d861d0196195c36f8699058e324480c8c93236e32640e8c5811532073e12a84c703a2073c2ed438d853a0cbc009801502be101412a42c7800245f4857807f18ee0a740bd80650196196436d86bf01aa186c64b83ed058e0f641c2838b23090b1e06e853f0a86470203fc00122fa42bc0bd80dd00fe0b1c2df85bb0a7e15542e0838d052e234c0c881950d76238449b8cdd0932304249bc3ed0d452386000917d215e0a5c0bd80650196195c36f8675184e333463f8c0b065e04240af9053098a09ac88f8cc68d77187c000917d0c36187435d8c27199a31fc668843b065e331c88f8c8f1fe609ac1458cbb07e6252a35dc61f000245f430e843f0872288c6428cdd19aa0cbc1f68c8f17b20a2c35d48d3871a0a5c06e82c70c3e00042df85550a7e01fc8be90af02f6187460a8c35188e310419783ed0d4610e46218c8f05162f0c35dc26b12951a8e03290ee871b0b1c00080dd0b7e155403f917b071a30ec6208c45032e12645fc438d80fe45ec163800101ba16fc2aa819103262b6460242c780fe00048be90af02f6019400583d5058e0e34000917d00160f5403f90af02f6019430e88d30b52032c3518659182a30d41c086db065e29ec35f85810d7516a621e85a88d47065403f8001001645f41ea838d11a642bc0bd80650196195436e86a10c46321465282230d463162469c00122fa42bc0bd8065189232240ca8cdf208e032c32a86dd0d4232a4351c26905850e36000917d00160f5403f90af02f6019430d838d0d4630bc6249187032206546098cdf0212411c06586570dbe19d483c815e8d470194000807f001645f41ea838d215e05ec3a586a30b0216a406586590db61afc35dc5a901aa019430d86230b561aec0ca8c432032105c620838507260f641f38c3c8d770354032861b19aa406420b8ccd070a0e4c35d45a98c36418422185a886330c642ed46a3a15e05ec61a8c1b219606440ca80cb17fe321432b86df0cea469c08484c50afa057c19684970bb516a62208195218d0e3e80c8cd4871b45f4857817b058f45ec61d8c21196e31ec659819120ba301406581090cae1b7c33a86c7234a1604262840d071a057c1c783310bb5055e000917d18f642bc06a80650c3600fc0e4801704a20e142c0900e80ff000406e807f0b76002c0ab82c706d2265a163c07f000203742dd800b033e0e040ab82c722fa0f54857817b00ca186c30f861d0d4616a46178c89230e0f7453a8a7b051641542018c8f19b116a6000917d215e05ec03285a88d4700048be90af02f6019465b85a98b524152163c0dd0b76265c15e8a9f01ba16ec000917d0b3e)) (q (ReplayFast.packedGroup 6 0x32b48db8cb6944745f463d8c7f236e288a5efc253080a06640cd80bb000245f4857817b01ba019430d80cb0cae1b7c33a8699081240648db8bd117be0564008810904aa42c46094bdf880a094c5e886550dba19f40cd817b0c360cbc8df8c3a97a3196436d866d0caa1b7433e819b000245f463d8bd1186910266058c7f195a04248b942538812238412985a98b523122129c00122fa02ec47c80c902a2054c0b0807f215e034406c806502c60594129843d223e2fc45eb8cc722c6412462b8267007e0724127869b0db618cc00b8bcd870a0f6a129c165019205440a9861d03a2412c5ee840307f6099c1408a8b04a63174852869b12871b6c31948f9a25610f46444409880a06640cd800122fa23e4204857f94463132204c4050336066447c815302c202ec03f800122fa42bc0bd80d101aa019430d80cb0caa195c32c86dd0dbe1b6c31f867d0cea1a64363866d132e1acc80c857f189245ec621838d0b02102412984190136099c05b8bc28aff054c0b08199033602ec03f800122fa42bc0bd80650c36058c0b2894322e2118427584f503522f345ef857f0b020c646574bdf800245f4857806504aa1d2c00291cd00f12f3665b81d10e96160c18c494397be2efc8b189428d670584620816302ca2fbc5ea916320921acc62a4997800245f4857817b00ca032c32c86db0cda195436e867d00fe31ec61a8bff1912301c8b191a291f3058405d807f000245f4857817b01ba46dc6208c0b18fe32b40b2829d17aa458c84b8c54880b02ec03f800122fa42bc0bd80650c3a053c5e28405033a23e43a1829f0196195436e867d132e2f345f38c44979b265c000917d0176053c202819d11f21d0c14f807f178a42bc0bd861b098a2f3480c8c43210630325e6c0bb000245f4857817b1882420c6054997800245f4857807f01762f140bd8065029e10140ce88f90e860a7c06586570dbe1a6430d816102a62f344cb8ccc979b054c0b0800122fa42bc03f80bb178a05ec032814f080a067447c8743053e032c32b86df0d32186c2628bfb2032310c606816302ca2fc45eb91632092099c5e64bfb898a31046638bf382ca447a47cc07f0002067484380bb01ba46dc64f4405800201fc05d8bc522fa053c857817b00ca186c0cb8157065e0a7406588f90cae1b7c33a869911c205640088255080a333466f90192365101605d8404978b037430d9153233233348dc838e91f30584000917d0176053c0cb8157053a0cbc857817b00ca186c06586570dbe1a6447088f9199a337c4cbcc452032058c0b28cd517e62f642c0904904ce094a47cc157080b131431181d18c3641120abc61b195a32cc80c84c5195d053e89584c5190902ee000917d215e05ec03288e111f202ec6178c1b178a0a7c06540bb83a22384000917d0c361874202814f02ae2a6405d819b18f632dc4cb8be98b0232ba05dc61b080a053c30e8157153202ec47083d10bde179c0ce87430b56155c54b4157880a053c05d81d102f6055c5f4819b22f60f4c6024be9880a02ec47c88e1000245f4857817b00ca2fec5f480ca97f7055c2028bfa82af10140a88156880b02ec0e8819f0809053e0a780bb03a223e4470800122fa42bc0bd80651806032c5f4819b189b31ec14f8cb697d300048be819d17d21d0a601c1d102f6186c32a86dd0cfa2fec8df917a97f7195436e867d017601fc0bd861d033a421c61c8be7a13a068a05dc1d111f22384000917d215e05ec032813f032e02ec63d8cb7053e032c32b86df0d8e265c8698cae932f00048be90af11f205ec03281d111c232dc63d829f0196035430d8417132e0e4c655414f83a2053c0ab819f032210160c986bb0809055e0ab819b17cd2fa614f8ad897cf055c0cb807f210e300c24c8ca482af05840e888f911c201fc000917d215e05ec0328c7b196e30ec14f816302ca032c5f58bcf0cae458c82486df18a6099c317869902ad2f968578be502be04248ad4be5865e2b625e6c00122fa42bc12782530392317462c858123512f1647080d50c36428420b89970726308a4a4c4190829250e5ff8bbf17f64124359c1c917cd0746000917d215e23e40bd806511c2288c06586590db619b432a86dd0cfa1acc85081d119122f3461a8c07201e195436e863f00fe00048be806502c2058c8b18be9189a015c01f9079129231f20e8c8e10d664284000917d215e23e40bd80651446032c32b86df0d320cbc4a1824f04ce07424a1c8e1000245f485788f902f6019451180cb0caa1b7431f807f000a2f141f6807a83a3074447086b321420cbc000807f12860fb45e2c227194d250e000917d215e23e40bd806511c2288c06586570dbe19d432a86dd0c7e01fc068822100f6000c01d803f02b230c45f28bc483a3238435990a1065e00048be90af11f205ec0328a230196195c36f86c70d3219d406880d5032206540e890b31982303c66f8cd5071204242c0815904a610240b082670832026c05b8bd883a306540c888e10d664284197800122fa42bc47c817b00ca288c06586570dbe19d431781d10072017c030805b1286188c66c8c1318ba0e2c08481c9002d250e6078bf317b204240b3815883a3065447086b321420cbc000917d215e23e40bd80651446032c32b86df0d8e1a6433a81d1038a09548da9065071641420e8c19511c21acc850832f03a2) (q (ReplayFast.packedGroup 6 0x2a12198c4c50176000430d85bb0b7e173c29f815506621cfc4cbc091082e00a40a7473f800216ec2e78155132e1cfc06f807100e644fa39fcc930c3e187439f4331898a0624043912b0b420cc4643843f01c60a5c49b41558c3a023c132802702a91cfe0468bd7051609ac39f4997992632041a1861f0c3a03fc07a8c43070223e65eb828b11c309ac1ee414f8c3602440a7841482ab187c30e808f04c2099406f81d511c102ee05d815501b60ae447c8cb282ab000430e81550c770d9465941558c3a0cbc47c8c85004e008c13240bb82a6055404380650176265c14882ad05720acc31d8c7b20ba3234071803b04d643f404e49978002186c2dd89970122105420b8449144700a406f499781761314000861d06ca32ba469c269059502ee262861b0c3a0cbc05d8027004600a406d826511a523e6000861f0c3a0cbc47c8c84829f112406f40bb8002187c30e832f0176053c47cc08f0566098413281d50b76037c2e788e181ea0a3a1e9c61d011e0acc13280350c36105a129c53f0ca502ee19784c502a60554043800100ca186c1e8843f017603fc03f8c810b42024420a80e30076037c20c809f052243f205dc43f07a2131404380650c3601fc6408c350b42024420a80e90076106487f8291052e0cc42dd407f8bde179c0479161056644f2000c0dd00fe03ac0718001183a2f0464791532141000603f80e301d6000406e861b0c3a02ec0c9819504a6447c1e985a911c223e46598cd519be0cbc33748f991c20f4c03f80e304a6447c05d81930c36187447c8a99132e188c5f4499787a6187430d88f901ba000403f80eb04a616a405d81911826124c26e8cdb0a122a5247cc8e10176064c0c8832f180a23e42498cb091f302ec0c980dd000201fc07582530b5223841978cb701c6447c6578581179e0f4c068861b0a122bec227843119560fcc65a48e181ba000403f80eb04a616a405d8195032616b68be865e8b5316ec8db85cf19210f4e12980bb032a037403f80eb01c60f4c2d4819302ae447c5f382530176065406e800100fe03ac07183d30b5245f40a7819302ae0cbc30e858110c50f4e1aa85ba84a702ec0ca8193032201fc071800122fa186c30e83d304a62b642d6832f15321aec2c086230d66238460746bba146337a2d6c6bb1965094e1e980bb032a06440c9807f01c603ac2d6863b11c21acc26282531929238624c877b991e2f62359cbe719b1094e000917d00fe038c05d81950b42064c31d832f032216b408483d3018242bc1c584c519be1604129822118b118ee6598bcf098a1dea2d6cbdf191e2efa2d0cc85179213146478c8087a702ec0ca819100fe03ac06e85bb0b5a173c24c8c9486ab173c5e58c95191e419a198c5cf18ed02ee03f80eb01d230dc05d9087187102ee03f80e901c62f0c6478c43000245f461a80bb1892160430d861d18760cc41978389153230f41ff843115150cc603f80e901c62f0c6478c43000245f461a80bb189216040758c37018242bc61d8355065e31140cc8bf90212094c1108c3084a7019401f81c90c76095205dc07f01d2037488e85ba80ff000406e861b017601fc6139019236e428203fc0bb00fe00048be90af02f60374032825307a606440c9819514462f1406586570dbe19d434c86c70d6646dc30d86b32032197c2048beb0212057c1978331195e168420644099826102465b46b3981631fc656840982120cbc0af43d384a602ec000917d215e05ec06e80650c3618745e6819b0332288c47086b30812406447c89970cea1b7c32b80cb17de0cdc1978a9907a616bc624499782b60574084832f180923e606e80010176066c511917d215e05ec03288f917a2032a359c8e1179a06640cd8253017600048be90af02f6019430d861d02c2265c3598bf120322fbc19b8109065e2a640af85af0cee31240e886db02ca0ff43198bdd151242946544bf198822fcc06246b382c2265c47080dd000202ec5e6819b14460664129807f22fa42bc0bd80d100ca186c06586550cae1b7436f863f0cea1a643638bf10d6640645f5810902be0cbc61d8caf239a1034003807897d73014606838d08191ace656832f0d65265e47080dd000202ec5e6819b144606648be88f9132d2f36000917d179a238406e80bb14461d0c14f807f210e31e25e6c8e1000201fc05d8bc504a645f4857817b00ca032c5f590870e86301c601861b203200048be90af02f6019406586570dbe1b1c1298bcd081a32825e6c0d91799301e05d8c9e980700048be8c7897d7195c36f86c70d3219d4857817b0c362fac0ae815b0026197c1978cad196e40642068cae97d705ec06880d50c36058432f8bf1180632b461d901902c605946578beb179e160402b840b083202ca601c61b0c3a0cbc3598a9920322fee31191b297e3312465b904b065e099c0af8011049d197e63d91971909101632f80ca84a702ec03f800122fa42bc0bd80dd00ca186c1298193032a055c511814f178a032c32b86df0d32238420290190b52073c5f3c62319a9073e1978581039d2f7e60784c5181916a666f84c503a110161138c9e84a702ec000817b01ba186c202819b0332094c5118bdf17ce102480c91b7066e0cbc5f783d30b512fbe609843d181910260cc819b017600048be90af02f631048e2840897cf45f463f91b711f1288e511829d053e) (ReplayFast.packedGroup 6 0x1ef630d808f22621f021c7c6a918ce186c2f785e70c3a0f442a685610f761ef45b18a9701be167c1538b6518f60b3c124897a8217000430d810b09e60e3a2a5c61b000213bc00580c5191e3fcc7fc850302ea32ec5f88ccb07e2241a1c7c61b1952466466f8441087a0e3c626410b8176042a086c2d904c1042e6548ca7030e021c0328ca906d6032c005861b0c3a042c1e89019021a152c1978bfb1531152e0398001071b188c64281d1820231a2086c187010e019406586570dbe1b1c34c86750016186c30e877b03a2040419781cb071a101c3c4815d049e106404d816104ce02dc5ee410b8016000430d85ef0bce18742b08c4d021615343dd8b63152e0cbc311859f190a315c5b2410b8cae1b7c33a81870016021c30d861d0ef60cbc0af8a97021a042c2a585da99530ab48a94ca798e2188c63a45839532057c2c1810d0216176a648c6bd18fb1b7c3634c69811e0a9c06f441581221052204c1490811315e1538c5698b3019406586550dba18fc03d80050ca5315e30e808f04c20b6e16d80de98ab03f40de4c4d999a188c6694c4198be073c5e34c3d8d7e31d2618cbcf039e31ea0abc2b902ad301e30d8c06981f17bc2f382912279301e7fc8c3a980b18740be83651875300e30d8ff897e7186c20bc091082d2fbe82180de97d7187487c8aa697d3160450c4aa580e22a925e8c61b1ff230da5e6c61b1ff230d40e78bc2978b32240e78bdc920317bc2f3890095f70adc8db4ad98686186c30e8c911ff231041c08a2386d229ea129c06504a52406156913c8f23024430d8417072600041fc8343225631f422083e71912323c0a78ff9179205d41568c350702059463b83691201002e05d800a8f1b0714329477b8cb21b6c3478c89011e458463a834306d60004032861d238e0a9c0e382650422009c018831b028e304a357c31b20ed1a8e0aa807f18fd05561e8843900fe32020a8c2970542318205ec2b302a902ee30d800109e5002e30d80bb09c602f480c8ccd02a21a8c10c8cb3001605f482d400b99be002c14f8441010e01940e5854d0ca508663518087030e0cbc10c46a381c61dea10cccdf053e186c80c8ccd0882024403280cb0caa1b743258219192a323c4a48bd88433186c80c8cdf199a110414f80650196196436d868f1446337c14f8ccd000201942f785e70c3a31c42b081cb0a9a08643c685a18636053460741518176138c66f861b017a406466684410122021c642916118e20a8c2a685a102a232cc0c386a28b43138c64280bd01d616841538c948d471abc30d90190d463332357c61b203233341f38ff3198102f605d84e319be021c000861d19aa02f407080e901d6038c6228c9517b2422c0468cb3039e32142c0832f0f221abc552c2a901bd2a2e2a18aa48d5f03ac64a80e317b2073c64280c119be31c40e582550d361b6c34786af0a8a3372357c0c100ca4372198cc7119be17bc2f3861d199a1584163c54d1549073e15386ae817b138c66a80bd039e32ca005cc71058e002a0e7c0bb09c60024000861d05560cc41b04151800242a205ec0bb09c6337c21e808700ca061c15280cb0cae1b7c34c80bd22fa073c64240bd8176138c66f843d010e061c03282a50196195c36f869918e202f46428581065e072c12a40bd89c631c405d8cdf087a021c0c38065054a032c26380bd192a05442e18cdc862f15f42ed4151811e0a9406586590db61a3c30e905304ce098c0e286530422152418b40bd811e195c36f862f0caa1b7432584e3010e019430e82a70d5e09841328bd904ce071401d80bd013a0ffc0a88016929309ac4a44a2380020aa44a54949929202f24a5c0910c3604043a1ca23082d1afe2a38ce08d531d0c65b463b80ca334c4a58cc48b430244000861d01c2038c2d082650987009c06f40bd8076028205dc0870002019430d80bb017a130c048901907a6105c6668c850726330402083e7191e2f64071814f05220ab415b8c9518e209ac0e5824f00f6430c34d414f8122186c20b8029029e16ea261c0bd0176021c0328cd509860a4415682b705720acc64a8c711966321407581cb030e18ec66686a90806455a354c0650196194c32a853f0dba3fec31f8cc11346337231dc4390ca6151c66e44c3817a335405d8087000218742dd85cf192a055466e8c8509860a4c07585bf0a7e01942a08ccd236e31c40e590dd0ca61a3c20186db0d3609522a0c0eb087224da261c1870c750cc61ba8ca482af000483740bd810e06241988291055a0adc15c80bd02ae32346338997196902f619882b3056e0ab414880d7098613140c480bb010e186c2a09019082a323c2128417070a02f454a86a9088a2a2c35f8cbb07e6334235fc3ed07ce330a354c0650b6e14fc35f86a918d51afe032843f21e61afa54ac0eb01c62f2a35fc0650d7e1a3c1ec83e721ba31a205ec4c50312021c03285a1225631f4071803b087e02f22a0c2b3056e0ab414880651902324c63680eb03961aa42da8cd7132e331c7fd8cbd00820fcc03d863f0dba1a2c86e82110a820c5a4cbc0eb087e151c49b46a9839616dc29f84e50ca502f61f380bc866313140c480870002019430e83310b7616fc2e085cf0a7e05544cb8caf1902324c1b080eb05260d9c16486a50d521b6c368868f0cba43740658c6d087e46dc66349978c36265a545c61d09b6))))) (q (q (q (ReplayFast.packedGroup 6 0x32120aac43f02aa1e44642407f817a31da009c10b002600240ab80138afe042c00580870002019430d858300fe45f41ea80cb0cae1b7c33a86990d8e094c20482190c5a1aa46569019195e1ef42c0840d0816004c00a841902b609440b0826704d62f3c07a80b68c5b0f542c180870c361874197878902be0574008810702c2093c133826b04d218b43118c38843310241298583010e01942bf810b00fe45f41ea80cb0cae1b7c36386550dba192c005861b04321aa45f88caf0122323c4a48bce843310241298583010e01942bf810b00fe45f41ea80cb0cae1b7c36386990cea002c000861b0c3a0cbc3c4815f02ba00440838161049e099c13582690c5a188c10c462d97ea2f7462e805d13451026129807f22fa002c000861b191231ec20484f30ef5102603f917d18f6094c2c1808700ca15fc08583d50196195c36f867500e2002c000861b0b4e19a41c08ff9029a2f92129c583010e01942bf810b00fe45f41ea80cb0cae1b7c34c8675056e094c20485bf15f614fc65689371969102615b80710016021c000861b0c3a0cbc3c4815f0022093c135814f0b7e037c39f853f01ea2f6c57d854117a9094e15b917d0b7e2bec29f8c7f126e321a03fc5830afe002c04380650c3601fc1b580cb0caa195c32c86dd0dbe1b6c35086750d321b1c34782530c7610246568c670d52406465790dd081a14fc1c48ffb19551026005836b0b06021c30d861d065e2a640af8011049e09ac88f84090c5a31d2204c583010e002c197815f0206187430d87870002019486e8c0f081118ee129807f0c7632b4039835f86be0f7a31dc07f1242094c2c1808700ca01fc1b580cb0caa1b74350857f0016301431d8c0101b614fc6038c0f8c3618742d585a519822a62603c3df19a53016129807f0016322405d877a9803023c06586550dba1a8430e8653038a169c1318267058518ee047857f0c3a329a129c583010e019403f836b0196196436d868f0cae1b7c34c86750caa1b7431f857f07a2094c31d832f18ce31bc354463b8bce17bc2b0800b010e186c30e8a990f12057c0ae8a970022041c0b085ab049e2fd431d826704d6017c5ee89a381ea02c2129c5e700fe17bc1e8856106d6160c2bf800b010e019430d861d04a6319c63d86a9011e15345b18653038a167c4a5c26304ce414a129c07f04a6248663a80bb0593188c6384253801601fc2c1808700ca0dac06586550dba1a842bf8c050bce17bc1e885610016186c129854d180216a2129c0870afe02ec66f899719c101fe2c1810b010e019403f82c92376032c32a86dd0c7e24846568c670396094c7fd8cab134632d2490c08700ca032c32b86df0d3219d42bf800b0c361874197878902be05740088161049e099c1358269181e1aae03280cb0cb21b6c34786550dba1a8482b8253069e4552164c10b00020b2405e8c7a8593160c03f857f0216021c0008065052e032c32a86dd0d42315c8958c5f12961aac2e082c92356321c1b38c3507ea03fc4908c828d57021c03280cb0cae1b7c363800b0b7616dc069825308a200548264583830e05f460386aa80ff01fc08591bb0afe002c04380650c36187406586570dbe19d434c858318ce0cbc3c4815f02ba00440b0824f04ce09ac1348c0f978e443c62545838cb21b6c34786550dba1a8403290dd0a7e151c2db85c10592169c65a407f87a215fc03f8c0f18f6061c4a583ed190d15fe085857f0012055c2bfc10b0afe02ec5fd457f821632340c3858322fa15fa2c1c10b191a061c00580870002019430d861d02a2032c32b86df0cea331c66180bd18ee45fc2c14cc7821632340c383d100fe15fe2bf8c76998b0cbc18d8a129987186c86b4cc186920b2265dc26118f5329e1308267010e019400585a720a9315e00080bc980b17042d382c89803167c5b14bfb991a269e64c8623192915fe0438065021646ec06586570dbe19d4120800b0002186c30e917f0f0e057c08181090afd252e04380650196196436d868f0cae1b7c33a86550dba1a8431f800b18be31ec62c807b0a7e000c00285b702be08442e08345059116a630d8b670b562d922bfc1491801042e00580010c360aec085807122fa0aa42bf894b0b52269c354810101be16bc3e049a7a332315a4a5c2a907a2252c65480c48aff042c15480010afe061c602908b18061aaa2bfc10b0552000430e83650afe042c154917d00e20aec00580010b5232dc6538bfb134d32de3548101129632dc06f4bfb8c36187466049a7934e32223bdc6230cdd15fe08582a9000218741b2810b055245f4005808700020194654857f0196195c36f86c719762fec0438065021645f41548ca90afe032c038800b0002186c30e877b19830cbc3c48cbd8202037a65dcc7b0d52252c5f88cae8ef7188c3bd4cb78f7a32ba653d17d18af002c0008c398c3613cc337c61b0c3a33346428cdf20320cbc3378cd497f7195c36f86c7021645f4000861b043313cc005808719be321410c8cd517e30e2c20646ab830e0624659468580020aac30e836106ea422c61c438fa17a032a085c10b00020aac837410b8016000430d810b02021aac6548337071e1a12355c10b0002186c355890789e632ca355c10b0202002c043800100ca186c30e818919520dac35480cb0cae1b7c363838f195a01cc80c8caf0f7a037c15386ab18f5) (ReplayFast.packedGroup 6 0x9ac5e1438f8c36187461b8bcb192a059426288fc86d7186c63b8bc9186a32140b28369098a240a1afc0010c3618745d18ba5173a3ffc197840a839f187c145861b0c3a2f2c5ec84c5129a445c118815786fa0862062c0010c3a0ff406a80dd01a205ec0628c2118522e6c60c808b00d20a846549091185e45e40e7826104ca10f460b8bc104ce007c02281570b0603948018c1482af106416b8450829f16048ae410d82ca23aa062cca9018a0ff406c835e82170c6c30d861d065e28aa062c0c500020e3a062c5e707fa24042f7856101ba035430e80c518da336488d810d120233640cc8be6818b0ff4480836b0bce17bc2b080c521c6021c0bd80dd01aa18740858157032a16840a7824122f2073c130826502ea099c0e2865f0d0a31ac5fe8c331882312c1c5810902ca011407280170c5a0272342c31b18162fe45df854d01ca194a32fc2c72232444c163c61b0c3a285c528815311e9053e2f385ef0ac218740a782c718d6317c639832f0b022a2a2d0c5e70bde158430d861d18ea304c669831b19c2151c50b8a51230e054c0e7817511e9055e08583fd1202037406a861d02ae197c2d0826082170ff44808191033219a4119837f02160862086cc0d0636285c532832f0692167c6408a29021a299a163c31b058e0cbc5ff414f8c3a053c337c32f17d10ff630e83fd011e0a9c1328027197918ee2308fec8b4319bc2d0863a8cdf179c2f785610c3619bc63a8c6b18e231cc262854314a119be30d866f14a2444c35d8cd28cdf187426284c719be444c5328a170afa3042334c0011776188c5db463b85aa0862316c9430c9d160e87e80a087fb000483a8ca921220ff41c7861b0b0616b666c862309e633522c1c32f0c3618742c185ad153205542c0831b18e916b62c1861b09e616862628bdf063631c22c1c32f0c3618745098a19098a16042798cde871f0e3c5d4440d91d60d3c47b42c78c3a0c6c6058c1302aa0b1a1fecca90c3631ec64484f3188d053e644861b0bde179c30e8c7f0ac2053c50b8a5114ca0cb619684c7062d0e3e1198c9a871b000430d861d17422e645d48fff19890cc616980de82af0cbc0ab85810c460cc20abc5e70bde15846698cdf098a186c30e832f0c4630f454b410b898a3292005c4c504310006005914b0c3a00041b2800a80f70aac1b2400b801630840ab807b00e2186c80c800b184e042c00580010c362fdc24c84f31855042e0008bf30066052203dc61b0016000403d84f3002501ee30d81572032002c613838d02ae054403d83f9001601946178c1d1832444422080eb17e60e4c61183e718b218f4006821280f7186c80c800b00ca0f4c5f98393184630746138c19183601041f380eb00f618fc36e868b021643720abc3fd0b0610341fe838d06d6002c0008c2f02ae30746148c271832022c21e838f21a2004a1c7c0eb011e002c17780650c3a032c32a86590dba1b6c31f868f0b422fdc18d838f042216740e2894a8b4303ac00585a1021e18d45f045a1800201cc0a4440d87fa10342c1d17d02ad15fe1b481a282ab0554609454b992631dc2c08c98881b0e341fe836b07a20314005861b185e30a460c840d0a9a022c0058c1d01d624dc61643fd80160ff42a58afb184d152e1c681510016000430d8c29183213cc0058001017a306c0e5808b183a03ac0098c2b21921aaa1fec38d0016186c60e8c29052e022c1fe82b70b7e14fc6168541081b06040098ff918290ff61c6800b183a000430d84f3001630640458297002630ac4cb8c2c87ab46ec1ea8c76871b002c61080010c3613cc654800b22bd055e005909082ab16045ff414f9912153462f410b8a8e30b203fd08f0c7d004e0c78c2a8017000400980e1001601fc54a808d001202ee15c8bee80ff002c00980e90d09002e00980eb01d201fc0858001001601fc0a78071055232dc000800b0026053c05d80e10c36187419787891549053e05d80010016004c071807f01c2186c2f785e7029e2f3c354808d191e32bc2c087bf01be0b4c5b385a5220d053e05d82410016004c03f80e90c3618741978a99029e0f4480c81550c4616043378ff91885055630d80010026038430e800b01760cbc3c4878701d6037c16985c91535053e30e861b001602ec197807f153217bc2f38561152e16ac63a86bf19a502ee00980eb00fe03a405d810b97a22fea05dc01301c601fc0748bcd186216b400980e3188203a45e6807f178a000400580bb189a01cc1c640bb8c3617bc2f383d10a9a15843dd838c80ff32a400980eb0002038454a808d0c3a186c005807f191a0cbc3c380df056e3184509814d2319004e08580130012055c009c0130216002c30d861d0176053c8cc815507fa0cbc54c85af19be3fe41c08c4908170da453a43fd8026053c8cc861b066e1aa465990190882152a0a7c0bb00260004205807115f60adc0a783fd195a10e465743fd8b7600040a7800b0c361874197873f15321e241fe80df08922a22205c0130002186c205905d120d102e00090d10816187430d800b01760cbc3c3800118e21684509440b89ce004a129c26b129908662d386688177004c085800b000202ec8cc81550432110421e90d104a510261b4866884a7186c86342198c361aa466f8ff9070231241b4886e82ab436464c40bb8026042c00080bd18f60554895843b0176)) (q (ReplayFast.packedGroup 6 0x73e0e380690ca6414c29f8269039e16fa040cc1d0c3e170404085bb05820afc159828912b1093e60c8c1d18564324610801300022e6c07b806900da05441b3837d0462305c1278213a20a2f020e7c2b3183504360058c1900d230a404580c51842054460e82ef0c3a0e0460a818106d203b408681cf212230bc047843d0196195436e86a120aa46ac133859d0f1a098a0e7cc2118320bbc0e784030811073e04582c701da060403490cc821b03140058c211832054460e8c1501da30a4045818100d230ac86480cb0caa1b7435091ab0b82020461785c31859020603485bb0b6e0acc29f910c8017031430d800b195e04347fc8213180632cc2628c9b00022ea407b806d0bbe17bc30f861d04620734655853b0102314c646861b0c3e31ec144826912f2149c65a41cd80aa3fd2086c00b018a32bc61d810d066e1aa464680ed02fa319c14a8069010e17bc2f3861f0ba6156465a81cf0a8a410426386530afa07342ed4213996613140e7c6a9191a17bc2f3861f0ba6156465a85c30b51043664d8c8d187603b4633829500d200045d4861d021a08c462981c7039e170486880d501ba16fc29f82130d161b7435082c504ce09a465d41cf8c36073a163c61b0b82073e2dd80dd09e5043661d817d00022ea403680870c3a32cc21d80fb021a020604782b304ca007c040410d80022ea464680ed00d20a5406586590db61a3c63d810d04620852086c29500d217042db853f21b9002e30d810d1ff2002a0a7c61d065e053a085c4c70bb5002e08586b3039e042c062800b134e188c63885ef0bce187c2e9855919ba170c2a290bf06922faa005c00b19bd073e08586b3018a0df4086810b039e0b240e789a70bde179c30f85d30ab2188c66e85c30a8a45d45f5424f84de039c82a41cf8002177c30d85ef0bce187c5dd8c7519be08c426285d30ab214dc670824f0636304c0c881ce849f294452a8563149d073e0008bbb00da05320aac2691299043608580c502a2061c043861d07020cb406a80dd021a31b46498cd9188601a41b480ed20a233540cc8c0d153e0c6c505832f0b5e167c64090e92171043619680dd01aa03141c0810b0c3e18740e784d7033205541308265049e04346198c4917f20c6c1a3874b0692174c2cf8a1a821b099c10c84c702a2061c043810d06d203b454f840306be15f41638bfd06320d1a1afcc75058f01a482a410d8432131c30e8c61193246341a3874b1fda0d2450780af0b56043416343478432131c30e838d153d05561c081510c3a0f6c0aa8c33186a31245fc831b0cdd055610c84c7030e021c30e836901da2a7c201815500ce032c32d86d50d5a0d1c2c0857d18be0c6c1af4347830e31d4644831b068d0f6e30e854b22fe45720e7c0c50216073c4d3432d8216186c2d680c50216186c19684f3039d0e362be835f9822282a0e7c0c50216073c1c78668839f0e040ba81cf0702002c62241cf8c3618741b4835f0c46073c5ec435f8c36337c5ee84c502ca240a196c61b1932188c872425380d2084a127c08f0c3e18748498260839f059448188f7065a24120abc0010c3a2eec5d18b9d0b020cbc511410b8216023c159861d04ca16fc086c035004e17bc2f383db0ab9042e0628253021a31b4640815703220654606810b19a9055e64081cb00d2324c621836901da466a086c25301a203640868191032a055c0e791050719073e0ca819118be32145ff84c50636169c8b24157818a055c0e7865e82af187c14580010c362e8c63b8c5f190a2ffc262831b02ae24fc1189116821b094c06880d9018a0e041af8199021a093c1979105000218745d08ba5173a2e641b4831b1415093e0cc84e4821b03141c0825301ba16fc1af8199043214fc0a88187010e187c30e828b02ea1394197810d049e30cc4708bc6849f01a486e81cb00d21a4c34786d10db6197434d8255049e100c13591370195043630e8c61186e46340868bca89cb054463b8c5f186a2ffc034836901da0c6c808440b8c3e0a2c0008ba308162e92129c0c502a2061c043825318da320403481cb065e19d4272800122522ec2272cc811926186c30f861d05162f5c13580e7129a093c34c86df0cae032c2728ff919a919d6640832f1926186c1c08c4306d213cc316c61b0c3a29d42718cd48b433204649861f0c3a23e2129c0c50c3616847fc80ff0c5a197c0e7825300da4412129c0ff0c363fe4062815100022e841c68fff0396055c10c806f011a0cbc0c380870002177c2f7861f028e00c400e810302be19e436a869d049e099c13480b5173e10c419085350419073e19780c502a2061c043861b0c3e18741458253039e09ac073894d0e7a253c262840318e2032c0e5918a84a7000430d861d1ffe094c5c8465f865e03fc30d8ff90002187c30e8ba5192a01b4262815704620a24627894d04da44145e5462d81fe186c7fc8151030e00045d18c7718be32140368069087613140ab910500022e8c036861b1ff2321407f80871792039c06586550cae1b7436f864b0cea18b40de85091906124c2488bff18fe052401983da8c5b039c043816102b608c400191170139168630d84f306bd102e000861d173a23845c843fd8cb6032a1afc0c507020d7c1b5838f809e3fd21b5c61f0c3a0a2c0ba836b065e0e3c1fe84c5188a23845ec43fd8c36187453a894d06d2) (q (ReplayFast.packedGroup 6 0xe741cd85fa858f022414e908c84230c6c163907b042105560aa8f6a92f31b3c1e3473d85061cf24acc5070381032e03780ca929f0a7c878494d8ba218824a5c4c102bd25262c7862092870cbc0c38158926f064c0dd49218b220a32483c35901bd240e155819b197924060cd83dc91ff04d409e8111061d23f60cb806f07b923ee0d2809f11f3193433f48f7852a15142e185b291eb199432748eba22a0692470c03b04311efe1c890088f7b00d41e447bb8bfa18823d0c2950a8a170c80982528f23190c844478d8a4e07b23c3c2b90b791dee018820c8e9711cc091473f8a0a184a0ecc1d904191cf621980b48dbf0a4c89682508dbb0ae41b146dba05a14d236cc0f5086202d236bc39107951b5602b86d381ea02c21edc08904d207241ed46d1a1860862367c397072a17ea142c2850c411a6e0f586890d351b1e07f844e8d8b116c1d584748d7f439c1ec410d80d204321edc29307b5160e04285828ca701a432946bb80d2466a35cc0e521fd1ad602890008a83022c2a046b3852a265a31ec06b0c791ac6044916e8d5b0a5c8d540bb832602ea355c5fd20091aa630e901e8d4701cc65e46a182fe472a34ec29b22151a660008ffe80fb019403e407980ca01e20acc08702b108460348210814302140504251811209420adc08702b5057e043815e87b301ac1ec409d810a02720aec08702b9085e0348216828b019c0a244078116101a04fc085013d028e04280a28c671b6c31946898db61a22332c6db0cc9190e36e86428c571b7431546978dba1b12349c6b10db11a3e35886d28d171ac435c46878da21b5a341c6d50d0518be36f862e8d0b1b7c35a46378dbe1a1a00bc637002d18ce31980168c5f18bc00b462b8c56005a03bc0e900ca01da33cc10900ce427a1afc17d06bd19d68a5906e8ce7023c81540b9811a02e205ac08d016914de2ff85368627180c189466f80e23f82209c0910825087e038821e84cb023c132425d811e097212fc08f04bd098604782608cdb023c7f54263811e098a19ec61d067912263008488899f186c26744d18c361342269c61b09a502ce04680b28163023405840b7811a02da0a4c06f029114d62ff85348a7b17fc29e45398bfe14e229dc5ff0a75123e300848e8917180424544878c02121a246c60109190c463018310862b180c18a430f8c060c3a30bc5fd0c2d0cfe30e833e8677187419d44d58c3613521efc07307bd19a60008b308cbf1814309465d8c06402a32dc3992011196602a90028caf01c47ed465580022eea31ac001176d18b60008bb48c4700045d845df80022eba2d7c001175516b60008ba48b5300045d145a780022e822d0c001173d152e0008b9c89cb00045cc44c780022e52205c001172110260008b9a880700045d443e180022ee21eec2b901bd0f6e34b825087ab164c3104077a2ee01da1c6c19106d701bc83e435f810e041c0b18158821f043c0a5c06f02950d560758634868f10cc31043378c42164c190820c828f01bc0a3432d8b2e0a2218cc31902ca058c6db43199bb6059c71942ef852e03b41b482c2829b01bc0c8814c8593431434c4255810e0cbc15081cb04aa1a6c36d866d058f061c034831b22e1093e28481be8433019403b4215832a14140de421380e60f820e7c50503870654278415781fe11420aacf2906363a120a8c6b10d9d053e36e8672821b415c12490a6818b0214073826f008a0272040c001174d004e033806917f9002e000800b00262e6c1158c1e8027002c00080810026002c8be861b0c3e0314086814f045608941448ca11ff20cbc30d861d19163294262894d04d231420a7c10d065e0314009800b22fa00040a7815104462e9a0a8c001174a186c30f861d173e0a240aa41478322051a0a7c00103850436005917d00022e8c1158c78818b002c11480c48197064406f40c58002089c5d340138026002c0008081975208ac64d401380260e04005917d0002187c30e80811762324c6218c810b420da41978a7b0c5a031466c859f0ba629f2062c04f22fa187c15b85bb02ae0894144408180260e04005917d0c3e187404080c50196089414483db029e312462e826907b9032e0c3838122fa0f54857861f18ee322461a843d01da0da411285d3190e170c3d08214818b002c00983810102061c8be83d5215e187c15b8afb0b761704062810d065e0544115822504320a240e7821302ae032c1278c3701ce2f0a127c0ed01ca2f2a109c43908062b620e7c06b193d055e07d861b011a02d422284ea8197032c32a86dd0c96055c61b8c4f17960594022826d0139055e88b905282a3186c30f861d00a2013c87a805517c610dc47e88ff080223ea086cc77186a1a8c63f80ed00d64332062c2b70b76170407d8afb030e0e048be83d5215e01c41b58093011a037c0ce8219098a0d546228ccd23720da4076806b2172099c87b90fa810345f4000861b0c3a2e8c5d28b9d08160cbc0ab836915f629ec53a8baf080229c45dc843114de0f945d5401380160004040800b0002004c654800b045200045dd800122fa2e8c113837f029d02061148ba8802708a45d8400b8c3604347fc810d001630a404580c5184230ac0098623185d004e610824f183e306460e8c2b2192004c0008b9b01ee01b40a885df0bde187c11881cd182e30b429b8c230a4e02040e780e70425) (ReplayFast.packedGroup 6 0x1c47598f4700de3a8406d80d90dde0c6c1b18fac9d67390c7598eb100de01cc74d83eb0df13ace7448327092a01cc06c80711e7e036c377831b06c63e8a758c07300de01b46cb8d19092a3632744ce431d463a22752c5a50c493a2603780731f1e3e1424a8e889d4703642784e858c4239ce06784550b1e113a735c3250271392e0cf84fe9c8b0d3c3144e43893a13e43854e3f8e2638cc3874e3b8e260f5c37c4bd78b2a08245eb830e9c6701cc0388e2f8a321572715c2950ca518f631e82529c43071c70fc2a304a53876243813889170084014802f006a168c2454e1b81a616fa70ac10702ce056a709c4c502bd38461d085fa9beb033c066839300be00da6f5c1db04bd1a7608b8148857f022c2c081cb0ca6094c34e8695057e1a4c2d94ddd8742104a6edc8310ff6047c44e4dd780de43526eac1530995372e30e86209b93175c1824dc5875e370e28885289b83064c6074ce199aa17542c244718baa11c42964cdf82ea05cc02b80b499b7146429a4bdd8a6e14d40308bdc99b30bd4094831299ab136c2644cd38b3a144c2c24cd18b2e02bc1454ccd9efe35c41f38f889997350c79283e71e4d331e78b8f290b023cc2662ccc11959330e046808f0b2a08241464cc1811a023c16a8cbb83f60a1a65bc1fb062932be258860e995b1bd437886e9066e0d4c64680d701aa023c1b28f4e995732943f14ca78a26176a652c2ed19430d4c1994c9f86ca0df264cc09109a13256302903899270ec423a4c8b8b1a1882644c4011fb132161018536866f0c9c39183370dd20b54639808d011e0a2c2ca871d0c1a32062b7871098ef07fc1434c73811a023c16c8c5298d70b9c1814c5d811a05da19bc3370de91ece0468c748ea731c4181433786420cdc3d9875318e641623d9cc5f06f60ddc64687b306a602340478f4904de37b23d9c321224e1bb219bc32104ce31dc624808d0056006c016813319260dec1bb86e718d609246428c95191632043828c5d0c02088c19b8c8901361eca64ac02b003604cc0468153065e32646d8826b1c953216124877c98d70ddc1bd86f10056006c099808d011e32540a98c85193236ac1378c6a99331c14637870898d731ac7228e3b0636088c71f4c959b8e39ac75d8ebd063609bc75a82231d61324e37383210056006c0998c51191b092438c4c8b811a368c135826d1c3e08b470d4c899b82371418d8dca990b02340478deb02ce390a641c26d04d237d2640c08d04da09a46e44c7f9bc609ac7814c7b8a2214aa63cc24918a3023c6288c7902ca059c7154c7998a202340478dab02c6375263bc0d701aa02441b2800a98eb06dc0ba4c73811a31c608d817698df024462c4c6b98d631b41bb8e148e0b1b9c376811f0e0931b67078da102ca3842635ce13065e383a633c24908023bfa630c511049210042c54c5f811a05d262ec08d011e370c758826b1d65316623184d298af054c75f4c538b220a2a628c08d011e371c75181691c3929ee21c8a7a989f07ec1464c45811a310e6228c431c5e059c6eb4c45988a3a92626c22f0705312e3018620989300ac06a8148988f116c23b4c459c4205a46e54c4382c605946d84c4182ce377261ec05b016930ee2d58626866709241994c3983c2078c2fd4c378bf6078c1a0462b80d2071c3154c35811610ec321418f8542063c8784c3381e609e405a40fd81fa30c60c980de985737fc0218e5480a7014c8004b138ae615bc5894b0d8ad215b42b28b0c984714442964c21981e0d0260fc2bd06d930761349168982f13142034c1580ba04e2609c555043d30460c2810902b11d2e025874a981f023c15880de8cc70fc4239866300f1303608281091b45198e33181229817018401b4c07839209b48b442c985260b0c1649168980b11042a183d89807026c2114c018b0e2ffe1a1824106750a0e1418bfd81e602d25fdc2490b3e3d7a5fcc0af02f12fde481838297eb143c2954bf185aa0e0a5f7c32506212fae1938618827b07ec1874137827a007409b4be98b3e189a5f3c5f50a692f96158836297c7118c24343cf89662f521e2c3c500420f3a5f0c5ef0c412f7e07a80b497bb0e4c1e34bdb8c2617a429b4bd985ce0c025ebc5f70a752f56231848897a30bc41a04bcf88c612325e6c20906252f2e057817697930b7c2e94bc7895a183a5e2c20306292f0e1738bc1869e0c7a5dfc5f50a6e14d40308395078d2eee1de853a9773128c23b4bb78b3e16225dac5e50c412ec60db837e975f0d0c19e4bab89ba13e25d4c51d006d2e9e16f8382974b04b42464ba38a3a146c01b42db88c61352167c2cf05b506d60da81af01bd2e860978312973f128c3074b9d84060c3a5cdc2e906712e660ea825e972b022c042841e9723022c0448a9e9663129c3074afb85aa0df256cc44b01bd2a7e288858a899b116c266400d80d21b04875906d21e200341294a95811610f43214a8b811a03c406f4a8980b602ca53eca89030a29f2544ca891cde06347644a898316061c0c78e7294fb06240c38e9294f70e2c1f6807e94eb0654538c0ff01bd293e0b4809c9457010407583f300f1288e02083e700ff0f6403f80789433013c05945b98b9e16e2509c597086d283e06985ba91f3027447c81a49417062c18d81448dbf09a40e486de8bbb177431049a7832607024d1c4c109d9265e3008620873b)))) (q (q (ReplayFast.packedGroup 6 0x1c7c30884b30dc2111438d856b0ae238fa370c70300e601b401480190dfe0f1c1d58d7e87ef01cc0368d8f0e1e0e941fb458380da01cc6c584a909421c7c38186130abf17ac24444c78086039447a41418bea1232023c3bd17ce1232012c00100e601b47508d8b097a3a2426b84b70236033c227870b09b21c1c23184d5084a1232000c07300da131c6cc8001008e39cc01286e11f71011e0008d99176601cc036804702821424697414180da05042848d2c828301b41f285091a69011e0008d9900e601b4023855f1acd011e0a080011b32131c039806d004a1bbc6bf8d8f00e601b42ef804719e60afe4758620808f01b403985df03060394023862101b601cc03680270b0617442c885cd0ed6356c12f8d911b120a546aa84430a8a0afa2c1c0db019e01cc0368063004e114420c8597084e097c6c48d5508760a6c2c1826b04da356c1168d3a91d7033c2198f7f08a11c4e037806d09321392012c06d004a0064301860102722e4a377c4c71b320004370c4990d4301bc0368d1307ca346a0a0c0011b3201cc038806d1a92351c1f28d4c800301cc0388e5d0e260fcc7a081410e260fcc72e80731cc20004674862087530c6c35041ef91d608620a0c71307e639740f783a90282072c0e380db00e6009c7b08f1504fa097a1d4c0731cc107be6cc8e2a831b18fc10c41418e2601041f98e5d1766131c039806f00c6009400c8e9d031a39cc72b84f51de603a437082190c82191431b8683034a058409982fd061a3c54377814103de0ea43174e578a1239ca389cd991cba00043898e7300e632e4310471380e6366472e8f751766395c01280191d321c3c38f84b31cd51c3e2b685750ae61c4c38d870f1d37163466d4e999b3239740398fbc9c5701cc7154e5d87da0f9c2638d9900de126474b4d999b322ecc014802500323a642428e5d079604e418685370bde3a6a74cc06d1d32131c03784991c3333e41f68e189f7709247ee454f8b4a153a781c5a51dd30d3c3134c9189de324274cc4ef175a3f6a6ccc4ef175a01b465fc0810c412ece5d980011b320f9c1f683eb197e3eea6cccbb300e601bc6cc8e9907ea3a726cccbb3098e124c00080731dd1360e5d687ca976701cc0368f031b162ecc3168d9907ca32446c14f0380da3c0c2778bad200a0fa41f08620a00b3c0c2778fdb80e63efe0368fb98bbe1882733c3e907de35fa684d0850015341668283e91a11361e1f683eb1ccd1f2e3e58fb907ea3ef23e5c3f10f9513b61f383ed07d63efa263c4c709da3f6c6c34fff8396194a7f5c29b180d3f860f483069fb70f9c1f58fdb197f13bc65f4fdb87d60fb41f380011f7718845d68fbe9b0f131c276800100e6361c774ccc91f920fcc6488fb89d630a6c8804d8789da0fd41f8800100e63ef46678c918c422eb6067842f19221142276c4c709da033c039806d1dd211447dd8d8707d20fbc6bf8c911d6201b40398bad0c41361e7dd807300da363c037806d092a346a1f1cd8f07c6361a7ddc0cf08a23ac40368bb300e6362c3108d9919220f946c14f7f80322f7c7a3c5910c413ba6263807300da3ba47a38f6b9b16360c1f28d989e8f3ba4781c07300da3c0c6bf83ef1b1d3cfe1ad8d729e0701b41f183e91b0d3ba626384ed1d6210bc27786209d6303648684ea382fe06a2721c26d1aa113be01480190c0217fc1e544ed80e601b46cb8d8d07d23672263c4ed098e01cc0368029003213bc28186351b1a36741f28e431b093a6e2428e5d1e8d234e46985a89cbb121472e4ce9804a00643018601027113be27684ef07ce0fcc03985031f9513be27684ef098e140c6744e5d805200641e58593078d33a60008029003233a472185091dd1390e2428e4299d301cc0378025003203a472e8fbb1f0a3a6c242817f027204d4186816119d23c4a72ec3ed1cba12147e04e5d9f82000401480191c870f2c1e385931e8d33a647583508f7317fc1ea44ed9c8613b22afcd6f07ca3592276c4ed0abe0fb4751455f81b213c475844ed89de3a243e7807300da157c27687b9095e33a46c58fb90f970fcc7e444ed9c86157c06c80731e063f1c27684868abf13bc74487cf0f961ee425784b50abd1f2e27784c71d121f3c72e8073090a0ef43e585731f923c0e2778e8909521f3a72ec0cf089d131e263806d00e6340472f80d91cc20fd472e8e858a0613c2263c06d098e3cfc1f383ed07d63c0c7338e690a063a1279fc06d1a0e3cfc7448ea1097a341279fc06d00de33e424a85031a0913be27a84a51e7e13bc74484bd00da2ecc7424f5f8a3214da7a3c0250032312c09c46b9810e1ae279fcf3f1c863a8c252855e9d470fac7518fd49e7f3a241fa83ed097a157e06c807309e23f1a2adc55f0bd2156a781c029003218042ff83cb17d938ae71583f307ce3e1a715cf7507da3df247ac16911e937366e68ea702ce37626e6c16902c63732276c46309d933f60e38e2a99d33a2425a4c91805200642c7858d07911f5e64884068ed700a476444ef81b201b430d84ef0c691d3e3a7876b03d21f5a673cce719fa338c0b28cfa99cf339c67481671a39339e0b4816319cd3bfe0f4852e91eb027c47a81229d93163c209407f802a001403f4ebf85ce329a75dc58d0a693ad616c83829d6716543104a23870e288a744cea31d113a8638584a50df13a2674483271c86) (ReplayFast.packedGroup 6 0x2f046e8819d17722d72502ca071ba2280248bca05169e2d9c48b8b8f1773116c5dc4bc196d2132622d84c8976b38ac5a84b4d983227d255ac5191569132627184c896970b546704aff93ce30644ef491d923a2d3a27ec1a109f92b3e2fe8dca958312dc30c4ab58c0a155a491c23104660a3a48ec5a51695245e491811f169d24562cf85ab1699242622d8cd4920b047c3f7413b85ae04ea0cec11f123104ee71d841707260e8429a8e3b1cb204ec20b80290c3a11245e0413b84f6111420b80210c3a1eec019813b072639dc12083f908922b3c4828909153e067459f8b53122a2dc457f845b023e12bc23b419d87f2090454f84170066008409d819d121a2cdc0d084db1bbe3ab40b38e36833b0fe41208a9f0122095c20b802901be346c0ce8343206a183c48e419d867a0674172813f19062b02484c2411b322ad41208d1b1cad241648289091682245c5b78b791606047c1d784af08f924265da8343206a249448c89090ae618325dac61d176a0cf2641c32919052b3e22283f904822b3a72cc429051d2b3e7448ace9caf2a7c3078ad6978318846e08e72959f27c47ec89fa95832f044794ab5956a2b0255fc4591cad2ad654f8abe920b24145678ad315822b2455a811f09b60ebc72c4e89953e27b47ec89f69cef095c04884170052187431085e50892241c19e4e738bca0cf2735c445168139862cf862494072a7c50185889cbb12844444e57823e2ee271fc1d50a6d38ee26785e31c5b186c3104e2b9ba22d1270fcb9f153e2edc5c34e13823e31aa706c11f08ed280e2cf8a029c1316943134dd983ca0c1a6e8c56f0c19366654f858b167e24542eb811f06052db62b68b6c9b1714342c54d83823e0c1a6bfc0010eb135860ff853c9a8f2a7c5db8b469a3712ac2568a9f161d33a61d78c2299c307fc1474ccf8ae23712664c2b30ba532e62ff86209923076c15782649907047c0d08e2c8ec7047c0d08e348ebf1d7c54f876293c3278454f89e498ff0d0c1c04c4188ee17641814c2f8b16175c2888339135930a6256883891f3039447c42c7830e0b1a1d3c0e5074d309e6418c7e831f01a40c742118542084260dc0fb0d691f2e2fb833c8e67023439946e1820e1b82276c4ed0f9530662cf8ce0982706247094b138aca2c4a07ec2ab01f9293e0218a4e8d630a7435846ad81da1ab205dc0ff01751bbe02186ee978b158c5fa473d856e304a36ec19b0db91c4e1908bc48ac303d439e43d3810e186c0458c292032309c0448c1b22fa30641e98c2f0bde179c2b040d981b201b403985df0c361c4c2798634987f0bc419d466d855e19b2612c42d04fe1ec63d887d30169302620a841308c60e4c2464b95882a104c1cf84ce8fab153403f47d38042104a3dac4cf0bf20d023d8c0d304be00d420947af854e08e23a4c5130b1515862a685610e291bae3758b95011602243a4858d0b261ec45db87b48e931d243d7858f0faa1f4c0458089176d1d2661287490b2e3022612c089010a2e460f482748e932e443a44c0997221ec25e9c6050c292ece2438bad8bd6184a5cbc5f70ab92e4e075807e962b0bc419e463d84d20bba03fc07f0c792c367c68f990b023d52584c3b1184500960128c411d552866271863a941715c42b58575170123d62d2859f162123ae4468569110d09de1a082770d5123662b185710ade2c523b5cb0f161a2c22399c06d01de0f7238fc0ef14311c6e23184ce8e1f17ec36786e58a4200da368c34106c919ce0ed86728d43074c10f462f85ce176a1fbc54d1c3d00061fb80010c5e0fb41f3806f1d2e01bc03684e5192118be037806d07ee13940008b970c422eb435044ef88b611d21fbc00100e601c471d84990ab6166c31243a780860fda15fc0ed1ac107be0bf80e9007a07ba012c16902c6374200cc20d04690006000801909de0094039806d0bbe0afc3104355884a3fcc5ea83c680030064277800100e601b42ef835480330004012807300da177c00c87cb06ab395c31042bf80e6360a031c22d0a6d006603984ef199e0fcc65c4001804a000403986e51dc20d5476d801900e630fc03685df057d0066039806f1cee04140388ed7007a018c01480191bb20214071870f0da2193c04f8419045a3b441a881c70c8218bc46c83a702463b9c23683c68da301cc6ec80e30da11c3e0398dcc8e17062c8404355800201cc37280250e16373400080250dca01cc385816100de39dc08280711dae0d5431f90ab1416191c85b829501d6033c00c80b104ce0dbc161470b80e601bc73b810500e23b5c1aa864111b21934075803d024611b43858ee707e63bca385c073005200641e384190862027c6ec407782fe01da381c46d096d1bfe0bf80e903dd1b96381817f00de01cc604800100da177c08d86210dfe23ac0bc86e48e07009400080e9007a033c381844f1ce61064385870f1fb51b4601e86d08e1f046c039806f0bfe13bc6048cb917a605e4082816911ea0ebc399470b819e39cc227807308623f6c30085fd19720fc425a8cc88e07009400080e9007a1c0c383c6d10d011c0e27a802501d2069437fc0730002009437f81690e062eb470483f31c191c0e0398bd31f7d1bfe0b1807300da177c61282be8ddf05a4072809e8dc3010c0b381228b07199433b43f782d223ea012c0250002046c2c1806d00e612746c78d6707ee)) (q (ReplayFast.packedGroup 6 0x459c0504929874a046c2464919923225ca48fc58d033924660f48bd9148d235e1a7836c8277235c2c78acf0275239e72c89e28d3717b42ae413b8d36243c473813b0d360fe448c8b3d1fb22d0a48cc3f911323f6459f860c921f16345e0490d8b1e1eea09dc69b0276163c20a46878d0e1b02485c5db05ce28f2479c5110c5e2502264c5ed0aad04ee56788e702761a6c1fc84c916d22f1c5ab413b959e04ec473c69b11cd04ee34d8bc1027523c672c89f891bf16ac31248d587560bfe25584ee827704ec34d83f911e20bfc22d8b9f11aa237a17fc3f905fe260446f846f83d22f6452b42ff968e144476d860f08de176c23982ff184523c6478845b121227dc46ac5110b16176c12088d491e327ac5e389f491d30d8c81948e7888a105209dc69b02761052472c3b108f5237e5b8890916c123760f48c7a91af1a6c20a48d585ca0d02468c5ed0bee155a34dc69b1d5a163c2c685911f7e234446a8b21121e25cc04d8b4503d23b4413a48d591a23ab42c8858f1f7e1a6c46a858d121a164446b81e911e1236e24c8dba91ab234434d8ead0b1e163446a83f9147523562c8858d0b1e235464183f920d625c42cd88e691ab0fe451d896e91a33ab42c8858f1f7e1a6c49589cf11ca026c2c78ea1139d1a6e756858f0b1a16441fc8fbf0d36234448c88e911be247c48548d18b1e16342c888d11266047c7f0811f12d123465968a0113151a6e1fc88d111aa3844756858d0b22163c7df88db0d3623cc1738ddb0605236e46a8eab11a1235675685910b1e3efc46a858f0fe5235634d88d11d5a163c2c68d83023e0fe472c8ae91655234646888d507f2366246acead0b22163c7df869b11aa047c635893a91a33ab42c8858f1f7e1a6c468858d11b6047c55f8c41131d23462c883f911a224a46a38e5911b924a62c785911c6e259a468c58d0b2239644c4469b9d5a16442c78fbf0b1a0fe434d8ed711a1239e2ad86730f6923464ea88e70136107c4ea469b9d5a16442c78fbf1d5a16441fc832b0b1a163c46889310d3624a27edc4dd0c493efe3d887b491e32f644784ba98a7a14dc1e08ba892e325bc71b89709f7b0b7c1be4b3f967e15cc5774fb989562eaa48dce1f0f6a133c2fa85f90d520cf429d82b108560f0412f81751236009c6e04f8d8bee1aa27bfca5d1d12261a7b0c4dd1eab0cf47a0c3430c513c561a791509237029c48d4d8383d2360a76dc3070606176423d85270c193b5e1fc8a9f1da309043da4ead9b96178c267433185c20cc2755c09b1d430fe420f4b1f80b202e251dca01163e07a418082e714753a661739026923f07a41d88e99124a14b42ea850f08ea247c74ec49d0cbd3a6629685d5094611d274bc59b1dd13a260f48bd89cef17b430a4e1187622a7c210826d1611346e1cf8e1092d325a468d898a9ce707947af4b2b965e31045954ae9823e183c18384af03d22ba2735c19d0825396628985ab0b091a6e54f83b120d60a7c2108b09013602640e4869b180d280604d841e8f6328043e987b1123526be4d7825e940300cc2094933926628044eb83b101361082715c2e71c55395e15d82889c7f0c0c2ec847a9c6f16ac8354c418cbe12746204d8b9b1614ea715c1e50601387e23584ce9bbf0fe454f4d99876210726a3c11f1a370ec4670c45908f5332622c8476992711646494c838732104a63ac1ff051130be1738bb988c2176a5d2c5e5068104ee09d842905ae0a2a5afc1a111652d3e8008238969b02442d1848709120e4c0938036952318046e54a0389c618a24f6c4e30c491eb62b7857116311d4e1df8ba4899b00043d6413b9c7604ec05784cd0ea605dc60a8139051e007c15382648ea700cc20b44cd827638ec4f68a03099a02bc12083f90b16175c3a94a038c3a32e450188cb1ba222fa501c61d1522280c3dd8b50940718740578a030f762b840ba8b4f166f067c1b74a0388b6187405783f90f7631d45014a918f762da24f6ce3b04820fe448b89ed15222cdc5cf8b4d1662111459f4b4d84822a7a59bc61d0f760fe459b8a9f16912cde30e83f9153e1eec1fc8909088a2dc2548c91704820fe45488b4d153e2cda5a6c44504820fe454f8b47978e2d4a548c61d0f760fe454f8b6093db38ec09d80af099a0fe44f68a911cd633542ec87529533046c1814a91888a2e7c22d861d0f760fe4501ccd516f127b630e87bb16722da45e3844516ad278616b828e935b28245a689fe923704e40bb44cd8c3a32e426649118a6a0e8420b475f838205d2266c24107f22784266875f153e280c484844513ed1d7e1fc8241099a1d7c12b80af012224244fd81b502e913364f88a9f13d904ee71d813b04820fe45dc8911135a2f0454f8bb7168e246c2668aa0935b09041fc8bc1153e2edc5af4911827626b41fc8911152213244874a9184820fe454c84c915212a660a98b9a922338ec09d89ad1532244459c811f20b12ee661785d3054e2ee2617c2b3177126b671d813b135a2f0620b819d874206724d7c2a71991078e0f18e3e935b09041fc89e1135e2a7c61789ad13da054c47349af935e27c447484cd82a613325dcc265006a105a57fc9dd15fe27925dac4ad095e2c0a5aec5690c152d3e1a78a6a8277245c09d4a0581fe115248bc61d197106761c9853482772b3c09d8e3b04820fe40ce8e1f1a8d067648b8a05176a) (q (ReplayFast.packedGroup 6 0x29c55e845d11cf0bc483d48d58256082c189445d88ba27144fd89df13d60eac20084ef1d3a23c222ec8e70832235422e89e491ab235480889c891cf27747dc89c28f632af40538e37160e1ec44e289d313be27ac1d584a109dd1ec647389d113ae136c3d88e6113b1239e58e89c711aa27942008aff15da239a4e3c9c90802306472c89cb15da271a58ec9dd012e270a583c32315812c1600f803102712c06209802115fb04e40784abd814e38dc55e4aef864e2e9a576c58d0c0a3a6c519cf5f146640e255ed06720f60b9418183010236079429c80f100b605da520cabd0b3e2902573cb6514a22b1c571c59f1dd12976055859316de412a519c0610a320f1c1c882230ab9273e26e88de931317b481c4909867a1f463e680d10326337a3e6c34117ca0cf23e3c3a508e91f162fc846b13f2007c83247b18b1a39dc5ab46c5880239620ebc59313120f0482d81d68a2f24cc26944f9823605ca26fc41309a512ae3d884d088bf116c81a8a0688bb40444e741e7843615720acc58d1ebd04862c6853c802f38dc00b80a7138204844ed89cd13d21b144fa4121802e029c4e0860e802f38dc00b40978756409200bc0a715c6005c5e3815915fa295c5b487c50f8e260459284ab07560b9c23a847d084613e420e85d508ba117c09080970876137c18081e704da18cc2c385b121e1056683b81590a2b23544848b1882b32ccc51f8cd509b60b9c085857d0c49047626d84f8802f029c5718161065628cc52e8b29160e1f443e6906116b62de47f182e707563fb42ed8401084230a40c485170a2a010c08e815918b6005a519c60f095e2ed45198ae715f210047c682e71cb22c141808b010b1a39ca571caef15c62bb46578b3c95c72b8c5a8901116452bbe58e8b4315de2cd45a084010c1e18341f7841c9fc72ca48308b5b1fc62de283dd0670d5227e400f8035078e14e2078c17302ee03c405a5079803e00d41e34ae38c1e12c45718aed20222bca484c401121141de22d916aa0df081429e504b8a6a147428d904a83af419c2c985350a6e0ee40eb904a8157164c01080ab078240aa833c5f70a3a27e2832c13920ad41865ad845b168530a623d8b42938327044e689ff095627a24e0d061185212c44e05061938a12bc4ef4a33948612bc519505d9176223425588a4a0b7033422a46f980021be2719c02320a5078e0f1849f094e22920f1d05b094638ca06dc1e301b6412a82dcb4309522bba7f8d0090ab53d5606a80d706c6414a76bc02d13f138ce2508b0696df033c22a40a79eaa029a5abc9f903c60d024d6c0d51f7d258e289859d0b0d029e80980a6922315742ab821d0b75114e2528826814f114c30e8b27089a18745938593122210dc053845488a7258c76b8b5708a604bc4d687670c1d2d7620a83a281b7036c12f4767894e20ba229c48f091a119c23285f518ba2d5c76b89630a721d9c7f880cf08a51d9e4d685eb093a1d9c71981f516dd1d9e3b38b5d1065415e822833d20ab064c0b94b6f840a168a3b3c2050ece2dba4d6ca0713ea276c20089aca0a70cf419f808f208d4146047833ea09b033406a81c118bd412e82389f8a09312a4441504785ee0be401b504582e605dc07881c0a0872e3c15e8998a083295c51f8a6b206b13647f6502b882e10da645c5ff1915258e4b1901398de1c6c7df84f0a023100466a5005844640e24b1c9631eab0ef448b844c9803144c2d58c010c4d258e7aa900512c6245c8089013203f167c7ed501396d2137475284f91d3a2d8a808cb6709ba237c5b285190a7238ac52a4f5592c6136c27c849d090e17e47aa500f8c3a322a802cb3112c53fa624e848e9daf16344c44bb78952183a5bac2e506012c9e2c687ba92c7258c4534b038bd611fc3094963976e2c0c4b1891713da0ef45938ed716f6100472c8bd316e92ede581891716ae2edc4f6c59f13d93e362cf90051fd12ede50c8b2696af164c4c4c5351f1a14f24b1c91713120e941de9011201e10045ab8bb70c1a0b942ba8301084209b44b1500fa01e2b9a808cb2716ef100420e4b5788022edc120833b06862fa2581c91716ee2d5c5818b7909c6118452c82e70c52176c1a1850d1d4a18945b9859b0c0a1564339833e96072ddc581900f8aea12a430549898c1e262424e85f5091e14e408d8dd8922f163448b500ba01215727dfc0dd033640ca520cee91481335626d8cd50baa162c7df8628a00b2fa47dfc24113153b5e5ac8ad114b63b462718e449d5b164c66d4eab8b260ef466d4a8b82ee2a2c0b94ea185ce31c61828275012631c271bc5ff0b26372a48dc49f1755172615e85c88f6b146429c47b18f6a1ec42c9891a8e1f187401b82f70e1d36661de844c98830e4c2084bc18b4a3f6a58bcb170ade15d45854b17970615cc58b4b6f83ea168a5a3c05701612d161de8b3f8b2614d2488c3bd0b262442596c98316de2cae7448a58964316446e54ae98726104a4f1c2d3046904ee4f1871b02752b362da855b0552174a237c46f13012afe0f48928948f295c1a78acc94773a2452e49e393c61052500d001047d132626489f986820cf4158825e93ef163c6e549e3827627562c78a9093170d0c19f4989890e25ce24e860e92e30b9c494c305125214b24b4c463090e2f544b3c39300be0f2249dc51d03ea14da499c58d1cd524c632d855a8143) (ReplayFast.packedGroup 6 0x183c18b4767944a1f3c3b389b8944b26dc3e78271137227f6251889a93df0edc24649b98c1e1f3e13880db13fe09c406d8317025e0c4c3e78ed71371262e24e81e9060e308c33dc11b0cf509c6598827092ab07a418383010236175c583848c8cf70e94247427181b619ec4c589d3068209044aa851104e207a4617894692ab26644f78a6a84e3274c26083170c02036c2888c7b0b0e09c45ec894684e32bfc13885d905ce170c82089f712a9274e06d883893170c5c06d867b202626045b489f503d2295c288898a8cf719ec4dbc12f136d26e610081f30b4612f424448df83e6080401b467b96620c5a264c36305720ad42ad431781b6005c33d8b7116922e144dc85f905ca17942fb82f709922d8422d8cd5062e2c9a264cb85099e134c26b88df1cc218945c08b870b3627dc64184c8937319ec4c3c0db002e3d845b8467b81b626e44c3867b147627fa4dcc9b901b6207a4dcc9b90cf63d8417285f91362036c5038511125e450c4fa49c58bf224ba33dc67b138a26ee17889ba938b036c4e989fd14d6271452b49fd93a621ec1a7862909b622c24e9c2f11dae0d043e682411f7e13441fc8a9f119926ee35490169373036c45249b78d520c4a4d9ca0713433a24535495594123a2453649419d1228fa325c6970c95242e63d85c704d2277245bc4590a2218ba3d8cc2308e60c1a3d7c97513d207a45ec8a4a8cf7036c45d42eb8b32188206dc2eb01b616c600b88b285d70bac06d88b68afb2c7483544cb864a0c444d9861685d715f406d82eb0f622554288846109c63fb448589d285d7036c2be89410f6218744868955065605841b3851108c2138c50185db0f5e189426582eb05ce16c433d49558a2227ac4bb8a4d03d20b9c2ed898b08b22cd23d8c7b11283036c4db857d0a2226e44aa89771da225024aac0db0afa26dc4aa8511137226840f489bb17b2286451e49a193d63b444d0495581b626dc2be8954930b00c44fc49558c3a24344fe898512aa27b44dd49fd958627b456849b9958626e46178a24937727ac7448a4c936f0bc44db87d1162926de30e890d01b621c44db898592822b8c4c249b781b615f430e890d10e226ec61f824113ba167c4db49bb8c3a24341a18c1f136f296c7688b5892ab296c74489fc92a7127430947c59d12290a3a1c0910e851ebe73089fc8afb17f400b87c50f62372c532892f0b3217e41acd02f1dae0cf44fc835906ae130a06dc01701b622fc00b80db136e13744548cd50c4a15f44aa40db81b6254c4db87ae93170b9c317845712511ebe3d78a8b1fb2262c4aa82410bae2bfc40d47af8a2226ec26e8e610f5e25fc7448a549517294c744897c94cb24bc2fc89f908c61874486899c93df07a4750495381b6254c4db84dd106a271446f8bd313dd271628889bb92aa33524dbc0db12a624bc2fc846308d627e4013801f067a0d5c1ac81391515256e26b862892a71ec406d47af864e0b7c7a0837c8a1b127c64940db802e1f143d780db0a1a22a45a088928a1b2b4c55c90111589036e00b87af01b6254c4ad89c509b6404472284db22a2262c7ec8625068619cc4aa859b0a1a143c19e8a650bda15624aad15122da2554085495b936e26ec808895a937740444dd81e922a20d0c5ba833c936f136c55d851108c218a42ed895586860b9419e495381b61ebc3e28b29136e2adc564895703d21444584895512a5036e06d8afc968710047084b4189b64044722884c81b7136c06d8628967b04bc1884afd95fa1f14594c4dd1c8a211257ecb290f5e21ac59e82f11dae21b40978afc967b127c4e34b298f8a21ba4c5c98b22a12c9e26d8624963b3f5c2c085c8960f0e942964aff83d231c2576c38f04711ebe57685ed0c262bb4178904d05ee17e430e890d002e12dc3a9820d0f5e23a606884548f5f23a4069900115fe0cfc33987ae95ff0ad4155823895fb05cc82280dd032640ca576c9f90682187448687cd04b603441718673003e1aa45a74ae58c3a30dc4fc49b5935a1f323e2c9b5125e118c3e2492f925e133a55ec2f1162a3b5c3e68fbf0326134452ec42d02e928de5ec883e93e315c446e49e78ae2370a4eec5110b0d276626b8e4b11e126d617889b493af01cc06f49b183d20c024b8c56717e925561d6841d18460fe40f4895518b2255a4a9cab1155e26c44a98a1f08c607a44b849c9946e259474489c893a307a440949cb83d22c224e3c3b109dd27164498829101e3a2442049b58d520c9432e49b38236127423b499d803e00c457e48f182e605d402b813883af129443f4017802e075c47844ab8942220a053cb9509a1005e00b80a7095624be4d684f09257045c0a548e78686090461f47b185e20c8c055475989b618a222ec401112d0bfe1018538802f38dc00b41d785e2164c5ab40db86862c52055c6a9061d005e05380ab11ce005a055cabd0c3a1ec422e80ab164e416c52e83b901b6075c4fd89b9125e0bfc4fe41d78f621174055861d164e416c52e83b901b62af405381d7125627944f382ff1369075e3d8845d01561874593905b14ba0ee406d83a5157a075c4f8892d13e626dc17fc59f0b91075e30e8b2705fe2af43ac81d681b7164c06d8bd088bb117455e80a7133a239c4e9499d814e1174447845d133a3ee4572499d88ba1ec455e88f11366136c722899c91e3029c473445d8832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c48342e585d6005c0db82e509520bc41ac44a989d205d42f284331b950bde72e88a085d7005c222801905ee40fc00c82f705d61ebc3a742eb85ee00642be84a309520baa3a7c4a9111622243a788268f6300ac39f474f8ade23722bec4a309522bca237c4a3095221fa17bc46f05ee25f42be895d13362b8c4a3457d92fa24d47448a6d0afa28e2261c4270c410bde00c849d0c3a1eec17b89530bd625aa17bc4c300320bdc40844c38c3a1eec00c849d098625b42fe8976898711bc00c84c31cba127448584c30c3a1eec3e287b113fa12844e144c391e62462237c2f10c0625da139c27311490bde250880c85d72abc57a8ae3146109ce250888c8033006430e801704e6180431082e50b3206dc2258cde85cb187400b86010c4206dc0d7c43302e90066307890904e6180400c82e513ee06bc2fc85ed05ee1224243812d074a184c10683291e121d3c4ab8b4d1f16134c175899903d2281a175c40113ea274c4c041af80320b941398601002e27dc17581af002e142c4d684f285d7118c4fc803509bd06be0d787cc85cb187413986011212006417282eb12fa11bc26187cf130e24d2266ce871f1e12647c144c3936a1c6a237c5f9090e1d4c1db84cd1eaa411a172c01904e618743dd859912da09cc30e87bb0b3218044bb4019802e09cc25989090fa217e400c848d074a20e42618c2312a9006600c87d105ee2424139801709660ca430082e513ee04b4106898318be11ba4c1d125067e19cc4f1825e80331f4417b85f9121209cc00b84b30652180417289f7130a337c0d7836305560ad44c1812d224a00623e8c90904e6005c259832905ca1f4419d867304e6180400b861d0896253449f47d184e6180417289f70fa1261e4c389ed1335261e4d882e713da29b2237c17508de40ca4c1c98302ed0b9613986010c3a0b94175498581a603441b142e584e6005c300861d05ca06bc8564983987a123249aca09126a15f44e6497d936626624bbc0170c3a1f340d782e492db17e44b5c42f090d255e4b581e913b525062258c20927f08f40298236925f159c5c6490984e61ebe17889b689d30d6427444ef86422e9a139c60f04e511de46f830e85cb0d1c0ba427384e611dc27782e48b630ec42d844ef8bca27dc17889090f5e24bc49f85111282116c277862f128d25064c089cb164924fe4d0899889df13bc1d8894085cb09cc23b85e50c3a0b94175492f93b6281c49a8b4313e911be06980b485cb179417285f9002e187423781b70c4224bc4668511177222c2497ca5d09a511be17882e5125e24fc237851116d229ac7688ae088df2ee4237493f85e20be42fc8017099e141c478492f937a281c5048ae31349130e0f4881e88ef130c00b861d0f76166423b82f105f223c400b85ed035e42b4309490b8bda184a484c2f105f217e458084d28e7f006c09c8c5c89871cfc178891908b2130a39fc5e5002e27dc17882e512121cfc49f892f121524fe22d85110bb524be45b8844921727cc66789c2921317944fb82f1102223ce415890913e223ca484ce89146123ce7448a488e7f18743dd85ed0bf2133c269842d0e7e05d22bec5710b3e242a261c475075e2722139c273098615f464988968afb09cc26188a489d326744fc44c3802e18743dd8599121211de0db8aee84e711dc1ac84e915c227f45b4857d2086266400b89f90682096c12084c3035e05d4049827289d3005c22284e88afb163c00b857d004e27e2274c4e913fa1f3e5b58a4717d113a600b833d0682090415884c309d2377c268457d9c760cf41a0903109d2303a2a7c32306fd11de4fe835908ed132e2b883d70a1e153a23bc61d121a1eec3e284770c0a132c2be8a5316ce3c0c5b1457d98022b9a265cacb1592255c1388ac688ef18743dd87c5121a23cc23b897d14a62d9c1a78c1e88ef187448687bb0f8a23cc3e7847709963a24774859f12fd132e49f8a5503d2167c2be447788ee267c22c84ca88ef187448688f308b21874486847702362fbc57189f291e72b2c56489570b3e242c2b88ab08f9f18743dd890d0f9d130e76b801713f240c426147cf8f8a2cec5208b388f8b261400b8abd0f9a06bc47845b1875e2baa223c3af0ace370a18bc32106fd09c62b1859d1215036e22380de802f09c42d8827101b6005c18b8b85094e005c06d8271062e183c5c244db85ce26e430743179662005c13880db062e1f142fc892f16c2136c8088b2f13aa39845c347c584e2261a3b3cbff06d909c64c5827105e21d9c4fd8b2b13051d9e4c582710bf21f143b3849d090e0e943e789d310291d9e30787668f9f09c4178898b105d1f164ef87cf131627143e2896d12ee116c47947c58f621f124efc511131609c417882e513be27148a189ea9317036c4c589e5094e23324f2c60f13c925564aa899893cb280c4c580db1332279413885f912a9280e4c5827105e2036c3078a0693cb262c13882f1062e1f3c2568919923227924e2c9c504e1274e0f48c229373127454c848893172cc43b3c0db0ece1444138898b128e2714617898093171d9c18b851104e20b942fc8abe8ecf09c417889d284e31d9c138898b002e2cb24c5c271102a280c3b389b91316183a512c5f508ca402a372c51f0dc9280e13880db1efe1d9a4fecbaf14051ec60f487b093731f3c18b827113f9079e29081e68f9f) (ReplayFast.packedGroup 6 0x28e601d807893cb03946938e71007605fc4f281a8872b28e4244849d0c1e0e5251dc0d108a128e60cf80e5039a05a40b2809306ce13d42338cfb007601e432286831d4606a4636817b02910e560b48165033e2234259850b091228841ca90091c46383c24a8e2693cf230c46789e7119928c604d881e943b007450e4a21833241d2164c1c904d20b221edcdad1b4e0f6c6d549c5820a271250ec0330791284e01a8033142527160bf8169008627140d44a1385f61b3a506c4dd105d282683a814b01a227fe00e90008af30e64109400f8a8a388434a868f0af1003600683d9001e0054329468793fe134c57485388b671a1c2d94a07864a080c501c989061d27fe2fa8ddd09a527f630d87ba93f703dc0de49e197d20d0c4f049f78b46121a4facbd3064e195c11b49f38a9a15147c349f1852a2e4a051c38b087201ac0458185080a46040a891090c9a101c8b481530145154e01e810702c603a40ad855300f127ae083817d02b5198e01e866293d303ec281844e8d7f11040e386be866b0ba419a49e5a22a01e24f1c59105b2174a4f0c2bb06f927360578a129397163483749c18b262eea399c19b0e6526c60728a4e821b092c08646bf8a9a1afc1fb49438d22191410c800504a5243e22284128f630b5c0fd823e8ee7017c81081348e9f07fc7af45318a06184a1e3c05f078d0f0628c8c8486b3016c02f817084ab03742dd40bb8bfe163405d8203139902ee2c68029017602bc0ff89e0817700a422280290782163449d80bb077a25dc29e853503ca17d42468127022e1dcc01b4117811a024421b40bb8df212fc01489e301760f042c6893b022e3a6c29a85f50a36098c109835903c6133401b8e1f09e203740cc85bf06520d747bc8f911ea63e0c7b683e51d8a0cbc12a8a870b563e4a266c09109a50d662c68029022e14d428d89e3097e02ec815838f03c60d62256c4ed1ed50d66275832906ba3de47c88f6d1ad63e3c1f9874e822f00a405d83c10b1a24ec08b85190a620ca41ac80d305a628021acc329043e26c41708236822f045c014858d12760f0405d83b906b211ac21284d2858f3f547e383ed1b2d045e2c6853703ca278c25689e30b1a24ec131853700520f0405d83b906b2040c25f8161022e14fc275832906ba3b147a98f8f1eda250c33b91211d623cac1108225121e3d946b58f8b00ca03ac16341178b1a24ec01483c101760ee41ac84bf0bfe045c01483b9042613ac05d84bf0652133208bc117022a1ec212ac32906ba087c7628f531eda3a1c12a8f2a895b270482e912709591ec61948607194617ea1acc0371396023406680d506b10b1e21d82c6878316341e0906e817716342ff8bc9205a188429a8431084a0ef40ba800b0f6202ea4f1c0290bfe27da4efc0d501ae0d8c71940298b1a17fc01481ff139b2f8429b40ef81de02d24bbc51b077614d248fc1b7174d242629e85370a360f1a014c58d0bfe00a44e689db1212247c2e985b5089625dc49990010c4205d46848080923f16344848f5f03ca00a474d83bb13b624ec48f89df0ee61eba4efc0cd089d247e4848e9b005212144ed80f0921327342c685ff1212188448f8bf293b716341e1906e939b00a42c689cd1d363d7c1dd82210b9e3fc2258c70d09621bea4e9d08b001527362c685ff139a08bc1168cbe939b0b4c17082df0052163429e85370786147410f89b18652400411d40298b1a00a436d4553a132190222fc0d509e100a622f858d00521b642e98917126640845df85ff139607344c1835d0652002c11e823f03a60adc29882fb0b7e154c2fd4983836e05e2014c2e1187a0b4c22f9021130608141e3802f0052272c0da817092f30d2441d445f8b1a2efc48b89cd12f207942988bdd03c623cc4d8845e92f317fc2c689d30a6e17bc2fb85e912f20154194823e93a7113c0d980f502e9273681089170bfe260c10281f5045e088411683c705f602041c886cf0c0e173c2ad498385be0b4c2c685ff1ebe14dc2f785f70bd214744bc821f00aa273222fc60f1306117a4e6c329047525ae823896a8ee735fc0008bd90ee51f461e187d092d725ac01b49cb80be04e24e4c19302e1271682f81228b5316b42d4840a9387105400549bd8776119424649b9811e0d024dbc58d0a6d26d66138f491bda09bc77d49538122254a4d9c19b067926c62c68bbf12661352469c5ad0016234c2d049ad81a2113a4d2ce1b0ba5268603085348b5341c4165826b0b5126760ea8262933309245cd4953872600da256c4ad150a12bc54644ad895a254a469d06311a509462c0825093172fcc0054987873e10424c1c301224e0b9c50e498189c613745ad497d81a213ca4bbc44517bd25b61a4836e89bf11ac26f496b824e415a46ec11311b9241e1a48a0c8e9f241c1a4874e92af0d24174833292ab129c824495389622a0249ac3491875246629b85f70a3614741898125824a00da485c2f305ea00da3e8c3bb0fa11b6602d86d8921318842e9903b0015241e26e8ab291e7134c27547d1825e1f4246eca7f06a628b23e8ccd906260bcc01b47cf955616ac55447c5825e0c523d7c5a3006e049c244445f93b627fc4f4845f13e91d3e2718a828afb138c41644e989ba138c45341d7893e075a254ca7306a62882089c34f06922872088c111022617ea1acc1c102e10d5e0cd836285d7)) (q (ReplayFast.packedGroup 6 0x35c2dd41518bee1b4209fc45f158e054404a824301ae035400d802d09920d9463987c917a604fc10684991a79117e04a80d701aa024404784d30bf21b420a8c53f04860244046802f003605446248ce51a2a2b1c2608c6f08be0f2c689445f871610e41f2841b0fae0f62202c16503490546624853f04860244046802f0036342c6728d191a2a131421f81890716054420386c90d9643ac62d83d91c2a12441f28cf91a2e344c0aec485079505460488d15011a3394017801b02a10256121806b01220234041802f0036023c3918c490a62117c53e86b91a1633946868d191a2a131421f838b012a101c0a8c41908360f246894095853a131419786cd0d96054434f8c5b080a304c0ae809500221ac235cc605192a3124298853f011a00ac047849919ee34a46ab832f053a1ae435e91092132301c6088d3d02c2059c8038d068d7302446c9838b087234a40468cf700d60354066802f00360f6424a83e5058e36141e483cb0832139424284551a0e2b2402181c10d7234ca298c45f1a2212646bc445f8c0a14c422f4ac9a0a2175a561c34f1ac51f868288afb19590cde047833f066d1f260478bd08e9b1d343f082490f291ede6768d3704de3542121c7b70f92090c56184cd158f03542794ac5865e35ca561c0d701aa023c2fc86d11a4a023c6aa8d7306762b0a121cd250122090a561c32f0f2d1f2630290390c0a023c6aa808d17a60c943e482270446356c1438d3b04d21ba23e4c53f1a4a023c6aa80d701aa006c0168d490aba072c75885f70d1a44243e48d3b041a099c1a086b11e7d1f260478d55039634940468cf301ae03541368feb0d620cac79f47b795861c5a1e6c02f00361edc1e6840118de1f22121c4d104861f22561c0d7005a16fc10f8abd9b2215146a44abb811e35540488d891b2216043f18ab50fb52ae62c98ba885f700d401982fa956f16443dd4141877a05044e04ab388d2134a0fbc51d03ee2702558c1fb05112abe2cf8a82953303dc0294a8d9042210c08f87ea8baf31cc65643018bae0c02545c1b70a152a2607a843115112a1e28785288adf222c2b78884950b20e40f488c295070d4c3134a7986423ef2539c32715f529961a28fdd06da090472b4a5d814a0a3a3dec01f0f790d46075835094b707a48934a57875a370a52ac1ff0b2a14da529c3bd090d234e30f828911a5293e14f829b05263c82470c8e106a129363008e2c81df013c0774a4b80b22f7a524c98b0726002a523c05f090d1d3e2ca874e9483164c29e4a29811e0acc53849879ed2151c79147ed8542085a3eaca7906a628a23b6c4410fa91c1e07180788d4f0acc132466d875a14a2315c0ff0a151396259861287ff0e547a18fc30a9a3f4a1cac3951e7a150c7a243958a8e15147e24219843236d218bcdb91c4e059471a42199c62059471141ab9c7236f40b28e28834f05a40b38eae827f1f643a881e90ed9040e15c85ba813b069c34186a6808b0e540818485027e03940e6836709ea18040d586810cfe19f4861864d0c661c1c3df8987062e011404e40c5806204ca04ec4850c02372c08d809d18961fb43f482e90609027631684e5092a177a022cdcb008a027c20c809d02020b7c228409d808a027413380c5010a290410c83ff1a3e35746ad866d02120e2c3158d40862f18cc0cf83170205290673e8d0f07d639ea51fc3bb0b310c5e242850b0c02187c18b83810336120c26984f2938b00ec04e4987833e244e04981748e0f04fc0cf809302ea1fc2319c42515d108660228218872b067c081848507290ffe02280c51c8602721cad1890a15090e6c684c51b11040e07281cd027e090c021846d09ea0d9c4e2839503561a0433281230dc2040c0a58d0a872b13d41b380e50486010c09f87070355090e09f809313061fc43df819f01ca07340498983027e02141b384f5072a05f40d386810cfe19f484c864d1482340401d809f013a090c285871b1cbe12742598ff31226396a121c267083201940be8503147e12245ea8e17130e30440848e5b0fee0cac1ff83fb0c66190c0e28243052209747234a4186ce039409f84f5039a0e540be81a70cfe42645238e190212056c2608ff31482140c6c38d04948f0d9c072813f09ea07341ca817d034e19fc84c8a3f0e363fcc520815b0206052a520ca4107da341c2628d02948339a42628e64947f140c0cc848908ce0522489c4c50c1e244a1cac7bf148d04fe51f813f072a1efc0b28169148128fe1ca81cd02ca05a467d48e1a3a20b0a1cac485027e03940e68165147e0d9c27a9183149205fc0d4868121861efc47083951a4929267388d0b07ea39d2523ccfb1483388c1f68e28947f067c30081cd02ca102418b838094730f240198132872b0e541f583e91a550e5669383ed1d9d0c5e310842f147904fe0cf813f062e0e542428a38947b2534080845094730d0c4adc19f12b6142a4f2c3230c3104fe51f819f072a12142858483027e0e040cd842f09ae13cc4f2896909a504fe27a80e5039a0e5402f8485027e067c285816502c2290451c8a3d0c89290e2a3807e947b0d9c34181a90302290c1ba8a3c948746247364a41a02a342a09fc395090a07341b384f5027d27962c684510c52040463f413f82fe04fc0b280e513ca06a434090c3147212543df8d24947f05940e686010812188251ed0151cdd) (q (ReplayFast.packedGroup 6 0x1e7c0f48c6686e30d8c1a182250576067c1b886f687fb02340478920827f006c016813e844b00a4017801b005a0ff4112820c87fb0d8c01780230c120ca41fe445b88b61d5c4b6875488b70c0c174830703d21e2a1ffc75b20b21e121fec01b019a28021b1c029005e033400d802d18e6083416f85d720a20ddc50040298bfe16340148c731b9632b2014c0d5019a06ec222802f00461824014402f81ae035401786030f92090c19b83630b1a0d844c5862086c7035406682430376317409780230e2215cc3d3824d0486035406681c10376317408d8337088a1c24380845b11c90cde011871d0aea1bea126c0d5019a09340dd809109a617e44dc80d701aa0d9419b424d804609340db8c9909ae31bc1b18e450ded0d8e5cf8774849b03540158c6f019a0704121873e83d731bc046802b003605560ba813482a31f24656413f85ae0832011c023005e402204cc59105ae174a011c1eb027e1f2406b80d5005a087c121835b00461e5c3c0878f064a05544c34023827e090c0f5802300ea05443d180990f39090e3e48cc482a307ac09f802300ea0d9c12687230133035c06a87c906b600b410f8091011e0c9411d836303f6054481c824309e616fc1ff80991e6e13140848744849b035c06a813f0f920d9c1ad81eb005a087c01180750fbe1de41928345047609340fd874704921f6a0f5c13f03d60f361928c9486c705541a98770849b0234047836283d714fc09f87c90046023404787970efe07ac2ad88d1049a32b43a886b90f460d143f1824906c737b401d80e30122023c7ac8a7b1ead0936046808f03f604f4113828683d7008c09f877f0f921e5c29f82fd01ae0354048808d011e166c1b18267198207ec66187a306b60a1c14687d9068a0b5c2cb87e50fc615c41e681eb049a27721e6c7d9012202347028de3079a149c70041eb81c600ec38386410c6e07ac7868a7b1e1d0d8e3bf879719561d42125c03b0af61c1c3478648844b02340478c52827f008c09f872282ab0d241a7876e82a33b1c2a38eb8827f04fc62f815102aa184c302802f0036277c37b86f50e2e24d438c415581aa42b209fc15101aa03340dd813e82a3035c06a808f0c2a054419b413f803600ac099808d0dce08641f686fa82131e2412487c0814709243c484010f09026604c85450a863c6204ccf630a8e3c6a04ac5471b21008e04a80d70046028c04c822f045205640aa40998a32295409f822501ae0334171810902b2088404c42258a32035c06a808f20a21b442f682df122104fe28c813f14aa32b20aac5bb0ab504fe28c80d701aa0d6c52a810981ae03341718159045a117c3bf8ac30f45028e11281090d72025401180a301ae16fc0aa813f1575042604a85ff019a035c11280230212403c1714109812a008c11280a3011e32b40848340844b02542ca80230146035c06a808d011e2d2c52a82d70bee0d041ad81550d621e72051c08d011e028c2ca8b4b14aa08cc2fb85e90682092a051c22f0466035c06680a305c6163429b85f70bd20894125d03901ae03541ad802d043e1dfc3d187970fbe0d144c3422581ae035404783630675028e04787e105be32b41a1834113121f7c70487e48047035c06a808f00460d0c05182250da217b430a87e318761f7a112c0d701aa0d8a10ccdcd043104260aa85ed0c2a1f7a051c023012a17fc06b80d5011e146429886b90da217b480789108133035c06a808f0d3e1b42041c7b7010633ac1348cee810709ac1368d3880470254048808d0106023c34d80230d921b8c3bf87e30f4641446248797044a0d146918d5319e235d46ac8d110496092412680e708720e2c0c2810901460ff431c840118b602640ad46c9812a008c34d86c908be05543ce46c9812a008c06b845f0b7e0554358858d0ba5055606b85bf005a087c0aa8abc8d63035c2df87dd0ef21f6c2cf834f1af9117e06b8ab5021616342dd413f827e05543ed4225811e35545628d2482ab151c22f410b8a3218142ae90051ebd008e01186b10d923124048808f06921b2c36682ed140e1f2c11882251c5640e40aa87650c0a090c124875d0ec23af4289810a8f97023404789b48d9b0234047877d049237b47a4826f1df608c47a746cb8a621ba2364d0510de91ac6828869b0f021a6c3cf877105da14c465087408d370234047905118ee32b2011c7e30efe035c011802f0036023c01683370f4614c43a8869b043e08940ac87e520a60af43cb834504923d2234dc5310ea20cdc3d187e30efe1ac43ef869b1f761e5a358c7a3011e1ac41a2833f0f2d14c6046808f18ed0cde19b87e0812b14c404a46b1811a023c4c382310d611ae606b80d5195a0d6a358c287136a1d4234fc5ed172d1a6e047833b0f961a6a298c0cd003640021cacda70a4e36ca121c0910bd6134a04ac0950486035c06a839508be151c3ef87db0a62414430a83628a63035c06a8365027d132606b85be88bf035c2df80d7005a087c0488d4b011e117c6a785430fb50e562f680d7005a087c06a808f0da20cec09f877d0fb61e4c2a383531a8904fe62480d7005a087c04785bf027e0e5422f85470ef20d4c3c7445f9a7e16046a743959aa616046be413f81ae00b410f80911aea34546a5839506361de204ac0d701aa023c04a813f02a317b4368413f812a035c06a808f027e05442ab413f827e) (ReplayFast.packedGroup 6 0x8ac0138db1052e338c3498647216e06546dd90c300ca088c6d3868f029e42ac03386531b7e36941a282c3093209a46da866f1b55009e0cb86c11b4236d40338dbf004e1cf21a2c17b0322064c22d8da11b4630346d8834b068a021c0af84e121e11b060cb819b11b63682347c63f0d1e1a4e6de857701d628ac8e48db307da1efc6da467980fa0fcc1f68db31ff636d222dc19108b515460cb845b8cf236820cac19b032a116a033c067032615446d2468f8196338a033c0cb0962019a22dc6531b49019e6718db1054a194c6d281951b4636ec2218067007e369c110845b01d636b2033c1951b76110c152806702f6413c0758577844e36b22a8c0cb033636ec2218da302f6338c07485770aa236f2329c2270ca519e633c8da28ca703746d6864999c636c41b4829701d20dc46d388e104ce09a46f58daa844f089c6d7445b810e05ec22d91bc8aef12642bb8db48aa30374671829f054a0a646d58db11b5a076c0cb819b1b4236ec110821f093236d42a887bf1b6614e41ca83f3110915de04391bd008211ee3df8db287bb01941518545031b194c32180050319072e039802301be303c14882b5055636ac6d48dad03960f7412980eb0d2a1a4c47b858108f636da013c1db1b56074c6d3802d004e15dc2aa86d10c9236d22bbc035042636d424c84951b7636e40cd8e848a0b0a4403880230a0a14fc32b821f1b5600c41498dad2272368424c8101120236ea282c0c114f6116e01f86c8801f003c065c22b1b5d003e00786e91b69003e0658db90a0a36ec32c8db3001e36a46de802300da151c1f28387087e0f64360906d1d6236ac159845b1b420644538445b819636e428288da819736f43748db5004603dc03680cb01ba125422d40cb94ea032c6d084931b75003e0e68dbd1b5236fc6d986fb0aee36e41f7845f001d15de6df86fb1b7a36a42a28a991b4e0e5471086950d1e14242bb860909791bee6de85c30c71003e6d38395001d1bde1f986ed84260e446d946e9a0061b8e010900887bb008c2a283dd1b7d1b4636880fb19c51b460e481e50aaa36d46de853f01c200fc1f6807914f619046db81010c6e36b413481ed0c660e52366c3750db91b2e8e48ce28d9336bc1118da683a30a5414d8dad03a236aa35cc39d20111ac683491c88d5f1b3c6054505977a03dc28289e908aa243425e469b8a8e36f2324c90111b50dee1bd8dae8c7336b42ecc2331b5d0b1613482c48af702247ff45698c6636ca298c901099b008c6de44b1810e368a23dc0730a8a303c6d581cb1d621e8484d82690c7e369c64184251b6628ac671845f846236ba22dd0751b410ffe0ca850709e10f063578da086e705246d04371844636ba1b1c17b20e902761b4818101390d6e2c78cde866f164416b8ab086330c64513835314ed0c661a7834914290c5e3ea834f0692285a181c6a1047d0bf640887e7023e2012126c979107908961f6824a83830eb4601416b8a4e2bc20aac34f120d04fe07c80a380aa4002017c01f006a0f2a014c2df047d00960978c5c8047008c0468029044a009401780a3027e05543ae87690eca07ac2b481710ec21c9c28c8c5114aa092439d415581460094014802302aa07ac3e185750f51055601780a304060c4c2fc84cd0e1104fe0518029027e1f243c48c5f04861cac1818780814704fc051802500461f243ca85750f05028e09f8029011a05540b8802f1986090c05187370e4a1cb47dd87288147035c0aa824301aa0cac01780291986008c012824d0ad205ac1e0835b0b26130462881c1188a1bdc05183450ef905ae04681710e6a1f6c63c874682ab0094014808d02d605540ba873882ab05ac112802900460234015801b0aea055404682fd02ea1c9a17ec12f0e5d05ae08d802f0056006c0b08153026604d4661811702d61c0404d86e8822f164c08b402f804a00ba126c08d02e21ce43a68c50804b00a462f8025027f08943764025805200940f587c9048604fc17e824c860700a43e4824305fb1bd40f580d701aa0d6c62283450de109360128c6f0e622e7c011413f84861cb462887c90f020bf409f82490f3d04fe2778740804b009409f824d0f920bf437487010e221c2438c8c610de90bf6046808f0b22313a126c025044a00a4015801b049904fe0128225005200ac00d813f049b04cc126413f804a330c38486e70dd21f2409f8c8d0de904fe3e4870101220234047809b1be2371c20081530f25028e3e480a3027d09363ae87270eb61d9420081c0804b089437686fb0046111425880290c1215b42b987110b1e1114046802b0036045c09a84bf004a093439a4025804a0c5a126c20302b1089619b82fd0052008c015801b044a31bc126816102660704181858f022e1c442b986fa86071c2438084010e310706048808d0632070475481691b9d09360148c5f0dcd089617e801b005604e41128029011a05c438280230e220c0c1738edb0ee90896014833705fa006c0158139011a05c4382858d06061764173830703ca14f41d2847b0ee90706048808d0632389208bc3bd022d00a60148336827f1004407402f8e3a3204011402981aa033401481c1037a31cc6568c73002d00a60178363044a111406a80cd037600a409f83fd057609340cf801b011e03c408d8371067e0ffc1b9845b0e750dce048808f06e61e643cd87410f02)))) (q (q (ReplayFast.packedGroup 6 0x146df8dab1b6a36f432b85050a7e36dc5118568802b000400180cf0329001600082931b560a646df82950cde36a2000c00301fe00140008db7002a196c6da4001838a3684007843d0876000200ac1c51b42000c0078441087e03fc000cdbf000236ea006c2f10625001603780051b5212c40338dad000603840078ce300ca413c01c8041007e00546d94005838a368400184b1001a0012037c003038a3684006c17f0019001600180e1001e338c032864321e2413c31f9121000a472412983d70a7e063a033c101000500566d381d30006034c06780cd001e338c0cb821f0a7e00dc4a983911b6e36d42a08dbc801b03fc6d2400380e201bc6da8073000600546d48295001e338c0338065001a01fc6de802301be0acc6d58089017e43c42bd90c30a7e28ac37640bf80fe01bc6da8073001a36f401180df057206a46d8407f802a00340018dbf00fe36c46d48295001e338c0338197029202fa03fc06f1b6a01c400781cb19c501c60378db500e236fc21e82c280e301c46dd8003002a36a414a8067001e338c0e280bf1b6201bc6da80730a6101c600180151b520a54033800f19c6071405f8db100de36d4039800d088610ec6df8db7057242ea037c197001a01c4063814900dd01c60078ce30006019c00a8da9052a1a6c03f8dbc80df000c00a8da9052a003c67180671b4201bc29f80711b7e36f403f843f1b76000424a8db902ee0852038c00f19c6000c00a8da91b420a54033800d0eda0fac24c8db91d0a36ea037c003002a36a414a800f19c6019c032806f1b7e15342208715031901be6d08003002a36a40078ce300ce00346de854707da1c544f886b31b7600040378dab0d623ac2037c7ab1451005603782af1b560adc6df800300ce003c6718dbd0b860dc46d386df002a16043528db7218618cc5158db280df01c46de800d0046037a00ac2930589000e0018dac800f109422840039b7a07440018023001a15142a38dbf1b6a0ab44eb4003801e338c001806f00e201cc6d080071b5236d41f680cb0eee0c6c6d88daf045a369c01f80790c7e00540868dbe819736bc00180cb00e601c42ad8db500de3684086c6cd11b5032e0078ce300e236a403780071b620a8405f40038196008c0078ce3001a04340c58da90ab631a406f8dab00063ac484d863f02bd062e011800d154904360e880cb1b7e008c0078ce3001a0a8c63480df1b56000c758909b0c7e04346da844100fd04360078ce30dee003c365407f87da01fa065c02304a101b614c90f0801f18e422f8dbd021a36fc011806d01f6003406f8da7019636f42e1829100ce003c6d28545038e094c3d0912104d21a946d586ad056236c2086cdbd004601b407d800d01be019c15d800f1b4a065c15b82b3057236a46d58db106d2117c6d383db0592043418d837281870e6c2464015a136423c1fb8015180902fe6d0818b0781001e6d0802300ce36b4006807500061a8c6da80e91b4a0384003895911b5001e0338dad01d20dec6d2400399c6019c6d680c3055a0aa41538dbf1b5236ac2a28eb1000636d41f680068007338c0e28da100ce36b41548da9055636c418d82ad1b7e15141538dab1d62426c31f8691201a02fc0a2800300fa0fcc23d41a983160d8c6d040019b4a338c0d480011b5a36bc10880c3018e01c48408da883531334006822b0535000606180c7001a01c46d483a9000236c48e486dd0c8a0d9c34181a909ea13c214dcda519c636b414f8da905de338c14d864885df3694671829f1b52003414d84f1001a140c56c8db90f0e155424a8db4853f0a6c06180c7019200341d48db10dba0d9c27884f515b206a43c386830a7e250a14dc2b7057236a41d48db084a30034115c2ad197908463668db083db0aa410f4197838a36840f681971b69032e0658da883db00cc80441d1844e36a20e5c00d039636f20e2c00d20e9065e00684991b76125427885031b71065600681d081a303a403c40078d2a426c361863f07b2001c03e4027853e0942006c0271b5a00342ec8ce2804f03440138da9052a36f40068ce301ba07348008053072a007c01080391b4e071c0ca82530d1a18dc0f6826704d2097c6d541958a7e151c7fb8db4831f0f7c6da400d9b7a009c6d4800d01d236940c881931b42368c6d8831b08b60844338900d000a41b432286790a7e1fb2034c5cf08a900360ca80271b5205ec0348db50a8e0fb400682a10d8236c2034c65b1b6e022c0138da9038a36ec0ca817b07ba36fc034815fa36211ea034c08b004e36a4034817b01a218fc32290c32156053c61a8683031e0a6c14a8db11b5a064c0cb85510b9e36946d08da308aa303426284f502be3f740d44217987209920cac0d1018607146dd843f087636d46db8399032a0fcc6d98425135a243c2284195818607146dd843f1b6a065431f91c8838b009c6d4817b0332066c6d090811b61065684d814f0192009c6d481950a7e3ac412982171b560714008822b1b420c6c6d8819b1b7610ec161c65b1b6d08ae0bd80dd0332368c6dd843b1b6e0e6413284170656252a0cac0c3004e36a40bd822b1b6206546dd819921023682115c19b1b76065621d85791b6d009e2bb802700cf03b40758da5001e338a013c0dd1b5e08ac1118ce31b4e1a4c32390b7004e36c40338da10322369431e82ef1b56099c6f540679b5e) (ReplayFast.packedGroup 6 0xbc4190813c8d830d4c3ac45d780e622320d4cbc90b1e1b1a039c83f00e606a442a876b0ad222020d4c1a90fe101ce41f860f0d820bb41a98072894f256c1b741a98352183c253888283531da43aa85d7036e183c24e8a8b08960b7c8ac870503522f2222fc4e308bd1676012859c8ed320fc3aa81550ee20d74442860f093a1da41948c9b0782209c744880c8ed304bc01287688ee309cc307476f815e05d23b6c24913b91dae1a9862909ae1c6a2b7c56f0c191da62ce848886f706dc3d9837b151505560aa8a1f02aa0d4c53747659872098a3b0ca1d0c911d76493896108c6136a3adc3c1002d1d5e1d2811b1fd11d5644588851ba2223208cc119032a00da3a8c05b05051d360db81728e8f06dc09781728e8b25a462c4743897a123a3a0ca130791086e2d1821b20151be611d86f9046d04fe11d813f046d1be607c900086270bec35c41af832606bc51d429b85360c4a37bc6f70fe103ce07980b68c931be432446398df218e2150c6f90541116e37c845a8b3b1be42ce41f18df207c21eec6f907b9141637c850486f71be41bd43f78df20fda198c6f90661084637c821084a71be412946e58df21b9239fc6f921751abe37c86ae80cf1be4033473b8df22e8a39cc6f914511cde37c89188e6b1be44b547318df2254a175c6f905d51cbe37c87ae8e5b1be4485472b8df21f4206dc6f901b51ca637c89408e4f1be446f47258df2411a38cc6f920a51c3e37c870e8e2b1be46e047118df231a2383c6f9181d03f637c80fc859f1be416741b58df206d2382c6f912011c0637c890281bf1be406f40378df200da2d1c6f90b451bee7a380188def047c41346ed876221f2374c36305c91b7e12485868dbb046c5e546d18b1e312a366c5fd1fc91b2e16a869c8d870c8416a81fb0d851b263018fe4851b165c057828c8d8732dc11f9125070516c657b85b1161d11de37c84768d83128c54041258df204ac0924387870e0eca356c6ad06211ace2c789968d4b04bc35246b1825e2e84356c5f909111a9e097848c8abf1394259855e8d4b2e842fc848c8d473edc79d85471f4d191e3238e928d3b02bc2cb828e8d3704bc34ac48d0bf20c42349c59118951a463238e90808f164c023468f9f6e3eac2c08f5c8cf319e47ca468d89323a7a33ccf8709323a2a338cb17170a1eb45c7466f9bfe05a4771466d9432257a331c09b0001194e2c98f5e86c303543e483608c93168c24644238762108a323c6470932124c7d046479f4612547d6463d80d6110487643b588e6012c1da46398c3617ec2358469006d0a862fa82a08c6f3e644f98f2e8c57200408f88368bc3040422a45d992aa22322d4c321123d16762fc846508ce237c5d0457b8922124c74745798826063c604457794a617d44e0449b894a118426c849a834f069c6f081631ba515a60a991488ab307fc16b812115120a3a206c11b20b100ae015813283fb156420641f183e207f401b455986920d4c4764555914a200c08f883885430464372429d85420a7478b4553917221e40d088008aa3058c4b6433586920cd22a0c5ed0bca17cc2fc82168a6317dc2f685f30bf230e464886a70ab110160be84048a0b03fc03344e182fa154a207c40f1565133630e88d285cb148c17240198a4600620e5c5e1039501a60808068801f040400744b1a12a16a2255c03b0e0d0b2e0b189ea8213179c2f785b70aba186c80c8103001503660c980ff0c360ae43a180d900ce008c66b8c2d1ff23374262861d2116325c046861f14520a2c1658109190d11ee76487ba84e711bc13940c38722030a22fc4dd15f10c0e181823c88b7017481b440581ca101221ec26b13890fde02e8037182a08341dd89f6839717a42fb85ef03950f7609681270dc90f6e2b28b10878316444cb43a986c6005a0d9c2dd03660e0a1cac6051ebe088c717436b8d3a0dac244437b97ee2ec21b9c4f9188d0dc630285191ebe401480543698b4a17121b1c5971b950d6e2ff8eb2868b12cc5f5432f8ace143c336431b877a3a6a184c3a51d350276076809c860b165416a8c7485df18ac22842c98562195c19d42c5858a2e342d58b8e858b167c2d28b8a8193169406441d783ae12ac44d42c38a121b1a0aec05f02b904e602f8485204204e2159cf17065e3c8a158c2b5043d0abe18785ed0c2d0a9e2598618813b0274356429f85ba0e0a14dc01f006204d2129c031006a41e455c83ca84a31ff444f811f106509360838662845710ec60b422782ea015c0b942158b222932108cba3041201fa103c057016507464c4831083970e7410941c58c0640e418485fa8007000c50581c50ae615b45bf41c594162e1c2918a0b125d06a62c8835a832f14e42fb8312832b0efc246418f80660084099418d8852105200ac0151bf2379c1348df2831713745aa415f89ba2d62086c24907ae3d42067c2d906f9032e2c8859708a103262b185c4818f0ba40f4899904922e440b38304817f16742b585c480ff165429d4073863e124c3144071833613c2037c20702620c4a036c6d3086d019e15c8c30807f03b40364039849a0d3c1a98852802b00547a6826d1e0d0056137826b1e01003e15685cf05c5001621487d317bd000e3b58b1311b22c6a000c001002a36a40018db1052e15da001c0151b52089c00a8da9001e338c00080c9000603846d682990526)) (q (ReplayFast.packedGroup 6 0x1c6c1ef810d821a22e443286c1115d111e2fb851f0a420d4e3b58310821b286c533810d1289086e10d849d13ca09ca10dc447111a0c84361844709760d4c10d871313761e523cbc57111851e563cb88a48d87233c223c4470f2a0c8c64a8a070d8609c6443880d04e222123cac795088d1f062cf8ccc8f2f1e5c66788488f2f333c557885e8f2b0c8c5e98a070f2a1e5a3d6c56b11791e5e2db889d0ae2167c7cc4795999e02fa3bbca8f049225ba223c88b11462f4c50388c7088e2302395c24912e91aa62f08a050705057e271815e8ce32f1445f4353858a1e5203dc87700f6233424e89e480f721dc03d88cc859f2c645c786710ad61e5c3898b8a82bb017c0ae8033026901ee46586c3064640e42f6830f192a1aa41918353059e0e0c1bf88e900f50b3e0cf82ce80df2f5c242806e84132f5c10485518e560c52167c50114b22dcc1678a9c87fb0ebc29485d508e90d4e19186190966228419186150bda0c4408d8cc883ef116423a83af1111050630d835a80b3050408b83bd0b2626f481580590c9207dc36940bf918202fc45e434d88c60cd63c9839309a50c7e19a855120b10b3e1a98e0881bf0ff41678a5d01bd050e1a68143063d0f0e1de8bce80df330c104806f179a26f41e1872c83e300d416b81f10b221dda3d5c6a1062104b6482886c824f04b4093873a8f4f2e0c7818b7c8c5718ac45147958b6e3e4a39bc58d1ff91a9e2c688d50e6d16762ce86a68417080c10542119382045c3ca814080ff16440fd82d7051e18044cb8b2106ba323c005406f99b2084403f85f700dd1e7e3fd8b5f10e51d6e109839b090d1a862fc86a08a8318743ad45318bca14c221ec0e30879094e016825284171504012820a89bf00cc26f479d8a361e7a3bec46513dd1d561f68a4284a7007c129447b97e611ea108ccc304211c4e190851904060bfc389872b80be23fa352c10f02960bd4188421b8eaa0b54190813d03f6180c10d86a4846b0c8465b81310eaa0b5411a8c910ef91506012872a859b3e946bd83e71f3d0a36146869d059a099211ac13d03f608d41c790011976034c2a04793882631623c7c3af075a223a3bec1fb0f5a32ea352c23f0a621c7c65d421d9f7a0b7c10e436181ae0d82350c2f30ed6065439645c78b3e27842e3466d864217e4233860d88ca11da282c0730c19086e2cb8504841704bc352848d0416086a2b6c32106f515663ce828185022ff2282c3210c0607ec16a8755027a14c414444db8b261412237c4d309a217e44d9418b89c6062a22dc2df047e08f435082b506f9115e22d820103e6115a22dc30f062a04ac3964457824a1cb418843db85e202aa14dc2f10cba2e6419d420585e60a6a039c20507b601cc26d43db8aea01cc2b68205118d01ce011845700e6163449d8203136e17d428d846f0ed61e4a039c45b040a115c304807307b6221c28985ab1876239c2c3445b840a115c253802308b619b42c682030e6e26dc2fb88d4894f164419b81fb05ae195c576828e88b7116c10285590c1d116e253845708b611143be445b8b1e0ef402381210252116a3bec205195e1df222bcbb708ae081426dc6090f4d115e22b8bb7104d0f6e10283db1615115e22b846f0f96136c2fa856597b207944db44578f1e15945db846f161628d41738ca708ae136a3c7cbb7040a221a336c56d0ae6081445e456f8b220ef46b045598ada0fbc3fe889518062062054c595015112be2c8855881531a7414780a91211129e102856d0c1e12bc44f4205840a1d3c2378bb7040a18242b78591152201ca102cbb7040a1f0441f860f093a129a10dc1f90b4508162378bb70cda15bc3cb87c10f96086c2378bb70cda15bc307849d104e081426d84830f55086e2378bb70cda15bc3cb821a8ebb0d0c19d433982a60ce210dcbb70cda11bc3e5856f0c1e12741028bb70cda11bc2b78eab074a1e3c2378bb70cda15bc1dd83c30a32086c26d466d8cda0564101866d176e11bc755815903ca3a6c1d2858d0c02372c3ae8bd9106a249c65289a88ebb182405d893911de300c517466d8f82183c24e866d176e20fc253c4a710d119b633687c1176e18243e180728cdb2edc4428bb70f9611bc304807313aa209c744875d0cda25923e5cbb7107d1f0e17884ef14f206c439447c192aa183a3dbc597132d086e01185eb04351e5e01187970e2640f43d7c3bb05e61daa3d6c38f047d129e1a784a68ca7080c3294001826e00023d5c6d9130511be237860e8dc71b8c800421d86ca034c10e893e8f53329455047a791d6222a3d1cbdf02e91e86156823c8f3f0ee459f479d80b201740bc47998a3238bc1c8900a8f2f080c3cb420580461e64243846508ce08123cdc2d52205081610281f5006d1e6629c85f5090d1e5e0118539032e1e5628d851d0ed51e2600e83c308b61e223c9c97309111e3e49389bf1806238a22dc9770bfe008c29a85f50bde17a422d478b8ffa068445a4789804614f429b83c30e7514161de8be714a5033e4f18505019d1e1622480de8f07187437d409b8ff6224c04d88168f03225458488c48eff1874368477d8ae62db2198c33104711b1645f88a90d8a224a3bcc4e316a5097601a825c8eef0964144476b82621daa3baca470911116e22d848c8947128c41547718336037a3b5c129006d1da623084e31ba906e60dc829e8eab) (q (ReplayFast.packedGroup 6 0xc4434a81f3040608042fc82f50e621a8426981318a0a09da055c0b10966000c1ae80ab0a0a23740988403191504c605885051006207c2eb84451186070444b40ab816212142408131025202ac10182110f6a1cec187872d03fa140c38d41fd87be2d72055c0b1025212cc2eb81fd0e4e11dc28280ab0437233c3cb85c483fb02c425985d70a0a233c3cb823f0576172a058c003037e02c43e48361035207ac378870d0dea1b0438441a9811a00e462186e6816302c409e85f303f617e417885ed03521ec415440b187b602c40fe80030a0a18640f1835d11ba3db20fec4b701630f6c00180b10c3214140fcc86710a20bb40fc40b18162086c18841f98a0a00e440f886706662332058c2d1040207e40fe80b9089202c20fec48505a207cc10083530b4607e400181bf183607f425e890d207218144d685e907be0e8c11a841483fb0d7420184090a96102c0b281fc85a30c3c10dc5ed207212f20fcc3db03720bac0f9820106a607e40f982010b46176424341f985d607cc10083530066168c101800304361df405c81f9179e1cc4269421b85d6080c0f9820106a6168c30184850436179c2f482830c421eac2cc42838c0a12f210dc48505d60c2c001820303e6080416883530b4607941ae860304360a0c201839d1a36316447484f109d235e47ce83e71f450a0e18c831705062fd210dc603088e086a179c5f90f5e121a175c2a9037303ec0dc42d190d220fc78a88828553178411f41a98c0606e41c780f901a606a214fc1551ed90a0e18b8567063107e601c835d037e07e462187ef0fe220043fd82bd0ae2172a140c78b10e909de46688b110ce230c44b8c61103d087610e815e848738240c5423589e2133a10ec4dd0316158c3bc421b810217ea10bc99b171e2ab46528a6c83f3201c40488150d82204a0dcc0532002014418a41a9842e0a1a0a8c98d14c21ea45c140ab815629aa095c17d081103de7b38e7d0e163c7a014c4c51b29009625684ed1cce0f8a001c00306420094338831480070c8401280030256449414f9000804b000c0a881a9064603dc01284b7036e05cc001802902a206a407b8323004a12dc09581b906162ec488182ab04ee40e42f38365035e1eea0dcc323220606dc18785f30f7615840ba4025804a1a8434d40f7800606a419180f70372440c0db83150ab2260a0dcc003025606a407b8323220606dc0dc828102e906e61919103036e0c3c2f987bb050605d20d4c1a902a106c6012812f0a9d065e29c81970a3a146c0924151800615b407bc02906421aa2014c151000603dc0d481b1064600a207bc9e502a2000c05d81b9025e1ac407b84888373000c05d815104e60f1431686d082a3054400181a906461a6c0d8c5a9096d06a600184bb0e8e12f20a8c00313ca0c8434d82730c5a312c301837b129a17340d4838280070c8400140f78be2119403086b30791000e10d80030d860b7407b8382819f181c357407b819e3ad2014d0390c3217b424283108007086c11a8003061e0c540a885f305e604c4625835300f60edc3d780290b3101ee001807b047502ae4928aab0ad22da203dc21b0156000c18785f9090e12cc2f98c4b046a0bcc32e826302a20d9c301850907060dfc4a682a905621ed438985050b32175c12a842700f5000e055800305be08f427781b114f207cc158821d05e21ca2001c2350436000c030815103f208d40a8821b0156000c030824303e606e41688353016616641c98c4b0816002c02284b106f2152a121c485062205442f9872d0d4228fc6254003843608d4001848702a219b2001c21b0d4a02ac25982350a12140c1c1837f04424074101824307be000c33c4243870604041bf82ab04860d9c28285bb12620bac2eb807b80f61e5e3cb88ce80f72c3403d479589c622c22ecc3b7089902ae10d80ab0f2a12f42ec862d0d661b1c27747958f2a02aa3d5c3df084e0e8a23bca4d081e1662138c271111102ae10d80ab08ed17663d585d883f307e41dd8352846b08d410d40ab897a182410d8367015601ea1a9c72d06a51eae4aa851e8ce308bc54c83828a8f19c42a285471f1119c679385431e610ad644588870b4a0ad204ac0951a92150c6a742b590aa2a0c41f421b84360ad433884ef0642449418a4671856a086c19080288797017c1e542b584360ad41188a99174d0ad6190867103f6086c53c82df137608f415a90ce8f2b325422d467189de086a067cc73019d0bde01a9008812b151404a42cf96a20eac599421b84360c8417b867109760b3a338c21b064240e464a8a070bda0c3c0f28670859f0b3c7c841f785ee22840fb88be8ce3232c33888c4859f01cc167421b8436182413984bb00e60c847c8476b8066008409a41bd81a603740de47138c42036c2cc427184e2222a1f1c4ed07c51b0e029900102620c522e2c59f0b891a86242854f876e1eaa28fc4a5117511de226905b05a319b42438489076e04a4130c6a108ed04362c98996815704340558260853723d44454261821a2f4c2db888b11ea0c8c3528e8d0536153c0e18260853701c4130cf9707be12647c4410d89662792055c3230c3202ac5e985b717a60c8c1ef90390bda0c3c1888201090a1f048018c4c815708d45e983230156153c1be81c305a20f7c14d82610e360432055c23517a60c8c81c851f0bda02aa28fd06300e2) (ReplayFast.packedGroup 6 0x27e20e2c0d50406082c17886530f6a1d3c83c89f8837309645e841a99c1207da09ac50500de0c9409a81b10352232209ac0d50406003417880030ca61ed43a7877302620eec09a8ff08363000c0378505064a21ea0d4cf0310a104f6006820105e2000c38c89850f9a02d44e440d5800601bc192850501aa237409e40d580de0bc419280d5068105462828ae1145a25746528a7e827b0334313413584aa1f32098c673068104a62f5848c81e3042446140d78c0e1b3a067ca1d019d03561208505119a03344ee88c2819b23342cf88ce816302c440140bf98360032029c44b00a502ae43f86ed1109026e07d805280df180c04d806f16420f6a037c0ab0136111400180ab00de035410181fb0402267405f80cd0c3102fe1ae850511ba02fc09780f081ab01bc04d80030c0614141ae830f0be6252464585ed207223743e28f470bf21d9405fc3c50bae12ec13981c48137026c03780d708ae000c05f803901a9035e06b81d101ae281c001835d017e306c094813d0072100c3dd8599207217ac2f4842f0f5504a64c480d7817e16dc001850506ba04a206ac71d1c121c5a066c5090f4502fe04d8003079a141446e80bf061e04f44ce8b9d06ba06a42cd88cd10ce230c3b6881e817f0f340378003019a115c06b85050b7602fa066c0cd0bee0f340378003025e04c41c882ff0bae09cc25d80d48263234434f82b70b7503561ae803900fe3eba066c06f196e00842f9860302ee0d1c07840ab80de02ac178813d002d02ae03780030156035205fc0230122023c1ae87e311ba1a3a055c0cd015604f419b8531094d02ae001806f019a054405d85d70156141446e803506ba098c09883a507260e441cb80bf037206c43e781350a1e159c29441b19f6e159c09a8aa882bb3edc7d383ed1af902fe2ab82830a3e02fc4664151a0722b042f68b3c826300d413180030a0a0d7434d87371582175c46e81b903c612d47cd81311eb504d64ca8b8b194a29a2098c3af0435033601a80ab000601bc22680cd03fa1e7409883a5036204d41108151053608442b885671712264c5538ca514cd04d618b8319026a159c0aa413181561134037803503fa1e740668003026208740ae8151842e05420aec003089a0d7409880cd0f3a103c27582351f663e74293852502b908d6121815e843b1e741ae8fb7081e08742758fb484430d747b94211853608440eb83fc84372d443958a92842f167c56987a714bd084648a891c83fb07ec146413586322a1c18b40cd81561134329806f000614141ae83cd0bae237409a80cd0722273434d81e3096a085c0dc85711f5d04d62ad88d1061e088428f84bd1ece3ec47d785c3026907ae2a285431e6502ae0378003015603568268456815701bc05580cd006a1cf406a90390bda18141888e1b0b7e1ad43d040d5800614141cd88dd09a607aa066c0910732115a055c00306ba02ac06a800b0da203320dccaa314c606e44c7410988fa11c423a40cd819a0f342db40cd80060d7406a800b0156312c2828a0f04aa2374066843500de000c3af40cd80de1a6c25c80cc81ab02ac06a8109121a179c81c410980de000c055809108ae14141c9869b11ba03542c7835d097e078c6588c4a81ab01bc00185bb141e095415b80d50212312a06ac42d0ebd02ae2cd800300de03540558619207212742f585ed0bd21814188811b025e08441d183a50c4e07f422c84788423132422b420981a616f2055c00301550356037809108ae0e4c34d800301aa0c4408d82110c32166c10442118b3612743138cc903f9082628282088383008401a80910c72105206ac06f0122115c06a83930d36000c0eb81c1089e03ec01241c186ba0a7a06ac5ed00de024422b83930d3603520ddc1bb03822d22104c8dd0c4d07f62548349069e28420f6c23f03da08ea0fbc505058a2b747748a6883d7260431441c59f363d6c16781bb0eee07061d583af165d06ee1d683af164506e66528b848353233443388cf17f6207a0aec52b043a18a209ad15116f5035681c84b8819b078c7b640b19176068443d40ab8a0a23748a888ba80df06e4037407f80fe1e5a037c06f01370bc409e83da80df01bc00180d5019a06ec1ae81a903d600e437a86e718ae1c22037c09b01560c442f68617013601bc001835d016102ae04d806f00060d740558a070406154409087b50a0a16dc46e82c504e63ec2055c06f0ed6026c1e586190bae01bc3b5809b015502fe7d48f5b0b023ec2058c03904e63db2055d0090049026e037809b027a17cc2fc82090f6202c425d83cd0d920ad428184cf03ee04d436288bc8137026c18a83110bf217cc2f685f7038a02aa04dc06f0156281c0ae80b10136111405583cd140e09c405583cd140e01bc0fb80bf026b04d40f28a02826b25c4674889e8263000c01c409b81560f345038003093a01bc81c85ed061e07941008b1f026a00cc109809b10fe2214649887c81370d7401c82cd026222f404d83d71c0504c62b38781113d04a646e82c51ee502ae03784ba80ff15d42b988c080df02ac0fd806f055e000c055807f00de32dc09e85f9090e0bcc1d285d70a0a279a037c0ab016212cc03785d7000601fc259806f0a0a086c46640ab81561ab4055812903fa121c0e082110e8a186409842118f5e2e720fec5f90c1907061db8260815702c425980ab062a))))) (q (q (q (ReplayFast.packedGroup 6 0x27a42278f2d00e637a402781730165062601d8e4102c6041c79581890e96350c1228f2484bb00ec72084190852021e3778de8807f08f439f803b1c8219dc1af803f1e3a1c4415582b2807f00ec720810702fa19dc0ad84c1047a1cfc12e8f31007e4064793403f82fa021c0358441007d097615682b91e3a02147914245872601541aa418980763904074824d1e4a1efc7f98f2709820fac270416f89823fca04fce79092a196c793408581da15fa039c03b1c82010c042843f00d613d4083818902ce124479585091daa039420288f90f2219fc13382912132056c1af84c106560914208825d1e2d013603988a48077027c7939009013e3c9c0b7803b009a0e6c243876a84573cac108c3ef1e5d081e02080d082df1efc793809f862a00ee0b7820700763c9402f848507221b5c1e38593042100ee11e82f30d6a350c1038de90076038c28485031daa3cb41158f291d6e059404f422b8cb605ba103c23d009a318c6328b471fca081a0b7c2f30a063cb47938499064101361898de918c631941a383251e4a0c4c6f4816f1daa3adc0be805702c20bcc11e8c6318ca02d4115826709ea318c6328f1d01da0694340868904e2188477c827f009a3c5c79781c90f190c961898de902de3b5475b817d00ae05841798325066307346a1432589ea318c63280e9034a1a0486183251df20d441158f1c864b10c46318c6504e10c8e78b843d1e390c4e48982f30646141c28483131e590c8e1c68e7885e70c8c17981d71e550c8e17984b6862b0c547954321821e39e2179c2f3047a113a18ac495092239e48c48f2c85e70c541798f270f7e318c63284870bd617e435c42f3862a3cac190849105e63cb2190c3151e56125473c4315883211b46328485062a1acc50243159e4a306c6a183151da90c661f48f2e862b0bec074804100f21904342838707663c9c1c29008825304a43a184be8253142425b812920710c4e2498f2a828f051c73c4311847a27fc0a5430f80aa1be4117893e861b138475b430b82fa3ada17fc3ed1e5d0bee1f98f2e847b03ec080823c85ef16dc7cc42f597a601ec53985b700110bce0cc84f085e3181425d412b8256152a176c76f015e0bb400682f1006600841dc89cd0a120e7c70e817685e302bc2ca85ff0c4241cc4c542ed940a02ec1428ab685d70dbc0cf81d085a3103459b8bf8859f270c31042cd84ae0a2a003c4251fe6001c22687bd078a28746fa83ce859314142aa42c58dee21fa15dc22d0c3109861308690856b003441a42af809e08ae2b08620813f0e2420d822b0c96027a154cf471475032641880c9106d07760ee83408543127c417429f983e2012062c01f01890226044894e84530f4414f8229045e151c7858f2f0d7e3e6214fcd710a8635ba14dcc5f0e090a5626084ea80f70c9c03d428f80d6022c21c90f084b335a46b684c51a41083612c83e507e634ba0eac1d5001a0832146c35b050b17bc52a428386ba002a13bc3132011092640f824910cd09c61428a4a81d703ac14a875484c7211c1a7887084c315ec32342599dce0fb469642558c3a0d7400583f9080604f4334424381a6113a11fc18f042508ee542881e803b00c400e820c846b18ac2d28250816f207c44b81370aaa02dc3318802844309b47a541cb83963fec29a421d8f5a22120c7c18f0185086e0c7877c842f0ebc81142118cb61efc21b402d805a00da105cdc30a5e2a1c41a81e91321081641187e90ed220b20fdc1e91dfe19ec0fd4203811e0234145420181ba16fa0fec0e511f507ee6e4852a83f3452c1b241f7a0fe0dfa0f9c43102e907c639c89e283b3179c2ee41d189f241620e2d18302e506ee7d2854d1e71017602e877b0265054e0a984088373224c44e83ab110902ae3c780aa836312243ba8a39090d00b601681f08353186c7fc869882331df408c4197801a07620a8c463066a05420afc2fb1a35049e2fa8127091905560db8cde82a305445e7400985aa002207cc0f9051d05460c78792827b05541eb8316826b062c2d2815e8263117445840df8b22037a097c5f7054101661e18058824b040422740f18ae20ff206bc1e31992229206ac1bb0b6101be03788ba819f225c458806f99122332012c6d520550036012800d00de0c940d88505019e07ec2c8886714ca2142067c06f064a1414012800303f102fe2828866804b0094006861d0d25009617887c9001a009405f82030d4d02fe012812505e21874006806f064a180c3bf80bf025e167406b813c817f003401286030c3a000c0378325024a02fc13986fa817f14145c28b8114c62b5c2d58ee8804b049417887c9001a01bc05f80250406163449d80d4804b01bc00680bf024a0bc43e4861d064a180c3bf813103ca0c340f9820107be00940678648804b141444683c5004a06ec24e850501e22292098c00d024a0bc43e4861d01aa081409889970ba208e2098c6570681035616480d5066102fe11880be824b187400686031e8e00343018dcb0b9a0bc400181310ab61f3417b80d581ba097c1a0400d80de0c9428288cf000601bc192800d01aa141446e81a881ab003406a806f064a000c3a7850511ba05440928c1f12a22a0c4a341258a0a0332006c06f064a04d40e280d504061f2400682f10c3a180c0cb81d10372035c09241d181aa080c3e48135032e080c10582f104a6) (ReplayFast.packedGroup 6 0x75a025c0111daa053473c8f27093212547968f2b0022073c76a40278a0e113a008c0271e4a00440c1803f1e5200ec7208069009637a426c80868097009c0468f2700960e3c665404b809e00ec72080271e4a012c0088183007e3ca4042828f21860192034c069009e00fc79480271e4a0e2401d8e410096004421d8183013e37a40468f27010a0a3c03590c318fa101c1d5806580f201946a1408d847a318c632808c813f0e2420d86ef0c96101a046d0090042022e31080898866032c5ef406b809e00fc79480110876060c045806b010a4602034c03b1c82009c792804b002200fc7948eb7020e058c26280690245021e20d83a6810b03940748de9071e350a034c5830595013e0278d43047a01943718f2680cb004424c8146809f009c79282fb004e01d403280c100763904792804b002208f403c86450d06013c7939009073601a40b9848d02c200341624069889e1df425b404f81820a4401f8f2908760f4451184990a7e39e40278f1d0b72151c79740659a863c9401d8e411e5611cc1f8848f10fd013e11e829705260a647918f171e62023c47e4027804e07346a1825d1e5d009e75b8011007e3ca401d8e41098a13841984011807e3ca400884391e4e009c3df8f24804f021c01f8f29002210e4793804f1e5600ec72080271a8600f406886410d0a11cc1c483b307f60c32013cf2d010e00fc794801108723c9c3df8f25004e066480480330291009e01d8e411e5611cc01f8f291cf204141c780271bd1013e79587bf04223c92008c0871e560044027809f1e49013e0438f2b042200460088f3101123c8c0c080871e5600fc794808b007639040348d43007a03a406880650c82191414b829d0c9a1a0c78e804f1bd23adc13c8163049a1b64792406981123c8c0438f2b007e3ca401d8e41010a023403482971e3a08bc77c8eb7020e058c0e68f2f1e4a149c1c4874b076a1a2c333408d810e01ac7938f2b007639043df90091e4a122c23987a4810b318c63280e501da37a41578f1c80d3004479880891e4600ec720806902c63ada034c181007e3ca404586430cfa1e4404284f500d23c72027c181007639040b489b1010a068c1338f1d06ce003a008c0891e46060401f8f29011600ec720859b054a0044792804f1bd2010c0728169018601943df8f2700d60e2c31e8a95045219f40428f1c80cb019404640c380223c940438f2b013f1efc18c8f26811b091c068404f80223c9411e8c6318ca1b6406586208023021c795803b1c820e942398011009e123c3d2404f810e08aa013c41b098d00460438f2b042200fc794808b010e3cac0448f2303020a940468d430076390423983a5002203940768de91e3a013c2b08f2f045e3be429e848f02d5004601f8f2901160604152808d1a860e2401d8e4108e6012c8789181152a199435b91090cfa0ecc20c841b1bd2013c38f80ef02c2099c042874b1e3a004461980271e2d023603283f101d2091c1034089810e3cac796803f1e5200ec720823d03361c1c78b809f1e4a012c23983890186350c03283f101d2081c32090c30d0a0ecc20d8de9011a1c14798830b0111030e01d8e41010e3cac04f8f2508e63cb401f8f2901863cc43998de90836131c0838eb68187027c796819b047a1c1c0438f17007e3ca42c0803b1c823cac79284731e5e0fbc2478af2813f3cb40cd823d0e0e3c5c0438f2b007e3ca43df8f2707163cbc01183e90e0a1c047988cc7149e151c78e8c050b8616ca043c0871e5a027c79380c301c63c92061cf2d047a021c04f8f27061e0bfc6a140879e5a00ec720823d018605146a1803d01d201e4320864d0a06113c20c8431010d051611e830f018700fc794809f1e4e0e2c21c814f07b2140c06180e901da3c740348228818700fc794809f1e4e10e41c58503018619fc335803b1c8201ac045823d06164604148815b1cf204140a28167011a1dc47918eb7069642d20b3c23d007e140c22784550b1e10da0adc1991bad053e01f8f29013e3c9c1c584390d7a140c061cc7d007e3ca411e844f08320a54203409f807601ce281900907be030c64a84b4807f196c04f8ed5007e05f40394147862239e2094c4c1082d027e01d803f013e03f6284812881c70f94797409f807e196c0d2403f807e09c4796403f81c637a421487d315d23c9401d8e411d6e041c0718de91e5608f405981610e9619840a7803f1daa105426f84c102b606140a3403f807639047958eb7020e1d2c332803f0332027a071ceb701c63b541388f2d007639040b48f2b013e066401f8665031100fe340803e81c73cac048803b1c8209146a180e30cb63c9c1f584ab1d6e059c12680fd02de3c92122cf2b00763904122804d9e4a3cbc2398619091e0132138c27118c63194261427189ae3cac2498e7909223c9c80d892b099d09761f687bf1e4d05ce28481731da90696212807305863b5207ec03b1c82059c083863f0c82053c32680fd02b5061e260841481fb00ec7208167047a061c791871501fa0c8a0bec42904ba37a432786510cca1a0c75b80e5007639040b481730e061b820b9c4f50a0606940c18f2c80e73c9c0cf803b1c823adc083816302fa01cc6a1803d01d205cc340867f2186426403c815b02de332a0b9c19f1e4e01cc6a180e90076390475b817d02c608f40d284f5089d01ce75b803b047a)) (q (ReplayFast.packedGroup 6 0x217c02980bf0c0a3aac272885710ba02a443280f110c502a605f853f001a012c3798bd31076038c429404f80a602fc060856710c2013c5e9885d00cb137401c862880a70034025886310b2116405f8053074a408c24e86130c0a0192029c0c100a6219407a885f10b215ac04b88611d5a215a029c85908b203d442f8863007e217424f800d0152012c23a8e0d0612014a07ac86310b2003402588b7107503c628288670b1a32244fe885a81df03bc2cb80f101ea0bd43dd40f58bfa0d8c1ae40f181de29cc2fe83630b2e03042b88621007232d2077c0c101a220740778811199e206a077c0c101a2207402784cb1031034606080d101de2064222832f101d03be06880c10c0a197c272849d042e2042068c59101a203ae0ec84e481a316442fe8f47088a148c060878f078a32742d7838f1245030644480d110d220fc0608ae31115030606080eb107e0344434858d1dd2166c2d585d3110e08b40ac40c181d60034025883f01a221a40608ae3111640e42f4856481a30304075800d009618541938bd301a217b4443880d107e144c2d582e70dbe215448b85b701de0f7c04240ef841e195c3ae831c81d7030444280eb01de0c9c5e9807b110e222c2b185c681df21a4077888b15c620fa077c86901d6026474b883e81d72214006804b101a07a451b40e7850a0432071c34f11ae0dbc16080e2811b0834046402781fe009a054c1ff0151038e1738ee91c8a2f648138443030633f2068c2d5060a07fc4fa40cb8a122812064c2131ff6146c75d40c38c0a40e42c68e9b072a0e441b840a9895e0b5c05440c18a0a2232046cef31dd60f9c69a408998d6012a029c053002e01964308ebf1075014e3fe8ebf0fd50136006804b809620bc2298baa8097013403280890096013c0648832809f1814272404d8096019404480c1106d012e0448053009620c4282883901960132025c04b093a013c5f58064809f2094044883710420d3c14f88251042022441b874f1e0620ca025c0531052022441b804b011a209c0278805018620cc5e98fdf1049030e0448369106d02360258089106e209c2b5808c80a7022441b80c31072014c251860a8187022441b8827018620c441584a101e1030e41380c310660f5c04488370ad616942c981cb0b6e3f32044c0d10112111407140d181a20226044882881a30344032858f121a293430e820481a31114506858f00ca24344fe85f109d61d4c7fa863481131064044882f007e141406588388113209c20c80891062141441c80c301a1038e415882f05422eaa068c833139e20d2046c0c31065013629180c9009a20ca044c8290a4602242828839011a141441c804d8cbe127402640cb811a20cc4188829065e209a046c8310c0a209c0468829075a4092061c8270c0a030c41480cb09ca025c41540cb8a3218140658837136e3a6c3cc82231929032e06185c10899030e3ce859306e1030625980c10186294c231857d1d49030e2e08ea509ae0bba060c65f10650236272882a81130cbc419404f811215ac2b8804e81130da4419874f10620eb46e1883480a715d441340459f523d9c6bb8fa11e6a10e4075403f8b1a00fc2ff8e2c807f02340448045007e12cc285403f8182111407380d101c611140608c41008a014c01f80cb07da0f5c46288ab112a18ec20080c28197011401f844501a2038c06588871112144c2a1858481a3038c22280c118820114046803f01a2157c07380ef01961a347e840ef87ae231445588950c76100434640e7a042052a072c2c507ae094201fc4450b1a00fa071c58d008a1114071803f8cbe12cc01f40e38b1a0f7c02985df19710346060808d088a022400681390a15032e4408889080221f2061c4991a2903062c686da816720a45ec8840808b02ec2828445013e16342228e6b0a0a003402280ad8aaa09cc061404580a616342228e6b018202246988d69015a112c282800d12ee1e2480480b31b1233d444683e51b02011419440c1888a141406080ac818704dc25d8e6281832234466889711620fcc5bb40ad80a60f84645409f82622332047c9a10a6d014e02981cd02410236281858d09e6023c05d861917b6197c116808c811f111420a858d09e6066c00585ff011e080451e85d2811f25f422284af0b1a140c00684150cbe1414279819b0016265c05b408d8402174a045c0f71abd02262c684451cd616342ff8621011203644e985d2811317fc2c68e2d088a0b3a043c8971462200a042c5470c6d00b60168ba50c362522016c02d0b1e38ec4d7825b03c2023c4d98784805b00b42c7861b0c4217944d9833d06821124383402d810a387c64c84d50bc611a404380ad0059021e237858f0c3625341668784810b003409d407d832606f44fd830280f32d141de8117024d00062aa800080e705d411380f5011101ae1c7817480d303940738edc80cb141441c404f90621d3c419404d975620ba025c60f107100fe3028a3319b500ee28985ab0dbd004602580111daa00ec804839b009a00fc796850700e6013a026c0651e4a013417d8d42807f00ec720804d1a8600f403e803f1e5210ec03480651e4a0e2431f869709c6101a034c04b201200840328f25007e3ca411e8c6318ca106c0458de880cb1efc025404d80223b5401d804d0cb203f2026c04b0f7e00ec720804d1e55013e795803b0912) (q (ReplayFast.packedGroup 6 0x3914221834f05ce0db41b78bd9204e03b40c180ac817f07ac0dd40bb9f6613dc77240b9828e038a05bc1470f2102c60a391bc815b051c67e40a7828e42e204fc1e90211024e2828000810f09ac1378efc80df35346c7854d1b3d00b613e81d4800300040378463005a0fe4269402d80b200b444b800100de10741d284bd17c501be02c88bb019e00b600088cd00de275401688c30636232428985ab01ce09242c3402d801a012c000802d10f601bc4ea804f05d2163c4668511010e3fbc55f8929103e079416c869c810f2334006804b000200b443d806f13aa013c1748803018e207c893821505b207944588117065901be46688cf00b2407c45d4001801a00042aa805901ad007e2b380c080030164006800107f2229445d806f1162007c0cf81e306e5007e006804b00b2233400f8017009e092445d8b9b00020fe403788b1098a078c27d406f89a613440f1846b13b1007e000801f05da050404f401f803e1dbc0cf80591176078c280401f9186225c02c88a50a1a22ea000c01f04820004466806f119e024c25780868127000400f8241114a233404380591176050417688b10a2a225a037c01f048200044668a9f12c602c4461401f805a21ec00088a5003e079403788c305aa0cb414388970126108a037c02d10f60c14000401f8002007c016830510f5007e016887b0002230c16a88cd114a00340258b09112e0c1c668855480030164466800d0096207c000806f049209b400f406f919a003402c88a5014e01bc11d858b0baa144c46487b503c61f1a037c00d009601bc09140a7801a012c02c81e5003e079409c4087953e230a000c81f119a00040f28087049209d2043c1e500df00340258059003f005c2aa8306800301644668001002e092400f80cd0b11007e006804b119a207c02c801704922e4405d88c28003207c0068555026e000400f806f017203cc01084131c7a09a4726406f801a1554043842b00de290411d401f801a000440f801f010e10b42158275119a00346c5823a810f0034056401f801a04dc2aa80b70172034c00f802104be104c724405980b2053c03f8059001a186c04388cf007e029c11d82151e8e155409b83c501aa2fb2053c087119e00fc461800d00fe016444b88cd161205444524087919a167c02c862509ae029a03fc059010e00b443d81b700fe02fc26f80f908c61a1a07cc00d11e102fe03f803f119e016404388cd013e02fc66987b5119102fe02c809f02b6225a03fc059112e230c03f83ad111901fe05f807f08c601641a684cf0a06121a05fc02d10f606dc02c8897013e05d4049842080ff230c02c8897114a0ec403f811b19c101fe016874d10f50166043802d10f6003402580590d96207c03f88c305ca058a03fc02d10f6021c02c81b70f72164c2f781f30a750166006804b00b231ac42840599006021c006804b0236155402c88c300fe013c52d881f0b2e3f9c3db8a4d032a22c407c815280ff233408d800d0aaa016446185110c020d8c4ea823b00fe14aa043c00d0276012a037c00d060e012a016c02d1162233403788c30a22003402584610c5e2142037c087017e233c006804b06ce00fc45d806f112e0bb440181bf0ade229409b84bf03c61d8a037c02d116202fc467803f00dd021e0168113112e027c0ac8087083d05660ac802d0226225c466881f017e233c458800d0096005c01f88c3047614445a18019060e14b43ab88a482b300b4089809f119a02fc467800d0096013c1248167224e1d2446181e502b22322089c8cd103e02fc467800d0096163c0b588c30bfe372c02782e902260cca0b5c8cd103e02fc467800d009614440f4816705ca200c6c183070a5a229408d83a5088a1d0a0b3c81f001a012c0b1ca5b009d056e1d2841c827707940b14139809e003409c402d805a233c05fc8cd15c62142058c74f119100b60ad80bf001a0d9c016813b007e059c0b58803010e02c40b6855508c6145a0b5c03f002d059e09d80bb095d04ee0ad80bf005a225c30d800d0096230c0b3881f0276200c6a383c1114904ee016861b001a1c8c26f813b16420f045d288f104ae06d20b3c8c3001a012c0f4816397b221420adc00d0096056c18f880282b70d2400682eb0095053e466889711621e5431d413b9176225c461813b0a1a229209dc8bb097a033c1a68be280d304ec0348de0804b0ef42c980790f3a1c6c0124149886a05d20a3c5050e420f4c00686eb0f7500ae60d81cd0919006e00d802a828b1874141413b81d20afa07cc38f01f2400209cd127009501fe03f80c0826306b41c04123a24e013a090c0d308a9045e1208338820f012c82c804e820b10bc22640ff831e402207ed125091903de3f3880b0342205207ac061032d03c6180852c81df129406040a98526072460e404f815212740278bab10b902a605f80a917d6214a054c83b009e3c5442e404f817e17f405480f1009e164c716404f801a012c054886301e203bc42c80c1009e371442f40ef817e12cc5f183cf077a046c42f8fe101dd03c642d88630182013c07888591b8a217c01f89ed10c903c6006804b015202fc02784b309b6217c0fd80ef817e034407788648153030442b804f10c602a442f803f0b8a2192054c04f14ad014e0f4804a809f014c027885f018202a4430856b10ca00fc2c6885d0936293442d40a9809e) (ReplayFast.packedGroup 6 0x22c43980e19e2a22ca045c01f116a03bc26e808b050213fa045c541062e4542044c025020a033401288e91ff6055c070808b09e20222045c08b004a366400388e908fe13c405387591171055e04580251b32055c1a7806482af2b6c00f8ad481c3261422a40658116213c03281cd013b0c9c22d4065804a211c032883d0fd6137427e40658a820192045c5c1004a031c0ad844d077a22f2044c36b04c10096049855f02360034012803f01120116424801f10950096049800d0abe009408d804b18d6212a012c093068a0a9c2af84b32052031c00f804502ae0092022c3bd1181009600f80c71836114410488c1004a05ac2a1816d1b35009652a86d9018e043c60d84f51ff6114406980e1020208244c280250a6608e410f81db010e2072012c0c717b6088c022802502be3b2c7778e0b0116059404e418189760bc481c417d817a029a060c3e7018105ce1f580c082db0fb4060416b87d203020b3c3e50181057e1fa80c082bb0f5c060415b8ae203020acc4c109e50006267800082ab134c00041538c3600020a8c1db03b904ae03f815480f701ec04940ab8a4602aa08bc3a1022d02461a7809106dd021e09580871bde09a46fb4087810e08820a7c6b50919051e0e680fb028e1ad42599001071e2f3c010844f0b1e40aa0a3c1cd1765050e7d784951d29023604680c0826340e4049412b9dfa37941358f048207325404940db811e012a05ec463000102e65e78000814f135400040a58e360002033c58f0f662ec488181af0556036a009c3ab01810026004861f05aa0a248be869d00ce004c11b406785aa019c1c0867518364152033c0090c3e0b54144917d0d3a0d9c2d680810b42169c0e38013070218c489a86bb0179004e30d83771385002630f8013045e080c118838306fa06cc03380088027020430d80130016063416a81310702002c30d861f00fe0a2c20a81f10171004e30d826706ce0ddc0ba83750446071409580a5015e09ec2d68013227644d4318829b0c6a040c2e08415014e10ec311407f8f360c9c282807e82831284060413b80621d8209ccf7b1eee13147604095812a057a07ac09501e904d604a8740824f02541544125812a130a091c09504ed045e04a81c0822702543c14111812a3d1a085c0951291042604a8a1281f302547f240f3812a0442078c09515c903b604a8b2081d3025438740e7812a372a071c09503bd035e04a894c81ab025431040cf812a17ea061c0950751025e0c881708003030c000886e807715042264001800200ec04980c117a622ac19780cf115100ee0498beb0966000406080971131000601d8891012600040db8aef012a024c00080d50dd238dc45440d5836e0c9c5d881f7035e03360ec861480f31ee42f386148077024c01d84b717d500ee04a800100760ea4448403b81260004448807917a60c9c0d980d501ae1b3445480cd15362d9c5b2803b12fd033600180cd01c63a94528897b16c62a5c1738ca081c7062c4e88bc481af00042f8875309d616dc8008635026a195206ac6150bce2432066c0cd133d033e049800f114e22bc80f88ac819b24b441a8ca51355030e061804c818f15ac06040c38186204c06381e917b22112063c8ad012622a4422800f15c622ba061c0c3033e0dbc1a788448187030c000809303a22b3c02740c38b22030a05cd02f08a901660f480f080030034000804b10de141405c8059018e22a400780c3818622ba064c4b3077a294c2bb848f08ce03141fb40c7801a012c4228e89018e22bc28280b901a20162063c00d0002012c43780c380da211205fc3af018102e642280b909d23912047c08f015902e6000886e816f02541b140018a0a00045f580b70966226422c8beb093a013470687f6816f229c2758beb096e1374060800d17a60c9c45583d7047e3e12058c0e9016102d612981ec812b17f40494091869e409c0a1836d1c8a3ba415180ed09ce02da047c50f0c5e2f0c037c4971c8901b678180b880c73f3c7ea84c51d9d003e007803f09e2003c0cd80c30bfe018c3ce898b07a9018e01f858d089e04944d24045812a01ba012c0bf0d45003e2ff800f0c360f54012858d00c6003c01f80c7096d003e01282df001e0d742c68063007e2a4425b400f8b1a030c1ef804512760094169821f05be0a3401f800f00da17fc6e5803880db3e9c7d180bf0315018e15d8bda808b011401282df122e0d72022c28d0b1a24ec0128045045a26bc03185f70a7a2f6c11982d30186087c17082df0c1200fc29185c1096e276c1de80b512660b6c036833b027901b61e8808e808b01b4022408f811e003c0ae80bf03160242047c45f019901b601290390bd226dc117858d011e0b8416f828d0c12148c2e08b45016a01b45488038812335e41f68fb280db3dc46b182251bf5011630c803f096d009601287bf1d360322012c58d00da0674209804500da024401f8425096e163449d828d13b6168c012848c80db163408580cf139614d402285d3051a00fc25b84c91c36049c036844e819f16342e9803f019e090c2df40cf808a00fc1de84b6808b16342e9803f0cbe184c2f58e1b008a113c52981d6808b16342e9865f007e2fac30c8bdb044640ec11886130bd23aec3198ffb008a17ac26a80c109d2098c25282c6819b381c6bc824b1f6501160228fae818f24cc16d40ad9dd2)))) (q (q (ReplayFast.packedGroup 6 0xbc02580e51ace3da401e818503323b8437f811f009900be016802501b2033400680e51d05004e06c80cd001a0094016802901ca009406c80cd09ea3a0c1c780751ed237f40c280430332051c770816902fe1fd400981fc805b003406c80cd004a00d2014c00d01b20334012813700522a341a7812d00950096012819d0302036406680b5033a009402080d90a120334016802f01e500b60128061030203640ce80410052142409885ed02c213d402a803901ce0cec299802c81e706040c2814f0562039c079893e80ab358c73f81ef1dbd010606c800d00960604066811b160a37640f64025830206740c88161033e0f7c09885e901f2009459f8539149605d2012c0d900aa03340208445004901567be8f7502da3592020c0d90a0613d40d0807d1ade010402a40f981b20f7c28180cd06b603e401281a19d023dd424c8f7a833f142406c418181b203340c0419d81b20e3c28481748003000401c84e31edd05460a781510561051e7ba80a31acd01ae0c2806a81c7082c071402f83ea00ba02fc465090d000e001805e8127051c04940c98192024a09ec0030279066e0018280801f003c0494199800624da0cbc003049d064e3558092828b000c0a240d181a2024a07bc00301ed001e00380928323000c12a412d800604b20c7c0030f3d063600185528317000c18b4039800600e20c4c4e5012506160018984830711ec04941799606024a0b8c0030f9905ae309809282cb1844049415f8c0a024a0acc00315a5055e001886c829f000c1ae414980060b8a09dc003037d04e6001886a826b000c439412f80061fba095c00310f104660018870821b000c43b410580062b7a07ec00310e9035e001883c819f000c40540cd8966024a045c65f012501ae00189a680b7288402d4067800602940458067038601aa04ec0bf1c7d021e7fd875a80ef033c049405d8abe024a026c003012621b402e800f009a210c047889c80bb003402588a31086000c036886c807f069c0d5400b812632541ef8f868007024c0018beb001612da001c093064e000c02e803f15110176081809300062fac0e68009090a0d141b3805d140a23a483a8029185635bc7718e8b0cde01da03ec07d1182007c463407d82b6087200ec031003a07b202ec09317a60272001c093064e021c1c180930c2a17ac16e814f012618542f5848d0126185403e85e7064e2f4c01f8003068a03140f6805d021a01fa043c093007e0d140438c5505be23a2043c093007e0d140de86150bd62f4c19380fd060501f60498bd3064e00fc1a282d517e201f457d403f81260c9c01f403b818600ea01fc093007e0d14043890d01ae150412189ad193d021e0498c9507be033481c85eb091a306c0ec8345089a23a421384f102fa021c09c403f819a17c424681b3007d033604980cd01260c9c0498345192a06cc051845b0209042640381e9109103ce0bc81490ea103ae26e88b4810f0964060808681c723042e288be81b31864049407f8126003c226407980fe01e2067c00f175a06c2055c0930156165407540ab8126003405584e480ff28ec03f40ab812612cc2f585e70f6e06c204bc1530221022e06e84f0810f3e1476184c51f010206009847480f70af403d407f82b2142a03dc7671fad01e605e815515d2121a035c27f02e9019e1ab833e80b724ac000403f8d6a0202005c00b0125009605581b880170d145e98327001a002c0128029026e06cc03c812a804b0094193803f036e01fc035808101aa019c2cc405581823b8437f8e82807f0d145e98327001a002c01ac137005339540148e511ff6394c0b681cd19fd00a60b383df1ca500961a28bd3064e0034005803f123e04dc2228e55078a0f7c72881671ca5002e0058025001a2a34014803f00f6376c0258e8905f900a6012800d00160b245e98251064e08d431580c705ed009608d874c804736740148d2a80170d140494009804a024c30284e50012003c6cc40098f7e016c02a808b004a008c00485f70a421b941ee813b0862002c83a81188017025c09740098126016c02a808b004a18140e684e50046155c2ae859b056e00d40068bd3001640e400486130b9e088c39a8265079212145e58431019e020e041816d010d033e7ed8814806f35e40b68fa280171764474800b006e1cbc07980cb027610c40b84035806a038c0ed81d317e632a4266408b804a024c30280230b461efc0f3405b8126009430284e500b6022c23f80a78c6623ca045c0930cbe009202dc7bf0126009430281cd09ca0294045805b0d8e10bc3dd408b8c661a6202dc08b0126009430286150126009430284e500b6017a045c1cd014a05bc04580a702da3bb42628ea6814f34742628d30811734cc0b68ef080bf1e7c0ad855280b7024c581863302aa024c012860509ca0a540e686330d32016c48689ac80b7024c012860509ca0a540e686330d321efc00680550046016c09a842f159a1e1202dc093004a181427282950c26073431986990f7e06fc2428b03151201540119075025e033c39283b70115015604980250c0a13941df8b03135a017c2788633014e1efc02d80550d8e0d64045c0890ffe1fe464487f28113339c0b682188017187431981f9001500262e68633152204240a28a4901b2002436c8174804b00940494065801a036a012c089001e019401281cd013a) (q (ReplayFast.packedGroup 6 0x1b4403400b80da2132001c28d00050026003800d0096213c1a788cb187602b2003c0030012165407380390e9e001c07e400982560034001804b01ae000406781571c2631ac097811b021a32945f4804f0686187407387b90012286409c4003801a012c00581350006033c0f48bd901ad000e00580130006003402580d70dba31aa005c00b0026000c006804b002a013c01c82d0802b002c05b80128017002c006804b002a013c00d806d021200d200dc817011e201a00ac04b224e01b408440138016000c006804b0026005400d806d1091006e27a81610036210437e82e70121006e000806d10860504649401580020034025800b002601b40144013826a04e400081570762056c6e1810c80170034025884f1182023c0954003801a002c001804b023e004c63588488027000c008c11f0139002e400812f001a012c03687ea80130cf419f85f902ee30940aa40078066189a001c04d0003002c00a800702be06240068001005a004c0118003091a03fc07683a5039a002454480110ff6012c77f87e6802b0004003815f031200b4009800d0046000c005861d065611340908419016e086c0ca848d01fe03d401286d3039a0024034905b01d200c412f801501ee38e476e8ed31bc23b6402480a101510006003815f0312000c005861d00020be407887b701da1132000c00702be05ac005800d00260314242818900460004099805100ae03fc046801b089a04842f080b701ee097c00a401b8016187406a800702be000c07685cd11a203c2009c0070016057c0c4803a800f008c005800700e62a42003c01f0026001c0668003090e003402e801b015600241d280c901c5007e0118007019a01e4009c007001a03342228076800f001c001802a800f0f7c00f800b0076004c0138023000e1214010808d0336031c0c64007803e009c47489a3001600ec0118003005a12340038009006e066c0c684e31d49004e013800309120a54009401f8016150401e8027052a008c017801f0012138c77b403d801a08fa01bcef71dea1314757401f804e0a540058541001e066c0c784e302ba007c7e5402f80161504007802700460084046819b003e063a009c087004e000c24380090026109403f8966804f000c0aa8027001a15e4005861d0249009e0058a9100ce005a011c00b004e008c066803a804700140018022804f001400180270047121c2448ffb0045009e066813a8007002c2f58189000600ec09d40038bd605ac240800d031202f40bc800b052a00dc01e80ff005a0084046818f0006007c07684e3033603dc512802700a600ba01ec5eb031200ec00540378bd600dc0c4809311d100de2fc8171001500be7888d3d01823c4a016c04700fd008614a84e31f963f040608d9c8017002c01784f5038600e4002814f07be008426c80a4804300dc7d18fb30cb2059c7ce400b829e00fc0058c1b039a03ec80080b90042402401c84e31f663e740b38fa2801700fc01e802d029e00e40058cb3008200da005c02f09ea138c0054037806e3eca020c00d0245002e006815302fa02540c1800a807f00bc27a8295017a029c246811b001a041a01ec16b02be021c2f58487005e13d40a780a7001200f409e80ef1f9100f605d8fae805f00e4017885d029e0034025803d005a00fc82c811b01720a542718f9d1f66059c65981231f4500fe23f87bf00123e940538fb309c6126402d8e94807b05ac2f5815f090e12240438009007d00be0a7803d005e0024066805d007f3e940878142805f03340178486807b03343df805f032500d65ba807a806700cc2d5884c806700cc2d582b4806700d401985ab0b4a166c0828099019d00ce74485ab006a056401a85a50b5600ca01ac2e71d3215245e1806f0bb500ce0078104805f17ac0b54001a00e0002016c1650001009e1118000804700b41de9125005e009c0b78022805f0ffc052402d805a4494241842500120ffc0098154805b4494241896702aa009c011c0090027018c0118173002500762f9801d02890016045819701161424363808b096e057c061802d0b1e070c01780a5006602bc1c780d5000a06a2019c00d086e0fe4094877d012a306c1f0866902ce16ba017c02d00d62924085402d8196022a00ac0830029007608b898a8023022401f40018022040c0078001001a282483a814b003a037416b830280273f0c7e584c51d990046000814b022a00cc018907502f603740a690db021e004c098815f043e16f4109833d002202140c58f731ac6393c7b48edf08820a8c01e80b080272824000400b824a1132000c1030002002c0ff800f002600bc090802c805f026c005c001020600bc49d853d03da002c09f402f8002004c0078593089900b601283028017087c06980a28003004c000800b005300a4423400b81b21274005806517560462000c0010206004c017802d109e212c5e08846805f03f40958bc1023100b60098001020601f41a78e451ee203ac3c383df02a20212000c01300022124005c0e10269000608180130002011400f80fd01d63912000c0010206004c01688b502ba002a016cee3005e0f7c038802d1f0e3dc40cd8541027900be26e8f94805b0f7c0ae8f868003004c03580d9039e1b1c502858f0262039c2f580008053246c421402582020522009c18107be0364066800d004a00b401484f50026) (ReplayFast.packedGroup 3 0x58c0108445003a0442010c08f0025006e005804b001202b400d401f801222f4004884b01b6002a000c0011135006e0008a448027000449e401180022842007c001001e012c00980110099004e007800b0096023c3f5400f8ff60004026804b023e0024664849d011622f2005c001026a002c0ab80bf2045002e004849d011603f2004c0010016143c00480030096003c5ec862f03d2118404b8810801f1164287862e80170024003813500663ba2004c007109200240008842801302fc001800904ce034448d88468013012c02c8806800f003c001c00d000e0024001804b0016167c2e48012802b11640a080808027))) (q (ReplayFast.packedGroup 2 0x12740008005001e002404b80990ede16d40c38145024e271c06f81e501650026005801f0116127400080bf0096027c0258009015a201a000c01f001e000c0af816b093a012c00580090036007400080210032004c05681e9224e0042010c11d012d004e0258009015a004a00ec15f02d612740018113029e) (q (ReplayFast.packedGroup 1 0x12c005800f001200140008017117e205c4ab804e8003000c22280010012005444940058006003c04b801f000a1dbc0c381450221002600f80030116) (ReplayFast.packedGroup 0 0xd000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35152 : (runProg 6 (evenMask 217) (s35152,get4 s35152 0) p35152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h94 h100 h103 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4748 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R Z5404 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,Z6192,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7001,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4841 u12 12) u76 76) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1114,(R Z5522 u100 100),Z1114,Z1114⟩,⟨Z2166,Z6472,Z2166,Z2166⟩,⟨Z3471,(R Z7249 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4979 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5688 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6741,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7510 u116 116),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z713 7),Z5290,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5855,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2735,Z6857,Z2735,Z2735⟩,⟨Z4372,(R Z7748 u28 28),Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z997 84),(R Z5433 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6260 u77 77),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7059 u77 77),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z270,(R (R (R Z4864 u12 12) u76 76) u117 117),Z270,Z270⟩,⟨(R u7 Z1146 7),Z5574,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2244 43),(R Z6548 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3545,Z7287,Z3545,Z3545⟩⟩,⟨⟨Z460,Z5048,Z460,Z460⟩,⟨(R u84 Z1431 84),(R Z5713 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2548 121),(R (R Z6769 u28 28) u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4043 u12 12) u76 76),Z7587,(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨Z774,(R Z5320 u91 91),Z774,Z774⟩,⟨(R u65 Z1704 65),Z5980,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2828,Z6884,Z2828,Z2828⟩,⟨Z4457,Z7778,Z4457,Z4457⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5465 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6324,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4891 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1202,(R Z5613 u117 117),Z1202,Z1202⟩,⟨Z2295,Z6620,Z2295,Z2295⟩,⟨Z3649,(R (R Z7354 u28 28) u77 77),Z3649,Z3649⟩⟩,⟨⟨(R u43 Z509 43),(R Z5215 u91 91),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z5770 u117 117),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2617,Z6807,Z2617,Z2617⟩,⟨Z4204,(R Z7616 u116 116),Z4204,Z4204⟩⟩,⟨⟨(R Z809 u76 76),(R Z5353 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1757,(R Z6040 u77 77),Z1757,Z1757⟩,⟨Z2878,(R Z6901 u77 77),Z2878,Z2878⟩,⟨(R Z4636 u117 117),(R Z7815 u116 116),(R Z4636 u117 117),(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4821 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1073 u117 117),(R Z5496 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6408,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3412,(R Z7156 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z334,Z4934,Z334,Z334⟩,⟨(R u84 Z1227 84),(R Z5648 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2412 43),(R Z6712 u116 116),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7446 u28 28),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨Z652,(R Z5250 u100 100),Z652,Z652⟩,⟨(R Z1603 u127 127),Z5826,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2665,(R Z6837 u116 116),Z2665,Z2665⟩,⟨Z4296,(R Z7671 u116 116),Z4296,Z4296⟩⟩,⟨⟨(R u65 Z854 65),Z5376,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6108 u77 77),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2951 121),(R Z6944 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4712 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4770 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,Z5415,Z908,Z908⟩,⟨Z1894,Z6206,Z1894,Z1894⟩,⟨Z3071,Z7009,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),Z5534,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u110 110),Z6492,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3491,(R Z7254 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4998 u100 100) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R Z5693 u100 100),Z1316,Z1316⟩,⟨(R u104 Z2498 104),(R Z6746 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7527 u28 28),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z720 7),Z5298,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5863 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6863,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4392,(R Z7753 u28 28),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4788 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),(R Z5438 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1954 104),(R Z6272 u77 77),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7066 u77 77) u116 116),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z290,(R (R Z4877 u12 12) u76 76),Z290,Z290⟩,⟨(R u71 Z1161 71),Z5579,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2250 43),(R Z6568 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3550,(R Z7301 u77 77),Z3550,Z3550⟩⟩,⟨⟨Z476,Z5197,Z476,Z476⟩,⟨(R (R Z1443 u76 76) u91 91),Z5736,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6776 u77 77),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4064 u91 91),(R Z7591 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R Z783 u12 12),(R Z5328 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1715,Z5996,Z1715,Z1715⟩,⟨(R u63 Z2833 63),Z6888,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R Z4484 u100 100),Z7783,(R Z4484 u100 100),(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R Z5470 u91 91),Z1032,Z1032⟩,⟨(R u104 Z2072 104),Z6348,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3359,Z7112,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4896 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R Z5628 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6638,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3665,(R Z7367 u77 77),Z3665,Z3665⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5222,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1557 63),Z5777,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2626,Z6811,Z2626,Z2626⟩,⟨(R Z4239 u117 117),Z7634,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5359 u100 100) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u100 100),Z6056,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6921 u77 77),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4644,(R Z7828 u116 116),Z4644,Z4644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5501 u91 91),Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z6420,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,(R Z7170 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),(R Z4948 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5657 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2431,Z6716,Z2431,Z2431⟩,⟨(R (R Z3984 u12 12) u76 76),Z7465,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨Z663,(R Z5264 u117 117),Z663,Z663⟩,⟨Z1614,(R Z5833 u117 117),Z1614,Z1614⟩,⟨Z2671,(R Z6842 u28 28),Z2671,Z2671⟩,⟨Z4304,(R Z7734 u28 28),Z4304,Z4304⟩⟩,⟨⟨Z882,Z5380,Z882,Z882⟩,⟨Z1826,Z6124,Z1826,Z1826⟩,⟨(R u121 Z2955 121),(R Z6961 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4774 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z5421 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u103 103),(R Z6228 u116 116),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3107,Z7038,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4851 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5547 u117 117),Z1129,Z1129⟩,⟨(R u43 Z2194 43),Z6508,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3503,Z7261,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z421 65),(R Z5032 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),(R (R Z5698 u100 100) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2512 57),Z6755,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4028 u12 12) u76 76),Z7543,(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5303 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5956,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2813 126),Z6868,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4406 u117 117),(R (R Z7764 u28 28) u116 116),(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4793 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R (R Z5444 u91 91) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1963 104),Z6296,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3320,Z7075,Z3320,Z3320⟩⟩,⟨⟨Z294,(R (R Z4881 u12 12) u76 76),Z294,Z294⟩,⟨(R u71 Z1169 71),(R Z5590 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,Z6588,Z2259,Z2259⟩,⟨Z3613,(R Z7308 u77 77),Z3613,Z3613⟩⟩,⟨⟨Z486,Z5202,Z486,Z486⟩,⟨Z1464,Z5744,Z1464,Z1464⟩,⟨Z2596,Z6787,Z2596,Z2596⟩,⟨Z4084,(R Z7596 u28 28),Z4084,Z4084⟩⟩,⟨⟨Z794,(R Z5340 u100 100),Z794,Z794⟩,⟨Z1729,Z6008,Z1729,Z1729⟩,⟨(R u63 Z2840 63),Z6892,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4539 u117 117),Z7793,(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R Z5483 u91 91),Z1046,Z1046⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z6364 u28 28),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z3376,(R Z7129 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z320 71),Z4921,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1213 84),Z5635,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6648 u116 116),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3756,Z7404,Z3756,Z3756⟩⟩,⟨⟨Z606,Z5233,Z606,Z606⟩,⟨Z1564,(R Z5784 u117 117),Z1564,Z1564⟩,⟨Z2655,Z6818,Z2655,Z2655⟩,⟨Z4248,(R Z7645 u28 28),Z4248,Z4248⟩⟩,⟨⟨(R u1 Z830 1),Z5365,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,Z6072,Z1765,Z1765⟩,⟨(R u104 Z2920 104),(R Z6928 u77 77),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨Z4667,(R Z7840 u116 116),Z4667,Z4667⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4831 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5510,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2145,Z6440,Z2145,Z2145⟩,⟨Z3428,(R Z7184 u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z362 71),(R Z4956 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1268 121),(R Z5666 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6722,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),Z7471,(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5272,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5841,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2678,(R Z6847 u28 28),Z2678,Z2678⟩,⟨(R Z4320 u91 91),(R (R Z7739 u28 28) u116 116),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩,⟨⟨(R u84 Z891 84),(R Z5393 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,Z6148,Z1833,Z1833⟩,⟨(R u121 Z2959 121),Z6976,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4779 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5427 u91 91) u117 117),Z943,Z943⟩,⟨Z1924,(R Z6244 u77 77),Z1924,Z1924⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7051 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z265,(R (R Z4860 u12 12) u76 76),Z265,Z265⟩,⟨(R u7 Z1139 7),(R Z5562 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2207 43),Z6532,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3519,Z7274,Z3519,Z3519⟩⟩,⟨⟨(R Z436 u77 77),(R Z5043 u117 117),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1353,(R (R Z5703 u100 100) u117 117),Z1353,Z1353⟩,⟨(R u121 Z2535 121),Z6761,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),Z7571,(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5308 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5964,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2821 u117 117),(R Z6879 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4440,(R (R Z7768 u28 28) u116 116),Z4440,Z4440⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4797 u12 12) u76 76),Z35,Z35⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5452 u91 91) u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6312 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3324,(R Z7080 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z298,(R (R Z4886 u12 12) u76 76),Z298,Z298⟩,⟨(R u71 Z1175 71),Z5602,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6602,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3641,(R Z7323 u77 77),Z3641,Z3641⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5210 u91 91) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5764 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2610 u116 116),Z6795,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4112,(R Z7603 u116 116),Z4112,Z4112⟩⟩,⟨⟨Z804,Z5345,Z804,Z804⟩,⟨Z1744,(R Z6024 u116 116),Z1744,Z1744⟩,⟨(R (R Z2874 u103 103) u117 117),Z6897,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z4562,Z7799,Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4816 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R (R Z5490 u91 91) u117 117),Z1054,Z1054⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6392,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3385,Z7149,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),Z4929,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1223,(R Z5643 u117 117),Z1223,Z1223⟩,⟨(R u43 Z2402 43),Z6672,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3825,(R Z7432 u116 116),Z3825,Z3825⟩⟩,⟨⟨Z620,Z5241,Z620,Z620⟩,⟨Z1582,Z5820,Z1582,Z1582⟩,⟨(R Z2661 u116 116),Z6830,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4266 u100 100),Z7654,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨(R u65 Z847 65),Z5370,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6092,Z1788,Z1788⟩,⟨(R u57 Z2947 57),Z6939,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4688⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4835 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1105,Z5516,Z1105,Z1105⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6456 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z366 71),(R Z4967 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5680 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6731,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7491 u28 28),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5286,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1640,(R Z5848 u117 117),Z1640,Z1640⟩,⟨(R Z2689 u20 20),Z6853,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4352 u91 91),(R Z7744 u28 28),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩,⟨⟨Z899,Z5398,Z899,Z899⟩,⟨Z1871,Z6176,Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z6990 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4744 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4749 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z5405,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,(R Z6196 u28 28),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7002,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z194,(R (R (R Z4842 u12 12) u76 76) u100 100),Z194,Z194⟩,⟨Z1118,(R Z5524 u100 100),Z1118,Z1118⟩,⟨Z2171,Z6480,Z2171,Z2171⟩,⟨Z3472,(R Z7250 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z387,Z4983,Z387,Z387⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5689 u100 100) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2485 104),Z6742,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R (R Z4010 u12 12) u76 76),Z7513,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5294 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5857 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2738,Z6859,Z2738,Z2738⟩,⟨(R Z4376 u100 100),(R Z7750 u28 28),(R Z4376 u100 100),(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4785 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z998 84),(R Z5435 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6264 u77 77),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u63 Z3231 63),(R Z7061 u77 77),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z271,(R (R Z4865 u12 12) u76 76),Z271,Z271⟩,⟨(R u7 Z1148 7),Z5575,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2245 43),(R Z6556 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3546,(R Z7295 u77 77),Z3546,Z3546⟩⟩,⟨⟨(R Z462 u12 12),(R Z5051 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1433,Z5715,Z1433,Z1433⟩,⟨Z2560,(R Z6770 u77 77),Z2560,Z2560⟩,⟨(R (R Z4044 u12 12) u76 76),(R Z7588 u28 28),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5323 u91 91) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,Z5984,Z1706,Z1706⟩,⟨Z2829,(R Z6885 u77 77),Z2829,Z2829⟩,⟨Z4464,Z7779,Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R Z5466 u91 91),Z1024,Z1024⟩,⟨(R u7 Z1997 7),Z6328,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,Z7107,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4892 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),Z5625,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2308,(R Z6624 u116 116),Z2308,Z2308⟩,⟨Z3651,(R (R Z7355 u28 28) u77 77),Z3651,Z3651⟩⟩,⟨⟨(R u43 Z512 43),(R (R Z5218 u91 91) u117 117),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1553,Z5772,Z1553,Z1553⟩,⟨Z2619,(R Z6808 u28 28),Z2619,Z2619⟩,⟨Z4221,(R Z7621 u116 116),Z4221,Z4221⟩⟩,⟨⟨(R Z810 u76 76),(R Z5355 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1758,Z6044,Z1758,Z1758⟩,⟨Z2885,(R Z6918 u77 77),Z2885,Z2885⟩,⟨Z4640,(R Z7821 u116 116),Z4640,Z4640⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4822 u12 12) u76 76) u117 117),Z88,Z88⟩,⟨(R Z1074 u117 117),(R Z5497 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2115 121),(R Z6410 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,Z7159,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z335 7),(R Z4940 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,(R Z5653 u100 100),Z1232,Z1232⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6713,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3966,(R (R Z7451 u28 28) u116 116),Z3966,Z3966⟩⟩,⟨⟨Z653,(R Z5251 u100 100),Z653,Z653⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5828 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2667,(R Z6839 u28 28),Z2667,Z2667⟩,⟨(R Z4298 u117 117),Z7672,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩,⟨⟨(R u65 Z856 65),Z5377,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z6112,Z1820,Z1820⟩,⟨(R u121 Z2952 121),Z6950,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4771 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z910,(R Z5418 u91 91),Z910,Z910⟩,⟨Z1895,Z6208,Z1895,Z1895⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z7018,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5538 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2186,(R Z6496 u28 28),Z2186,Z2186⟩,⟨Z3498,(R (R Z7255 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z404 1),(R Z5008 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1322,(R (R Z5694 u100 100) u117 117),Z1322,Z1322⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6748 u77 77),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z4022 u12 12) u76 76),(R (R Z7529 u28 28) u116 116),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5299 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5864 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6865,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4400,(R Z7755 u28 28),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4789 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1004 84),(R (R Z5439 u91 91) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,(R Z6284 u77 77),Z1957,Z1957⟩,⟨Z3317,Z7070,Z3317,Z3317⟩⟩,⟨⟨Z291,(R (R Z4878 u12 12) u76 76),Z291,Z291⟩,⟨(R u71 Z1163 71),(R Z5582 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,Z6572,Z2253,Z2253⟩,⟨Z3609,(R Z7303 u77 77),Z3609,Z3609⟩⟩,⟨⟨Z483,Z5198,Z483,Z483⟩,⟨Z1447,Z5738,Z1447,Z1447⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6777 u77 77) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4068,(R Z7593 u28 28),Z4068,Z4068⟩⟩,⟨⟨(R Z784 u12 12),Z5332,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1723,Z6000,Z1723,Z1723⟩,⟨(R u63 Z2836 63),Z6889,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4494 u100 100),(R Z7785 u116 116),(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1038,(R Z5471 u91 91),Z1038,Z1038⟩,⟨(R u104 Z2076 104),Z6352,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1208 u20 20),Z5629,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6640,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3666,(R Z7379 u77 77),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5223 u100 100),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1558,(R Z5779 u117 117),Z1558,Z1558⟩,⟨Z2629,Z6812,Z2629,Z2629⟩,⟨(R Z4240 u117 117),Z7636,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5360 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u100 100),Z6060,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6923 u77 77),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4650,(R Z7830 u116 116),Z4650,Z4650⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4827 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z5504 u91 91) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6424,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,(R Z7176 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z340 7),(R Z4952 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R Z5661 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6717,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨(R (R Z3987 u12 12) u76 76),(R Z7466 u116 116),(R (R Z3987 u12 12) u76 76),(R (R Z3987 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5266,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5835,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2672,(R Z6844 u28 28),Z2672,Z2672⟩,⟨Z4306,(R Z7735 u28 28),Z4306,Z4306⟩⟩,⟨⟨(R Z885 u20 20),Z5390,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1827,Z6136,Z1827,Z1827⟩,⟨(R u121 Z2956 121),Z6971,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4776 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R Z5423 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6232,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7041,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4853 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1132 7),Z5549,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2196 43),Z6512,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3505,Z7262,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z422 65),Z5034,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R Z5699 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2518 57),Z6756,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z4030 u12 12) u76 76),Z7549,(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z739 71),Z5304,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5958,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2815 126),Z6871,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4408 u117 117),(R Z7765 u28 28),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4794 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),(R (R Z5447 u91 91) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1966 104),Z6300,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3321,Z7076,Z3321,Z3321⟩⟩,⟨⟨Z295,(R (R Z4883 u12 12) u76 76),Z295,Z295⟩,⟨(R u71 Z1171 71),(R Z5591 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2280,Z6592,Z2280,Z2280⟩,⟨Z3632,(R Z7309 u77 77),Z3632,Z3632⟩⟩,⟨⟨(R Z487 u76 76),(R Z5204 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5748 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2605,Z6790,Z2605,Z2605⟩,⟨Z4098,Z7598,Z4098,Z4098⟩⟩,⟨⟨Z798,Z5341,Z798,Z798⟩,⟨Z1734,Z6014,Z1734,Z1734⟩,⟨Z2848,Z6893,Z2848,Z2848⟩,⟨(R Z4540 u117 117),(R Z7794 u116 116),(R Z4540 u117 117),(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4813 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1047,(R (R Z5484 u91 91) u117 117),Z1047,Z1047⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6368,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z3378,(R Z7130 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z321 71),(R Z4925 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1215 84),(R Z5639 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6652,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3800,(R Z7409 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z609,(R Z5235 u100 100),Z609,Z609⟩,⟨(R u63 Z1566 63),Z5817,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2657,Z6820,Z2657,Z2657⟩,⟨(R Z4256 u91 91),(R Z7648 u28 28),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨(R u65 Z840 65),Z5366,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z1770 43),Z6074,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6930 u77 77) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4679 u117 117),(R Z7842 u116 116),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4832 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5511,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2151,(R Z6444 u116 116),Z2151,Z2151⟩,⟨Z3441,(R Z7185 u77 77),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z363 71),(R Z4960 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R (R Z5668 u100 100) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6724,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨(R (R Z3995 u12 12) u76 76),(R Z7472 u116 116),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5273 u117 117),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5843 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2680,Z6849,Z2680,Z2680⟩,⟨(R (R Z4322 u91 91) u100 100),(R Z7740 u28 28),(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨(R u84 Z892 84),Z5394,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,Z6160,Z1834,Z1834⟩,⟨(R u121 Z2960 121),(R Z6980 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z947 84),(R Z5428 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,(R Z6248 u77 77),Z1931,Z1931⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7054 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z267,(R (R Z4861 u12 12) u76 76),Z267,Z267⟩,⟨(R u7 Z1141 7),Z5563,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z6536 u28 28),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3521,Z7275,Z3521,Z3521⟩⟩,⟨⟨Z440,Z5044,Z440,Z440⟩,⟨Z1358,(R Z5705 u100 100),Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R Z6762 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4038 u12 12) u76 76),Z7577,(R (R Z4038 u12 12) u76 76),(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z751 71),Z5310,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5968 u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z6880,Z2825,Z2825⟩,⟨Z4448,Z7772,Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5454 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6316,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3325,Z7083,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4887 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5604 u117 117),Z1182,Z1182⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6604,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3642,(R Z7332 u77 77),Z3642,Z3642⟩⟩,⟨⟨Z491,(R Z5211 u91 91),Z491,Z491⟩,⟨(R Z1495 u94 94),Z5765,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2611,Z6799,Z2611,Z2611⟩,⟨Z4192,Z7604,Z4192,Z4192⟩⟩,⟨⟨(R Z805 u76 76),(R Z5348 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1746,Z6028,Z1746,Z1746⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6898,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z4630,Z7800,Z4630,Z4630⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4818 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,(R Z5491 u91 91),Z1060,Z1060⟩,⟨(R u57 Z2089 57),(R Z6396 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7152,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),Z4931,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,Z5644,Z1224,Z1224⟩,⟨(R u63 Z2404 63),Z6700,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3854,Z7437,Z3854,Z3854⟩⟩,⟨⟨Z621,(R Z5243 u117 117),Z621,Z621⟩,⟨(R Z1600 u91 91),Z5821,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2662 u116 116),Z6832,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4272,Z7656,Z4272,Z4272⟩⟩,⟨⟨(R u65 Z849 65),Z5371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z6096 u116 116),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z6940,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4836 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5517 u117 117),Z1108,Z1108⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6460,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3447,Z7241,Z3447,Z3447⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4968,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1282 u91 91),(R (R Z5683 u100 100) u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6732 u77 77),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z4004 u12 12) u76 76) u100 100),Z7503,(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩,⟨⟨Z705,Z5287,Z705,Z705⟩,⟨Z1649,Z5850,Z1649,Z1649⟩,⟨(R Z2692 u20 20),(R Z6854 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R (R Z4354 u91 91) u117 117),(R Z7745 u28 28),(R (R Z4354 u91 91) u117 117),(R (R Z4354 u91 91) u117 117)⟩⟩,⟨⟨(R u84 Z901 84),(R Z5399 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,Z6180,Z1873,Z1873⟩,⟨(R u121 Z2964 121),(R Z6992 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4745 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4768 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5412 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,Z6200,Z1888,Z1888⟩,⟨(R u121 Z3046 121),Z7003,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5525 u100 100),Z1121,Z1121⟩,⟨Z2177,Z6484,Z2177,Z2177⟩,⟨Z3488,(R Z7251 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z389 1),(R Z4987 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5690 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2487,Z6744,Z2487,Z2487⟩,⟨(R (R Z4012 u12 12) u76 76),Z7515,(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z716 7),Z5295,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5858 u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6860,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4380,(R Z7751 u28 28),Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4786 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),(R Z5436 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1951 104),(R Z6266 u77 77),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7062 u77 77),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z287,(R (R Z4866 u12 12) u76 76),Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5577 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2247 43),(R Z6560 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3547,(R Z7298 u77 77),Z3547,Z3547⟩⟩,⟨⟨Z472,(R Z5052 u117 117),Z472,Z472⟩,⟨(R u84 Z1435 84),Z5730,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2563,(R Z6772 u77 77),Z2563,Z2563⟩,⟨Z4056,(R Z7589 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R Z780 u12 12),(R Z5325 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,Z5988,Z1712,Z1712⟩,⟨(R u63 Z2830 63),Z6886,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4473 u100 100),(R Z7780 u116 116),(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R Z5467 u91 91),Z1025,Z1025⟩,⟨(R u104 Z2070 104),Z6340,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3355,Z7109,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1205 u20 20),Z5626,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,Z6628,Z2310,Z2310⟩,⟨Z3661,(R (R Z7358 u28 28) u77 77),Z3661,Z3661⟩⟩,⟨⟨(R Z514 u12 12),(R Z5219 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,(R Z5775 u117 117),Z1554,Z1554⟩,⟨Z2620,Z6809,Z2620,Z2620⟩,⟨Z4224,Z7622,Z4224,Z4224⟩⟩,⟨⟨Z811,(R Z5356 u100 100),Z811,Z811⟩,⟨(R Z1759 u100 100),Z6048,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6919 u77 77),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4641,Z7822,Z4641,Z4641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4823 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5499 u91 91) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2117 121),(R Z6412 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R Z7161 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z336 7),Z4942,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5655 u100 100),Z1235,Z1235⟩,⟨(R u63 Z2415 63),Z6714,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7459 u116 116),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨Z654,(R (R Z5254 u100 100) u117 117),Z654,Z654⟩,⟨(R (R Z1605 u91 91) u127 127),Z5829,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2668,(R Z6840 u28 28),Z2668,Z2668⟩,⟨(R Z4300 u117 117),(R Z7693 u28 28),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩,⟨⟨Z864,(R Z5378 u117 117),Z864,Z864⟩,⟨Z1821,Z6116,Z1821,Z1821⟩,⟨(R u121 Z2953 121),Z6952,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R (R Z5419 u91 91) u100 100),Z915,Z915⟩,⟨Z1897,Z6212,Z1897,Z1897⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7020 u116 116),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),Z5544,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2187 u110 110),Z6500,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3500,(R Z7256 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z405 1),Z5015,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1328,(R Z5695 u100 100),Z1328,Z1328⟩,⟨Z2507,Z6752,Z2507,Z2507⟩,⟨(R (R Z4024 u12 12) u76 76),Z7532,(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z723 7),Z5300,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),Z5866,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2809 126),Z6866,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4402,(R (R Z7757 u28 28) u116 116),Z4402,Z4402⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4791 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1007 84),(R Z5441 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1960,(R (R Z6288 u77 77) u116 116),Z1960,Z1960⟩,⟨Z3318,(R Z7072 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z292,(R (R (R Z4879 u12 12) u76 76) u117 117),Z292,Z292⟩,⟨(R u71 Z1165 71),Z5584,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z6576,Z2254,Z2254⟩,⟨Z3610,(R Z7304 u77 77),Z3610,Z3610⟩⟩,⟨⟨Z484,Z5200,Z484,Z484⟩,⟨Z1459,(R Z5739 u117 117),Z1459,Z1459⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6785,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4072,(R Z7594 u28 28),Z4072,Z4072⟩⟩,⟨⟨Z787,Z5334,Z787,Z787⟩,⟨Z1724,Z6002,Z1724,Z1724⟩,⟨Z2837,Z6890,Z2837,Z2837⟩,⟨(R Z4506 u100 100),Z7791,(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1041,(R Z5481 u91 91),Z1041,Z1041⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6356,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z3373,Z7122,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),Z5630,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6644,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3668,(R (R Z7381 u77 77) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5227,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1559,Z5780,Z1559,Z1559⟩,⟨Z2632,(R Z6816 u116 116),Z2632,Z2632⟩,⟨Z4244,(R Z7641 u116 116),Z4244,Z4244⟩⟩,⟨⟨(R u1 Z825 1),(R Z5361 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,(R Z6064 u28 28),Z1763,Z1763⟩,⟨(R u104 Z2907 104),(R Z6925 u77 77),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨Z4665,(R Z7832 u116 116),Z4665,Z4665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4828 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5506 u91 91),Z1082,Z1082⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨Z3425,(R (R Z7178 u28 28) u77 77),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),(R Z4953 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5664 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6719,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨(R (R Z3988 u12 12) u76 76),Z7468,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5270,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5838,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2674,(R Z6845 u28 28),Z2674,Z2674⟩,⟨Z4308,(R Z7737 u28 28),Z4308,Z4308⟩⟩,⟨⟨(R Z887 u20 20),Z5391,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1828,Z6138,Z1828,Z1828⟩,⟨(R u121 Z2957 121),Z6973,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4737 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4777 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R Z5425 u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z6236 u77 77),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7044,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z261,(R (R Z4854 u12 12) u76 76),Z261,Z261⟩,⟨(R u7 Z1135 7),Z5559,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2198 43),Z6524,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3506,(R Z7263 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z427 65),Z5036,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u94 94),(R Z5700 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 Z2524 57),Z6758,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R (R Z4031 u12 12) u76 76),(R Z7550 u116 116),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z740 71),Z5305,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5960,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2816 126),(R Z6872 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4412,(R (R Z7766 u28 28) u116 116),Z4412,Z4412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1017 84),(R (R Z5448 u91 91) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1969,Z6304,Z1969,Z1969⟩,⟨Z3322,Z7078,Z3322,Z3322⟩⟩,⟨⟨Z296,(R (R Z4884 u12 12) u76 76),Z296,Z296⟩,⟨(R u71 Z1172 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6596 u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3633,(R Z7320 u77 77),Z3633,Z3633⟩⟩,⟨⟨(R Z488 u76 76),Z5206,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5761,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2607 u116 116),(R Z6791 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4104,Z7601,Z4104,Z4104⟩⟩,⟨⟨Z799,Z5342,Z799,Z799⟩,⟨Z1736,Z6016,Z1736,Z1736⟩,⟨Z2858,Z6894,Z2858,Z2858⟩,⟨Z4543,Z7795,Z4543,Z4543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,(R Z5485 u91 91),Z1049,Z1049⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6376,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3382,(R (R Z7135 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),Z4926,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),Z5640,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2347 u77 77),Z6664,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3823,(R Z7413 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z615,Z5237,Z615,Z615⟩,⟨Z1574,Z5818,Z1574,Z1574⟩,⟨Z2658,Z6822,Z2658,Z2658⟩,⟨Z4260,(R (R Z7650 u28 28) u116 116),Z4260,Z4260⟩⟩,⟨⟨(R u65 Z843 65),Z5367,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z6076,Z1771,Z1771⟩,⟨(R u57 Z2945 57),Z6934,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4683,(R Z7849 u116 116),Z4683,Z4683⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4833 u12 12) u76 76),Z141,Z141⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5513,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6448,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3443,(R (R Z7186 u77 77) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4961 u91 91),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1271 121),(R Z5669 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩,⟨(R (R Z3996 u12 12) u76 76),(R Z7477 u116 116),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5275,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1637,Z5844,Z1637,Z1637⟩,⟨Z2683,Z6850,Z2683,Z2683⟩,⟨(R Z4332 u91 91),(R Z7741 u28 28),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩,⟨⟨(R u84 Z894 84),Z5395,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1838,Z6168,Z1838,Z1838⟩,⟨(R u121 Z2961 121),Z6983,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4781 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),(R Z5429 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6252 u77 77),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7056 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z268,(R (R Z4862 u12 12) u76 76),Z268,Z268⟩,⟨(R u7 Z1143 7),(R Z5568 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,(R Z6540 u28 28),Z2242,Z2242⟩,⟨Z3522,(R Z7276 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z450,Z5045,Z450,Z450⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z5710,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u121 Z2542 121),(R Z6764 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4040 u12 12) u76 76),(R Z7578 u28 28),(R (R Z4040 u12 12) u76 76),(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨(R Z754 u77 77),(R Z5316 u91 91),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u65 Z1701 65),Z5972,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2826,(R Z6881 u116 116),Z2826,Z2826⟩,⟨Z4452,Z7773,Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5457 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6320,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4889 u12 12) u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1197,Z5609,Z1197,Z1197⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6608,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3644,(R Z7334 u77 77),Z3644,Z3644⟩⟩,⟨⟨(R Z492 u76 76),(R Z5212 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1496 u77 77) u94 94),Z5766,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R Z2612 u116 116),Z6803,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4197,Z7612,Z4197,Z4197⟩⟩,⟨⟨(R Z806 u76 76),Z5350,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1755,Z6032,Z1755,Z1755⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6899 u116 116),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4632,(R Z7801 u116 116),Z4632,Z4632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4819 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R Z5492 u91 91),Z1070,Z1070⟩,⟨(R u57 Z2091 57),Z6400,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3388,Z7154,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z330 71),Z4932,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1225 84),Z5645,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6704 u116 116),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3866,(R Z7442 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z623,Z5245,Z623,Z623⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5824 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2663 u116 116),Z6833,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4284,(R Z7658 u116 116),Z4284,Z4284⟩⟩,⟨⟨(R u65 Z851 65),Z5374,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6100,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2949 121),Z6942,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4700⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4838 u12 12) u76 76) u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1109,Z5518,Z1109,Z1109⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6464,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3469,Z7244,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z368 71),Z4971,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,(R Z5685 u100 100),Z1288,Z1288⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6733,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4005 u12 12) u76 76),Z7505,(R (R Z4005 u12 12) u76 76),(R (R Z4005 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5288 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5853 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2731,Z6855,Z2731,Z2731⟩,⟨(R (R Z4356 u91 91) u117 117),(R (R Z7746 u28 28) u116 116),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨(R u84 Z902 84),Z5400,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1874,Z6184,Z1874,Z1874⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6994 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R Z5413 u117 117),Z907,Z907⟩,⟨Z1893,Z6204,Z1893,Z1893⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7006,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5527 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u110 110),(R Z6488 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3489,(R Z7253 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z392 1),(R Z4994 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5691 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2489 104),Z6745,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨(R (R Z4018 u12 12) u76 76),(R Z7520 u116 116),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z719 7),Z5296,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z5860,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6861 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4390,(R (R Z7752 u28 28) u116 116),Z4390,Z4390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),(R Z5437 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1953 104),(R Z6268 u77 77),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z7064 u77 77),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z288,(R (R Z4876 u12 12) u76 76),Z288,Z288⟩,⟨(R u71 Z1158 71),Z5578,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2248 43),(R (R Z6564 u28 28) u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3548,(R Z7300 u77 77),Z3548,Z3548⟩⟩,⟨⟨Z473,(R Z5196 u100 100),Z473,Z473⟩,⟨(R u84 Z1438 84),Z5735,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2576,(R Z6775 u77 77),Z2576,Z2576⟩,⟨Z4060,(R Z7590 u28 28),Z4060,Z4060⟩⟩,⟨⟨Z782,Z5327,Z782,Z782⟩,⟨Z1713,(R Z5992 u28 28),Z1713,Z1713⟩,⟨Z2831,Z6887,Z2831,Z2831⟩,⟨(R Z4476 u100 100),Z7781,(R Z4476 u100 100),(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,(R (R Z5469 u91 91) u117 117),Z1027,Z1027⟩,⟨(R u104 Z2071 104),(R Z6344 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3357,Z7111,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4895 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1206,Z5627,Z1206,Z1206⟩,⟨Z2313,Z6632,Z2313,Z2313⟩,⟨Z3663,(R Z7363 u77 77),Z3663,Z3663⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5220 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1555,Z5776,Z1555,Z1555⟩,⟨Z2623,Z6810,Z2623,Z2623⟩,⟨Z4236,Z7627,Z4236,Z4236⟩⟩,⟨⟨(R u1 Z814 1),(R Z5358 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),Z6052,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6920 u77 77),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨Z4643,Z7827,Z4643,Z4643⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4824 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5500 u91 91),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z6416,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3420,(R Z7168 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z337 7),Z4946,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5656 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z6715 u77 77),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨(R (R Z3976 u12 12) u76 76),Z7461,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨Z657,Z5263,Z657,Z657⟩,⟨Z1606,(R Z5832 u117 117),Z1606,Z1606⟩,⟨Z2669,(R Z6841 u28 28),Z2669,Z2669⟩,⟨Z4302,Z7701,Z4302,Z4302⟩⟩,⟨⟨Z869,Z5379,Z869,Z869⟩,⟨Z1822,Z6120,Z1822,Z1822⟩,⟨(R u121 Z2954 121),(R Z6957 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4773 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5420 u91 91),Z917,Z917⟩,⟨Z1902,Z6224,Z1902,Z1902⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7037 u77 77),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4849 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),Z5545,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u110 110),Z6504,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3501,Z7258,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z415 65),(R Z5017 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),(R Z5696 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2509 57),Z6753,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4026 u12 12) u76 76),Z7533,(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z725 7),Z5301,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),(R Z5869 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2812 126),(R Z6867 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4404,(R Z7763 u28 28),Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4792 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1008 84),(R (R Z5443 u91 91) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1962 104),(R Z6292 u77 77),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3319,Z7073,Z3319,Z3319⟩⟩,⟨⟨Z293,(R (R Z4880 u12 12) u76 76),Z293,Z293⟩,⟨(R u71 Z1167 71),(R Z5588 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,Z6580,Z2256,Z2256⟩,⟨Z3611,(R (R Z7305 u77 77) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z485,Z5201,Z485,Z485⟩,⟨Z1461,Z5741,Z1461,Z1461⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6786,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4076 u100 100),(R (R Z7595 u28 28) u116 116),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨Z788,(R Z5336 u117 117),Z788,Z788⟩,⟨Z1726,Z6004,Z1726,Z1726⟩,⟨(R u63 Z2839 63),(R Z6891 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4531,(R Z7792 u116 116),Z4531,Z4531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R Z5482 u91 91),Z1044,Z1044⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6360,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3375,(R Z7128 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4901 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,(R Z5634 u117 117),Z1212,Z1212⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6646 u116 116),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3670,(R (R Z7393 u77 77) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z605,(R Z5231 u117 117),Z605,Z605⟩,⟨(R u63 Z1560 63),(R Z5783 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2634 u59 59) u179 179),Z6817,(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩,⟨Z4246,(R Z7643 u28 28),Z4246,Z4246⟩⟩,⟨⟨(R u1 Z828 1),Z5363,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1764 u100 100),Z6068,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u104 Z2914 104),(R Z6926 u77 77),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨Z4666,(R Z7838 u116 116),Z4666,Z4666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4830 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5509 u100 100),Z1088,Z1088⟩,⟨Z2140,Z6436,Z2140,Z2140⟩,⟨Z3427,(R Z7179 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4954 u91 91) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),(R Z5665 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6720,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),Z7470,(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩,⟨⟨Z689,Z5271,Z689,Z689⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5839 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2677,(R (R Z6846 u28 28) u116 116),Z2677,Z2677⟩,⟨(R Z4316 u91 91),(R Z7738 u28 28),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨(R Z888 u20 20),Z5392,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1832,Z6144,Z1832,Z1832⟩,⟨(R u121 Z2958 121),Z6975,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4778 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z5426 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6240 u77 77),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R Z3120 u128 128),Z7046,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z263,(R (R Z4857 u12 12) u76 76),Z263,Z263⟩,⟨(R u7 Z1137 7),Z5561,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2202 43),(R Z6528 u116 116),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3517,(R Z7270 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z428 65),(R Z5038 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R (R Z5702 u100 100) u117 117),Z1352,Z1352⟩,⟨(R u57 Z2525 57),Z6760,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R (R Z4032 u12 12) u76 76),(R Z7568 u28 28),(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5307 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5962,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),Z6878,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4416,(R Z7767 u28 28),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4796 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5450 u91 91) u100 100) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1975 u110 110),Z6308,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3323,Z7079,Z3323,Z3323⟩⟩,⟨⟨Z297,(R (R (R Z4885 u12 12) u76 76) u117 117),Z297,Z297⟩,⟨(R u71 Z1174 71),Z5600,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6600,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3635,(R (R Z7322 u28 28) u77 77),Z3635,Z3635⟩⟩,⟨⟨(R Z489 u76 76),(R Z5209 u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5762,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2608 u116 116),Z6794,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4108 u117 117),Z7602,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z800,Z5344,Z800,Z800⟩,⟨Z1743,Z6020,Z1743,Z1743⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6895,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z4548,(R Z7796 u116 116),Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4815 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R Z5486 u91 91),Z1051,Z1051⟩,⟨Z2083,Z6380,Z2083,Z2083⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z325 71),Z4927,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1221 84),Z5641,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2401,(R Z6668 u116 116),Z2401,Z2401⟩,⟨Z3824,Z7416,Z3824,Z3824⟩⟩,⟨⟨Z618,Z5239,Z618,Z618⟩,⟨Z1581,(R Z5819 u117 117),Z1581,Z1581⟩,⟨(R Z2660 u116 116),Z6826,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4264,Z7653,Z4264,Z4264⟩⟩,⟨⟨(R u65 Z845 65),(R Z5369 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u43 Z1773 43),Z6080,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u57 Z2946 57),Z6937,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4686⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4834 u12 12) u76 76) u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1103,Z5515,Z1103,Z1103⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6452,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3445,Z7195,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z365 71),Z4966,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5670 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2461,Z6728,Z2461,Z2461⟩,⟨(R (R Z4000 u12 12) u76 76),(R Z7486 u116 116),(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5285,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1638,(R Z5847 u117 117),Z1638,Z1638⟩,⟨(R Z2688 u20 20),Z6852,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4350 u91 91),(R Z7742 u28 28),(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩,⟨⟨Z897,Z5397,Z897,Z897⟩,⟨(R (R Z1840 u40 40) u164 164),(R Z6172 u77 77),(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,⟨(R u121 Z2962 121),Z6985,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4782 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R (R Z5431 u91 91) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z6256 u28 28) u77 77),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3197 126),(R Z7057 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z269,(R (R Z4863 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1145 7),(R Z5573 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2243 43),(R Z6544 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3524,(R Z7281 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z459,(R Z5047 u117 117),Z459,Z459⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z5711,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u121 Z2547 121),(R Z6768 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4042 u12 12) u76 76),Z7584,(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨Z758,(R Z5319 u91 91),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5976,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2827 63),(R Z6883 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4456 u117 117),(R Z7774 u116 116),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5462 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),Z6322,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,Z7095,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1198,Z5611,Z1198,Z1198⟩,⟨(R (R Z2294 u76 76) u100 100),Z6614,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3645,(R (R Z7353 u28 28) u77 77),Z3645,Z3645⟩⟩,⟨⟨Z493,(R Z5214 u91 91),Z493,Z493⟩,⟨(R (R Z1497 u77 77) u94 94),Z5768,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2613,Z6806,Z2613,Z2613⟩,⟨Z4200,Z7615,Z4200,Z4200⟩⟩,⟨⟨(R Z807 u76 76),(R Z5352 u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1756,Z6036,Z1756,Z1756⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6900,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R Z4634 u117 117),(R Z7813 u116 116),(R Z4634 u117 117),(R Z4634 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4820 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R (R Z5495 u91 91) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2093 57),Z6404,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3390,Z7155,Z3390,Z3390⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4933 u117 117),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u84 Z1226 84),(R Z5647 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u63 Z2411 63),Z6708,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3868,(R Z7444 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z625,(R Z5247 u100 100),Z625,Z625⟩,⟨(R (R Z1602 u91 91) u127 127),Z5825,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2664 u116 116),Z6835,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4290,Z7659,Z4290,Z4290⟩⟩,⟨⟨(R u65 Z853 65),Z5375,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6104,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2950 121),Z6943,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4704⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4839 u12 12) u76 76) u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1112,Z5519,Z1112,Z1112⟩,⟨Z2164,Z6468,Z2164,Z2164⟩,⟨Z3470,(R Z7248 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4975 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1296,(R Z5687 u100 100),Z1296,Z1296⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z6738 u28 28),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,⟨(R (R Z4006 u12 12) u76 76),Z7506,(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z710 7),Z5289,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5854,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2732,Z6856,Z2732,Z2732⟩,⟨(R Z4364 u91 91),(R Z7747 u28 28),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩,⟨⟨(R u84 Z903 84),Z5401,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1876,Z6188,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6999 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35152 ok35152)
