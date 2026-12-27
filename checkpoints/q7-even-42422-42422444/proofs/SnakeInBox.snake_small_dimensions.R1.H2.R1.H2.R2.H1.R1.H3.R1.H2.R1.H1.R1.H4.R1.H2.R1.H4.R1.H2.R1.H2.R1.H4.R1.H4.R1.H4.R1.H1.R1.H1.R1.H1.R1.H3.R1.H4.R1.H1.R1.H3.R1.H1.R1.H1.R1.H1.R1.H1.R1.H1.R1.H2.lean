import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27475 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080969471201902632) (lf 155653) (lf 155653)) (node (lf 3288719403) (lf 15033417786) (lf 3288719403) (lf 3288719403)) (node (lf 122610245066907) (lf 1130500274633703462) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178833) (lf 7969759143044550311974) (lf 3178833) (lf 3178833))) (node (node (lf 112711552835717) (lf 8855301941074556616748) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228341787) (lf 1008923978502946900) (lf 4228341787) (lf 4228341787)) (node (lf 15504007335) (lf 1130534361910591562) (lf 15504007335) (lf 15504007335)) (lf 1116978478555529244)) (node (node (lf 101165137297544) (lf 1026932871938015284) (lf 101165137297544) (lf 101165137297544)) (node (lf 117111747289221) (lf 1130514566271811592) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859795) (lf 909828288926007304) (lf 1859795) (lf 1859795)) (lf 774704901304713244)) (node (node (lf 29140078370853) (lf 7896125297933001785398) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698586323) (lf 137998776188950) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 972858889278636052) (lf 3260685) (lf 3260685)) (lf 954848891365916700))) (node (node (node (lf 1597579) (lf 119855223881768) (lf 1597579) (lf 1597579)) (node (lf 62126769446957) (lf 8412634137495366893632) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825364451415) (lf 1130511270018580522) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342687) (lf 1071947978161831974) (lf 3342687) (lf 3342687))) (node (node (lf 1695903) (lf 1026943871886327852) (lf 1695903) (lf 1695903)) (node (lf 35738356244535) (lf 1117010363788755030) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545428901930) (lf 6124985639985762959368) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 126452897726516)) (node (node (lf 981871590655615114) (lf 1026938369496236084) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 581641) (lf 134702523580428) (lf 581641) (lf 581641)) (node (lf 7986667575) (lf 6124985642184786214924) (lf 7986667575) (lf 7986667575)) (lf 963856087936040988)) (node (node (lf 56628003282983) (lf 1035927976967716918) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510330671253) (lf 1130507970409906202) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293463) (lf 738675003700281370) (lf 3293463) (lf 3293463)) (lf 1080949679992946716))) (node (node (node (lf 9463472261) (lf 864785690750517292) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 981890280339488832) (lf 3959873587) (lf 3959873587)) (node (lf 123710025212121) (lf 1130525564072607792) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244399) (lf 972885277557702724) (lf 3244399) (lf 3244399))) (node (node (lf 14161240211) (lf 954863182198259764) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 1117019166458445926) (lf 1581121) (lf 1581121)) (node (lf 13503584177088541573166) (lf 7969669054559328321544) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 123158188318784)) (node (node (lf 990878240020267148) (lf 136354475212852) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8043708269824413548682) (lf 1130494775867523092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056429) (lf 7453223273088327909388) (lf 2056429) (lf 2056429)) (lf 963856087936090140)) (node (node (lf 1333091880732508196) (lf 981896874993221690) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 135804653084887) (lf 16443179040) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309863) (lf 91264163037216) (lf 3309863) (lf 3309863)) (lf 94565113888808))) (node (node (node (lf 1155211) (lf 981879282807029804) (lf 1155211) (lf 1155211)) (node (lf 11437512780695877238806) (lf 9150539935839179931724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876069) (lf 1130522266477199422) (lf 1876069) (lf 1876069)) (lf 3473785)) (node (node (lf 12282159251) (lf 8456192052) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 1103472077786349576) (lf 14161633475) (lf 14161633475)) (node (lf 974947) (lf 828753600028393480) (lf 974947) (lf 974947)) (lf 136354475335800)) (node (node (lf 3422855203) (lf 963870381587251254) (lf 3422855203) (lf 3422855203)) (node (lf 1062970472097464460) (lf 1130534358286712852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3260675) (lf 738671705165398036) (lf 3260675) (lf 3260675)) (lf 8855301932278463594524)) (node (node (lf 3288703019) (lf 1035945568885194810) (lf 3288703019) (lf 3288703019)) (node (lf 14564384981) (lf 1130500274499485732) (lf 14564384981) (lf 14564384981)) (node (lf 3391803) (lf 7969786163542802956324) (lf 3391803) (lf 3391803)) (lf 1026920777309929512)))) (node (node (node (node (lf 548883) (lf 963886874261880872) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 126450951569466) (lf 3154468903) (lf 3154468903)) (node (lf 9224362949183415074970) (lf 1130511269750145062) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342673) (lf 855785095410728998) (lf 3342673) (lf 3342673))) (node (node (lf 7527046280383705464964) (lf 1008918478260371500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11584834533905444192282) (lf 123159530258516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16175128805) (lf 5460866824533992112136) (lf 16175128805) (lf 16175128805)) (lf 105562176487464)) (node (node (lf 118759605043336) (lf 1117004865827602484) (lf 118759605043336) (lf 118759605043336)) (node (lf 954875284410613892) (lf 1130525561388253192) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2040053) (lf 855758700689211400) (lf 2040053) (lf 2040053)) (lf 7527046286976412385308)) (node (node (lf 88253503491431971867082756) (lf 918834387998048310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698569923) (lf 1130525562327777302) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 82468069965846) (lf 3244303) (lf 3244303)) (lf 8486484144393913319452))) (node (node (node (lf 7158066364012550996100) (lf 1117018059967332392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124835161333678124) (lf 1008922877649125440) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123710025195735) (lf 1103500667370799146) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424613) (lf 1071950177185087530) (lf 3424613) (lf 3424613))) (node (node (lf 11879456905) (lf 1026915281496997932) (lf 11879456905) (lf 11879456905)) (node (lf 34638576148527) (lf 1117015867520909402) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175177933) (lf 7231790284410349322248) (lf 16175177933) (lf 16175177933)) (lf 136348770959412)) (node (node (lf 18143888236565) (lf 117656200593460) (lf 18143888236565) (lf 18143888236565)) (node (lf 729097) (lf 134699570216972) (lf 729097) (lf 729097)) (node (lf 16577781975) (lf 675616914617319436) (lf 16577781975) (lf 16577781975)) (lf 1035913683047710748)) (node (node (lf 10847144912192706764834) (lf 1116992771602710582) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 9003002017000365523092) (lf 1130514567479771162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277083) (lf 972862187813208090) (lf 3277083) (lf 3277083)) (lf 1116978477951549468))) (node (node (node (lf 10000375941) (lf 981879282806980652) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 1080987068757049408) (lf 12282388627) (lf 12282388627)) (node (lf 15101313240) (lf 134703329247300) (lf 15101313240) (lf 15101313240)) (node (lf 3441009) (lf 1071967769371164742) (lf 3441009) (lf 3441009))) (node (node (lf 10182981046450943836164) (lf 100064014286900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691389105) (lf 136354475262072) (lf 106115691389105) (lf 106115691389105)) (node (lf 16108085478) (lf 7231817306008113594376) (lf 16108085478) (lf 16108085478)) (lf 981902375571374166)) (node (node (lf 14966579355) (lf 1117018059967332404) (lf 14966579355) (lf 14966579355)) (node (lf 981897982089117834) (lf 1130500273425743892) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941725) (lf 882806691430170636) (lf 1941725) (lf 1941725)) (lf 1035913683047759900)) (node (node (lf 58827831877675) (lf 1117004865827602490) (lf 58827831877675) (lf 58827831877675)) (node (lf 999917878962176150) (lf 138001863180320) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244331) (lf 972881979022753824) (lf 3244331) (lf 3244331)) (lf 3892740136))) (node (node (node (lf 1155085) (lf 94565114003500) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 981896876067078220) (lf 105015642742935) (lf 105015642742935)) (node (lf 195719848296484) (lf 138001863196740) (lf 195719848296484) (lf 195719848296484)) (lf 3416479)) (node (node (lf 14429905047) (lf 981890277923356724) (lf 14429905047) (lf 14429905047)) (node (lf 5167947843) (lf 1103475376321282056) (lf 5167947843) (lf 5167947843)) (node (lf 1666396739890462770) (lf 7969741112153366380552) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 774704900767809564)) (node (node (lf 3422904355) (lf 1035927976698921014) (lf 3422904355) (lf 3422904355)) (node (lf 16040714443) (lf 1103472078725873686) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 6272631656766815633428) (lf 3449251) (lf 3449251)) (lf 7896125283639350624284)) (node (node (lf 26941055082509) (lf 123159932780602) (lf 26941055082509) (lf 26941055082509)) (node (lf 136904298930389) (lf 1103489671851704356) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 855774093852000292) (lf 3350935) (lf 3350935)) (lf 119852807700520)))) (node (node (node (node (lf 1138821) (lf 981902372551442472) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 131948912394298) (lf 7449468967) (lf 7449468967)) (node (lf 14832853149) (lf 1103500667102363686) (lf 14832853149) (lf 14832853149)) (node (lf 3473749) (lf 972878685722574886) (lf 3473749) (lf 3473749))) (node (node (lf 1187979) (lf 954857687458938924) (lf 1187979) (lf 1187979)) (node (lf 483357) (lf 9150611997831264501844) (lf 483357) (lf 483357)) (node (lf 136355549855972) (lf 6124949611188743929864) (lf 136355549855972) (lf 136355549855972)) (lf 94567328596012)) (node (node (lf 50031738707987) (lf 123159530078260) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026937276964839556) (lf 1130485979237498892) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8523817079) (lf 8191237149027105013768) (lf 8523817079) (lf 8523817079)) (lf 8412490002516081475612)) (node (node (lf 94569074278532) (lf 1008926175512969270) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522516036) (lf 1130493676758532122) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178773) (lf 747680006213517334) (lf 3178773) (lf 3178773)) (lf 1026943870812586012))) (node (node (node (lf 2483101701) (lf 1117019159478976552) (lf 2483101701) (lf 2483101701)) (node (lf 132503030833297) (lf 954868682575216704) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025162911) (lf 1130534359763107882) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359079) (lf 909823886718713904) (lf 3359079) (lf 3359079))) (node (node (lf 1812111379) (lf 1116987273641803820) (lf 1812111379) (lf 1812111379)) (node (lf 11732696719620923932718) (lf 8855473103149164445786) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15906480301) (lf 8781316786604770230280) (lf 15906480301) (lf 15906480301)) (lf 1026920779659116598)) (node (node (lf 18143888187405) (lf 119853881704500) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829040083011) (lf 1130525561656688652) (lf 58829040083011) (lf 58829040083011)) (node (lf 206716307161176) (lf 693631313126834188) (lf 206716307161176) (lf 206716307161176)) (lf 85770363109404)) (node (node (lf 100066766635142) (lf 981890277923356730) (lf 100066766635142) (lf 100066766635142)) (node (lf 52232775720983) (lf 1130534358689366042) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277089) (lf 7969759136447480545306) (lf 3277089) (lf 3277089)) (lf 864785690750451752))) (node (node (node (lf 13221666949) (lf 1080958476085526572) (lf 13221666949) (lf 13221666949)) (node (lf 1387137825643986964) (lf 1035933474525855808) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181475939) (lf 134704671424600) (lf 7181475939) (lf 7181475939)) (lf 3391859)) (node (node (lf 14295474325) (lf 117653516009524) (lf 14295474325) (lf 14295474325)) (node (lf 12953567408) (lf 1103463281693196296) (lf 12953567408) (lf 12953567408)) (node (lf 1974385) (lf 74771488571400) (lf 1974385) (lf 1974385)) (lf 123159933149274)) (node (node (lf 999903581552459926) (lf 131948912394292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5167947789) (lf 1130507970007253012) (lf 5167947789) (lf 5167947789)) (node (lf 1720444884563640382) (lf 855760899712466956) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 85770363158556)) (node (node (lf 10994736874783114616866) (lf 1035944469373550650) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1108007568553951382) (lf 134704670638112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244337) (lf 828753601907441700) (lf 3244337) (lf 3244337)) (lf 119852807651368))) (node (node (node (lf 1207006484530044932) (lf 7527136367765052981292) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9076653868811560468630) (lf 1026943874033811532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003074083391570215076) (lf 134703730999366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441023)) (node (node (lf 14563860629) (lf 105560230330420) (lf 14563860629) (lf 14563860629)) (node (lf 5704884293) (lf 134702523547656) (lf 5704884293) (lf 5704884293)) (node (lf 2007251) (lf 7969759126551875895304) (lf 2007251) (lf 2007251)) (lf 918820090991149084)) (node (node (lf 15235063971) (lf 7527136373262611120182) (lf 15235063971) (lf 15235063971)) (node (lf 22549495884) (lf 1103475377260806166) (lf 22549495884) (lf 22549495884)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761)) (lf 918820093004709916)) (node (node (lf 95119232770189) (lf 1080983764853276730) (lf 95119232770189) (lf 95119232770189)) (node (lf 1117015867454570708) (lf 1130514568150859812) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260743) (lf 972867685371658276) (lf 3260743) (lf 3260743)) (lf 7114014760)))) (node (node (node (node (lf 1204359) (lf 1117010363385823272) (lf 1204359) (lf 1204359)) (node (lf 62125695688745) (lf 136347898544186) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804045) (lf 1130500274902138922) (lf 14832804045) (lf 14832804045)) (node (lf 3391835) (lf 882796791127900198) (lf 3391835) (lf 3391835))) (node (node (lf 1302667) (lf 963864886713696300) (lf 1302667) (lf 1302667)) (node (lf 434221) (lf 1117015867252473942) (lf 434221) (lf 434221)) (node (lf 16644964580) (lf 5534689829625983565832) (lf 16644964580) (lf 16644964580)) (lf 100064618266676)) (node (node (lf 1270064576834265106) (lf 1117009263874179124) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 581701) (lf 1130493675819008012) (lf 581701) (lf 581701)) (node (lf 8523800679) (lf 999873890375745544) (lf 8523800679) (lf 8523800679)) (lf 85765799706652)) (node (node (lf 125355869642884) (lf 123157516992566) (lf 125355869642884) (lf 125355869642884)) (node (lf 1531272257522401300) (lf 1130496975293464602) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162391) (lf 999900282413105174) (lf 3162391) (lf 3162391)) (lf 123155772325916))) (node (node (node (lf 4630618117) (lf 131949851967528) (lf 4630618117) (lf 4630618117)) (node (lf 131953275011216) (lf 1008926176184057920) (lf 131953275011216) (lf 131953275011216)) (node (lf 1008928926708973726) (lf 138000521019440) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391851) (lf 122058139484230) (lf 3391851) (lf 3391851))) (node (node (lf 5570256915) (lf 1116987274044571692) (lf 5570256915) (lf 5570256915)) (node (lf 105565935550622) (lf 119855224012890) (lf 105565935550622) (lf 105565935550622)) (node (lf 69826572574823) (lf 6493929528659879837704) (lf 69826572574823) (lf 69826572574823)) (lf 9329000506)) (node (node (lf 121506572181645) (lf 125359358771252) (lf 121506572181645) (lf 121506572181645)) (node (lf 1486246156249423938) (lf 137998641659924) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 16712130777) (lf 747674506507845644) (lf 16712130777) (lf 16712130777)) (lf 1008906382558543900)) (node (node (lf 26940786663461) (lf 105560230330426) (lf 26940786663461) (lf 26940786663461)) (node (lf 65427317907479) (lf 137999849668640) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162407) (lf 1071941381092065306) (lf 3162407) (lf 3162407)) (lf 981879282806915112))) (node (node (node (lf 1368199) (lf 8412535047308448284716) (lf 1368199) (lf 1368199)) (node (lf 34638307581975) (lf 1080969472141819968) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 134702925660222) (lf 15369789635) (lf 15369789635)) (lf 3375481)) (node (node (lf 152835740327954) (lf 126450682773556) (lf 152835740327954) (lf 152835740327954)) (node (lf 5033746499) (lf 1103466580228128776) (lf 5033746499) (lf 5033746499)) (node (lf 132507192107185) (lf 7231862342004387381256) (lf 132507192107185) (lf 132507192107185)) (lf 119855828156506)) (node (node (lf 19327877153) (lf 136347898544180) (lf 19327877153) (lf 19327877153)) (node (lf 112713566560397) (lf 1103492969312894996) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195139) (lf 6051225691885624573972) (lf 3195139) (lf 3195139)) (lf 1008911880116764700)) (node (node (lf 94569476931722) (lf 116556688949306) (lf 94569476931722) (lf 94569476931722)) (node (lf 8120901719) (lf 1103473179177041956) (lf 8120901719) (lf 8120901719)) (node (lf 3522869) (lf 7010528450110397169700) (lf 3522869) (lf 3522869)) (lf 131948911951912))) (node (node (node (lf 112710479126669) (lf 1008911881190506540) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711688377) (lf 9150621000632472748108) (lf 16711688377) (lf 16711688377)) (node (lf 13208400242012121219142) (lf 134705073340486) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85771235573788)) (node (node (lf 12416360585) (lf 954875276826345524) (lf 12416360585) (lf 12416360585)) (node (lf 117111747289283) (lf 1103489669972656136) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023635) (lf 792708305905909768) (lf 2023635) (lf 2023635)) (lf 1026906483658653724)) (node (node (lf 12013887651) (lf 8486367065097252634678) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 1103486372377247766) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 101165002440724) (lf 3293449) (lf 3293449)) (lf 8043735265026314502172)) (node (node (lf 1062946280693907620) (lf 126458870415418) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1558297154224275530) (lf 1130534359360454692) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260747) (lf 8191327236412815376420) (lf 3260747) (lf 3260747)) (lf 954868679756480552))))) (node (node (node (node (node (lf 286725) (lf 105561572507688) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 125351439925306) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029675210) (lf 134702523793446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211601) (lf 828759099599880230) (lf 3211601) (lf 3211601))) (node (node (lf 112711552966797) (lf 9150449846254446313516) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959775259) (lf 981901274113589332) (lf 3959775259) (lf 3959775259)) (node (lf 16577847527) (lf 1103503968992739416) (lf 16577847527) (lf 16577847527)) (lf 1116978478823964700)) (node (node (lf 118757323341960) (lf 1035940071326974004) (lf 118757323341960) (lf 118757323341960)) (node (lf 125907840311429) (lf 1103500665089097736) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859763) (lf 972878683709308936) (lf 1859763) (lf 1859763)) (lf 6715389547731715719196)) (node (node (lf 55528357437477) (lf 8486421108292781178934) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295916739) (lf 1130514567211335702) (lf 14295916739) (lf 14295916739)) (node (lf 3326221) (lf 999880487445512212) (lf 3326221) (lf 3326221)) (lf 1008923974744850460))) (node (node (node (lf 1335443) (lf 125359358771240) (lf 1335443) (lf 1335443)) (node (lf 62126769446953) (lf 8855355995265201438784) (lf 62126769446953) (lf 62126769446953)) (node (lf 192420910940246) (lf 134701583482922) (lf 192420910940246) (lf 192420910940246)) (node (lf 3514795) (lf 8191327237512327004198) (lf 3514795) (lf 3514795))) (node (node (lf 927828394321723526) (lf 1117015864433901612) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 69823350956091) (lf 1035951074228093018) (lf 69823350956091) (lf 69823350956091)) (node (lf 1630361895557480490) (lf 6493920521460625080328) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9060565044)) (node (node (lf 981870491076804746) (lf 117654858416180) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 729157) (lf 138001058463756) (lf 729157) (lf 729157)) (node (lf 16712130791) (lf 828743704692031500) (lf 16712130791) (lf 16712130791)) (lf 981870486713958428)) (node (node (lf 56628540153895) (lf 8855473083357955145782) (lf 56628540153895) (lf 56628540153895)) (node (lf 9003002018649834406084) (lf 1130511268944838682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162395) (lf 747682203089240090) (lf 3162395) (lf 3162395)) (lf 1116978477548781596))) (node (node (node (lf 10000343173) (lf 918828887084269612) (lf 10000343173) (lf 10000343173)) (node (lf 3691405347) (lf 1026943873228505152) (lf 3691405347) (lf 3691405347)) (node (lf 123709958095064) (lf 1130534360165761072) (lf 123709958095064) (lf 123709958095064)) (node (lf 3285391) (lf 999906875724578884) (lf 3285391) (lf 3285391))) (node (node (lf 1220629) (lf 123157516566580) (lf 1220629) (lf 1220629)) (node (lf 4362592305) (lf 126458870612070) (lf 4362592305) (lf 4362592305)) (node (lf 13503584177088541540398) (lf 693629111553441800) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 123158993625164)) (node (node (lf 120956816359564) (lf 15033417780) (lf 120956816359564) (lf 120956816359564)) (node (lf 927853687049044106) (lf 1103475377126588436) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056413) (lf 828753600296828940) (lf 2056413) (lf 2056413)) (lf 981870486714007580)) (node (node (lf 1333091880732508168) (lf 123158993141818) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 122610110881943) (lf 16845832224) (lf 122610110881943) (lf 122610110881943)) (node (lf 3408169) (lf 93463186325536) (lf 3408169) (lf 3408169)) (lf 1116987273641295912))) (node (node (node (lf 1269899) (lf 123156845510700) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 8043744298613848326220) (lf 105015777091751) (lf 105015777091751)) (node (lf 195719848542276) (lf 1130525565012131902) (lf 195719848542276) (lf 195719848542276)) (lf 3506553)) (node (node (lf 14429642899) (lf 918839882200645684) (lf 14429642899) (lf 14429642899)) (node (lf 15235375299) (lf 1130493675550572552) (lf 15235375299) (lf 15235375299)) (node (lf 974931) (lf 7010510420318724866056) (lf 974931) (lf 974931)) (lf 15033491582)) (node (node (lf 2886000675) (lf 981884780365168694) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 1130488178931875862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3318163) (lf 747678904554356756) (lf 3318163) (lf 3318163)) (lf 9150449837458353291292)) (node (node (lf 26941055131661) (lf 117654858416186) (lf 26941055131661) (lf 26941055131661)) (node (lf 136904298930391) (lf 134702523777060) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244351) (lf 882806693040783396) (lf 3244351) (lf 3244351)) (lf 100064014286888)))) (node (node (node (node (lf 548899) (lf 123159530078248) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 1080990361923141690) (lf 4228243499) (lf 4228243499)) (node (lf 15101305051) (lf 134701315047462) (lf 15101305051) (lf 15101305051)) (node (lf 3375445) (lf 882806693175001126) (lf 3375445) (lf 3375445))) (node (node (lf 7527046286980976582794) (lf 1008922876306948140) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532539) (lf 1080987070099226708) (lf 532539) (lf 532539)) (node (lf 16711999717) (lf 5534653800828964536328) (lf 16711999717) (lf 16711999717)) (lf 117656804573224)) (node (node (lf 1269787) (lf 112158642372660) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 1103512759717183496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007269) (lf 7969849198544423469064) (lf 2007269) (lf 2007269)) (lf 7822194192156302082076)) (node (node (lf 88255274378863047984037892) (lf 1008922876978036790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698569875) (lf 1130534358420930582) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 6272631657866327261206) (lf 3260687) (lf 3260687)) (lf 8855419025868775440412))) (node (node (node (lf 1089541) (lf 125352782102568) (lf 1089541) (lf 1089541)) (node (lf 11216124835161333678120) (lf 8412670166292385923136) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123710025195727) (lf 1130522265135022122) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457381) (lf 101166881488944) (lf 3457381) (lf 3457381))) (node (node (lf 96766755176584) (lf 8855473077860397006892) (lf 96766755176584) (lf 96766755176584)) (node (lf 69823216705591) (lf 123159933075546) (lf 69823216705591) (lf 69823216705591)) (node (lf 16175177901) (lf 666607516339306504) (lf 16175177901) (lf 16175177901)) (lf 9060728884)) (node (node (lf 18143888236557) (lf 123159932780596) (lf 18143888236557) (lf 18143888236557)) (node (lf 1477229060987322376) (lf 137998105100300) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16577781943) (lf 6051225687487578062860) (lf 16577781943) (lf 16577781943)) (lf 85769020932124)) (node (node (lf 10847144912193109426215) (lf 918839882200645690) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 9003002018649834291348) (lf 1103500666297057306) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178785) (lf 6272631660065350516762) (lf 3178785) (lf 3178785)) (lf 94561490010152))) (node (node (node (lf 11074117765) (lf 123156845461548) (lf 11074117765) (lf 11074117765)) (node (lf 100067571941522) (lf 1117015865776078912) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101296856) (lf 16443179078) (lf 15101296856) (lf 15101296856)) (node (lf 3457393) (lf 8781650096957661364312) (lf 3457393) (lf 3457393))) (node (node (lf 10537312403) (lf 105557411708980) (lf 10537312403) (lf 10537312403)) (node (lf 106115624272048) (lf 136347898544234) (lf 106115624272048) (lf 106115624272048)) (node (lf 16108085454) (lf 693629114103578632) (lf 16108085454) (lf 16108085454)) (lf 123159664713814)) (node (node (lf 12819095703) (lf 125352782102580) (lf 12819095703) (lf 12819095703)) (node (lf 1679437) (lf 134702523645972) (lf 1679437) (lf 1679437)) (node (lf 137455329968348) (lf 101164465569804) (lf 137455329968348) (lf 137455329968348)) (lf 85769020981276)) (node (node (lf 58827831894059) (lf 112158642372666) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571222) (lf 16442245152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260715) (lf 107756837699616) (lf 3260715) (lf 3260715)) (lf 105557411659816))) (node (node (node (lf 42334217805837) (lf 1080958476085575724) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 8855419052257054507084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789637) (lf 1103500669115629636) (lf 15369789637) (lf 15369789637)) (lf 3359103)) (node (node (lf 7896026205551422750854) (lf 123158187737140) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5704818755) (lf 1130496974085505032) (lf 5704818755) (lf 5704818755)) (node (lf 2023669) (lf 8191102041038283653128) (lf 2023669) (lf 2023669)) (lf 85765396955164)) (node (node (lf 11208532131) (lf 100062672142390) (lf 11208532131) (lf 11208532131)) (node (lf 16040845519) (lf 1130493676490096662) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 7010501419716539875348) (lf 3482023) (lf 3482023)) (lf 8043699236229295472668)) (node (node (lf 3020201997) (lf 1026940568519524410) (lf 3020201997) (lf 3020201997)) (node (lf 15101272277) (lf 1130511269615927332) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 7969849213937586257956) (lf 3547567) (lf 3547567)) (lf 15032860712)))) (node (node (node (node (lf 1204357) (lf 123159664312360) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 136347495776314) (lf 7449600047) (lf 7449600047)) (node (lf 15101305045) (lf 1130525563401519142) (lf 15101305045) (lf 15101305045)) (node (lf 3490133) (lf 999900283486847014) (lf 3490133) (lf 3490133))) (node (node (lf 1187975) (lf 8043744281021662281772) (lf 1187975) (lf 1187975)) (node (lf 532533) (lf 8486484176279750525014) (lf 532533) (lf 532533)) (node (lf 16108011748) (lf 7231754255613330292744) (lf 16108011748) (lf 16108011748)) (lf 1116987274648551468)) (node (node (lf 1270046982634954770) (lf 1026937269984591924) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 6912925767) (lf 1130488178260787212) (lf 6912925767) (lf 6912925767)) (node (lf 8121147495) (lf 8781532959386884407304) (lf 8121147495) (lf 8121147495)) (lf 9150359765465805717532)) (node (node (lf 125355869642914) (lf 8412697182392592056374) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531272257522515988) (lf 1103473178505953306) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195157) (lf 7453250300183650320406) (lf 3195157) (lf 3195157)) (lf 1035951070067343388))) (node (node (node (lf 4630585349) (lf 131948912394280) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607889) (lf 1008923977160769600) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245099727) (lf 138001058758704) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408231) (lf 107764488126532) (lf 3408231) (lf 3408231))) (node (node (lf 1812127763) (lf 94566456573996) (lf 1812127763) (lf 1812127763)) (node (lf 11732696719620923899950) (lf 1035947769519194202) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1957999) (lf 675614713043927048) (lf 1957999) (lf 1957999)) (lf 15033524282)) (node (node (lf 2214830101) (lf 1080983764853276724) (lf 2214830101) (lf 2214830101)) (node (lf 58829979623499) (lf 1130534357749841932) (lf 58829979623499) (lf 58829979623499)) (node (lf 25233924214) (lf 7969687071156861091852) (lf 25233924214) (lf 25233924214)) (lf 819740897981153308)) (node (node (lf 126455045701766) (lf 123158187737146) (lf 126455045701766) (lf 126455045701766)) (node (lf 48934106488855) (lf 134701180551200) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293473) (lf 101165405093914) (lf 3293473) (lf 3293473)) (lf 918828887084204072))) (node (node (node (lf 13221798021) (lf 1116987273641361452) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 8855473088855513284672) (lf 1499191) (lf 1499191)) (node (lf 6778806339) (lf 138003206307928) (lf 6778806339) (lf 6778806339)) (lf 3424627)) (node (node (lf 117108525670533) (lf 119852807700532) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953518256) (lf 1130484879457419272) (lf 12953518256) (lf 12953518256)) (node (lf 7584210993) (lf 999873890375434248) (lf 7584210993) (lf 7584210993)) (lf 1035947770123173978)) (node (node (lf 158333969637404) (lf 136347495776308) (lf 158333969637404) (lf 158333969637404)) (node (lf 1495237412451287052) (lf 1103489670777962516) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1720444884563509310) (lf 882782497476739084) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 7527136358968959959068)) (node (node (lf 10994736881380318609451) (lf 116555346772026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1777753) (lf 138003205521440) (lf 1777753) (lf 1777753)) (node (lf 3260721) (lf 7010510435711887654948) (lf 3260721) (lf 3260721)) (lf 15032811560))) (node (node (node (lf 1207006484530167821) (lf 7822284272944942678060) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12953526455) (lf 1117015866581385292) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 138002265882694) (lf 1892455) (lf 1892455)) (lf 3473791)) (node (node (lf 12416376969) (lf 1080969471201902644) (lf 12416376969) (lf 12416376969)) (node (lf 6778626117) (lf 138001058430984) (lf 6778626117) (lf 6778626117)) (node (lf 2007219) (lf 8781415865796572561416) (lf 2007219) (lf 2007219)) (lf 954848888546983964)) (node (node (lf 11476983971) (lf 8043645207327418089526) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 1130496975025029142) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 747678906701889556) (lf 3211529) (lf 3211529)) (lf 9150503880653881835548)) (node (node (lf 97318390243469) (lf 1117012562409111610) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 1103500666968145956) (lf 1794139) (lf 1794139)) (node (lf 3457353) (lf 999889283538534436) (lf 3457353) (lf 3457353)) (lf 131948912001064)))) (node (node (node (node (lf 1335431) (lf 117656200593448) (lf 1335431) (lf 1335431)) (node (lf 62126769446959) (lf 7822338327135587500096) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832803997) (lf 138001058709546) (lf 14832803997) (lf 14832803997)) (node (lf 3473755) (lf 909818389160575014) (lf 3473755) (lf 3473755))) (node (node (lf 1695883) (lf 1008926174841880620) (lf 1695883) (lf 1695883)) (node (lf 434205) (lf 123159664640086) (lf 434205) (lf 434205)) (node (lf 61030076604459) (lf 5682263782215928414216) (lf 61030076604459) (lf 61030076604459)) (lf 9328607284)) (node (node (lf 120407060603027) (lf 116556688949300) (lf 120407060603027) (lf 120407060603027)) (node (lf 5973270597) (lf 1130494775330652172) (lf 5973270597) (lf 5973270597)) (node (lf 8523800631) (lf 1071931485487415304) (lf 8523800631) (lf 8523800631)) (lf 864776894657495068)) (node (node (lf 1368103) (lf 1117015865104990262) (lf 1368103) (lf 1368103)) (node (lf 121510330785989) (lf 1130500273828397082) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211543) (lf 882787995034877974) (lf 3211543) (lf 3211543)) (lf 1026906485403975708))) (node (node (node (lf 2483200005) (lf 136347898544168) (lf 2483200005) (lf 2483200005)) (node (lf 131954281685136) (lf 8412697187890150195264) (lf 131954281685136) (lf 131954281685136)) (node (lf 1008928926708908190) (lf 1130514568956166192) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3441003) (lf 999917876880851032) (lf 3441003) (lf 3441003))) (node (node (lf 10134659219) (lf 100059450884148) (lf 10134659219) (lf 10134659219)) (node (lf 12886466742) (lf 1080983765792981082) (lf 12886466742) (lf 12886466742)) (node (lf 69826438324327) (lf 828744803935240200) (lf 69826438324327) (lf 69826438324327)) (lf 136348502523962)) (node (node (lf 86321998758028) (lf 126458870415412) (lf 86321998758028) (lf 86321998758028)) (node (lf 1486246157188956235) (lf 1103472078591655956) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16711884985) (lf 101164465258508) (lf 16711884985) (lf 16711884985)) (lf 864776894657544220)) (node (node (lf 22542605918217) (lf 1080969471201902650) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511432038939215151174) (lf 134701583253536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211559) (lf 765702099425329184) (lf 3211559) (lf 3211559)) (lf 123156845396008))) (node (node (node (lf 1122313) (lf 819749698637578284) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 1116998269160849472) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369789603) (lf 138001460543550) (lf 15369789603) (lf 15369789603)) (lf 3408249)) (node (node (lf 152837887811602) (lf 7114014772) (lf 152837887811602) (lf 152837887811602)) (node (lf 13624713411) (lf 1130488177992351752) (lf 13624713411) (lf 13624713411)) (node (lf 16175194289) (lf 738665110377365512) (lf 16175194289) (lf 16175194289)) (lf 125359359058020)) (node (node (lf 1335331) (lf 864791188308705334) (lf 1335331) (lf 1335331)) (node (lf 121509793800333) (lf 1103500665894404116) (lf 121509793800333) (lf 121509793800333)) (node (lf 3219847) (lf 6125012668180596998164) (lf 3219847) (lf 3219847)) (lf 8412580074508629049372)) (node (node (lf 11476942986) (lf 981902372551442490) (lf 11476942986) (lf 11476942986)) (node (lf 8120901717) (lf 1130494776941264932) (lf 8120901717) (lf 8120901717)) (node (lf 3359031) (lf 7231889378995314442276) (lf 3359031) (lf 3359031)) (lf 136347495333928))) (node (node (node (lf 112711552868493) (lf 8412580083304722071596) (lf 112711552868493) (lf 112711552868493)) (node (lf 136352328261814) (lf 1035940072937799756) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012121219110) (lf 138003608223814) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 954848891969896476)) (node (node (lf 14563844233) (lf 963882476215304244) (lf 14563844233) (lf 14563844233)) (node (lf 125907840311491) (lf 1130511267736879112) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056419) (lf 7969786148149640167432) (lf 2056419) (lf 2056419)) (lf 85769020833820)) (node (node (lf 15235113123) (lf 864791191127326774) (lf 15235113123) (lf 15235113123)) (node (lf 5839151171) (lf 1130507970141470742) (lf 5839151171) (lf 5839151171)) (node (lf 3178765) (lf 855765297758978068) (lf 3178765) (lf 3178765)) (lf 8486457122796149047324)) (node (node (lf 1062946280693907596) (lf 15033253946) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1558297154224275482) (lf 1103475378334548006) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342667) (lf 8781623046772594769956) (lf 3342667) (lf 3342667)) (lf 963875879145439272))))) (node (node (node (node (node (lf 548869) (lf 981896874993221672) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 1117018059967332410) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956933029675162) (lf 138001058676774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244369) (lf 792724798580326438) (lf 3244369) (lf 3244369))) (node (node (lf 6346382602072256233604) (lf 864785694911365164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638576115755) (lf 9150566961834990714964) (lf 34638576115755) (lf 34638576115755)) (node (lf 16040911015) (lf 1130534362850115672) (lf 16040911015) (lf 16040911015)) (lf 94567328481320)) (node (node (lf 118759605059732) (lf 112157300195380) (lf 118759605059732) (lf 118759605059732)) (node (lf 125908377182341) (lf 1130522262853320712) (lf 125908377182341) (lf 125908377182341)) (node (lf 1728691) (lf 999900281473581064) (lf 1728691) (lf 1728691)) (lf 774704901707366428)) (node (node (lf 55528894308389) (lf 918834386655871030) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295916691) (lf 1103500666028621846) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 1071938082557181972) (lf 3162383) (lf 3162383)) (lf 9150548916650155622428))) (node (node (node (lf 1597587) (lf 15033253928) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681343016) (lf 918839885556187200) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 192422991355994) (lf 138000118366250) (lf 192422991355994) (lf 192422991355994)) (node (lf 3375461) (lf 7453340383171314171946) (lf 3375461) (lf 3375461))) (node (node (lf 9731940489) (lf 123156846067756) (lf 9731940489) (lf 9731940489)) (node (lf 35738356211759) (lf 123159932911706) (lf 35738356211759) (lf 35738356211759)) (node (lf 13355938164155175485482) (lf 828743704423596040) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9329000500)) (node (node (lf 981871590588432522) (lf 1080981565829988404) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 565257) (lf 1130507969470382092) (lf 565257) (lf 565257)) (node (lf 16712130775) (lf 666609715362562060) (lf 16712130775) (lf 16712130775)) (lf 123155771719708)) (node (node (lf 10846928735012546469922) (lf 1035927978309894198) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 9003002018649834406036) (lf 134700509741082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195163) (lf 101165404782618) (lf 3195163) (lf 3195163)) (lf 85770363551772))) (node (node (node (lf 11074084997) (lf 954857684640104492) (lf 11074084997) (lf 11074084997)) (node (lf 3691405331) (lf 1035951072483262528) (lf 3691405331) (lf 3691405331)) (node (lf 123709958095064) (lf 134702926594110) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309935) (lf 1071964470836248644) (lf 3309935) (lf 3309935))) (node (node (lf 46732801187861) (lf 1026920777309929524) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356162593) (lf 131956428636266) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507192058063) (lf 6125012661583527231496) (lf 132507192058063) (lf 132507192058063)) (lf 1117004867103031372)) (node (node (lf 10671579287) (lf 125351439925300) (lf 10671579287) (lf 10671579287)) (node (lf 981897982156300426) (lf 1130496974890811412) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007277) (lf 747674508655378444) (lf 2007277) (lf 2007277)) (lf 123155771768860)) (node (node (lf 1400875) (lf 1035940071326974010) (lf 1400875) (lf 1400875)) (node (lf 135804653068439) (lf 134702925594656) (lf 135804653068439) (lf 135804653068439)) (node (lf 3457321) (lf 972870983906312224) (lf 3457321) (lf 3457321)) (lf 94566456066088))) (node (node (node (lf 1400971) (lf 1026915279751823404) (lf 1400971) (lf 1400971)) (node (lf 105015777091735) (lf 9150548943038434689100) (lf 105015777091735) (lf 105015777091735)) (node (lf 195719848542244) (lf 1130534361105285182) (lf 195719848542244) (lf 195719848542244)) (lf 3187075)) (node (node (lf 12282224791) (lf 954868679756480564) (lf 12282224791) (lf 12282224791)) (node (lf 1017928978064244931) (lf 1103473177297993736) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 811091) (lf 7231871349203642138632) (lf 811091) (lf 811091)) (lf 1035953267681312868)) (node (node (lf 3422871587) (lf 123157516599350) (lf 3422871587) (lf 3422871587)) (node (lf 1062970472097415308) (lf 134700240994326) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3326211) (lf 101165002129428) (lf 3326211) (lf 3326211)) (lf 864776898818342940)) (node (node (lf 3020251173) (lf 1117010363385823290) (lf 3020251173) (lf 3020251173)) (node (lf 15101272279) (lf 138001058660388) (lf 15101272279) (lf 15101272279)) (node (lf 3277119) (lf 101166076182564) (lf 3277119) (lf 3277119)) (lf 105557411708968)))) (node (node (node (node (lf 1161964990027153412) (lf 1117009263874179112) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449468971) (lf 1117019159478976570) (lf 7449468971) (lf 7449468971)) (node (lf 14832853205) (lf 137999849930790) (lf 14832853205) (lf 14832853205)) (node (lf 3391829) (lf 101166210400294) (lf 3391829) (lf 3391829))) (node (node (lf 7527046286980775231620) (lf 8486457131592242069548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 483381) (lf 1117015867118256212) (lf 483381) (lf 483381)) (node (lf 16712081639) (lf 5682227753418909384712) (lf 16712081639) (lf 16712081639)) (lf 15033491496)) (node (node (lf 50029725442067) (lf 963886874261880884) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026937276495052932) (lf 1130534357481406472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007253) (lf 882780298453483528) (lf 2007253) (lf 2007253)) (lf 8043555121041219354652)) (node (node (lf 125905692565667) (lf 9150539923744552026166) (lf 125905692565667) (lf 125905692565667)) (node (lf 1744981) (lf 134700509429786) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 7010501420816051503126) (lf 3293455) (lf 3293455)) (lf 9150566931048665137180))) (node (node (node (lf 872488965) (lf 126450951569448) (lf 872488965) (lf 872488965)) (node (lf 106114751766673) (lf 954868681233039424) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025195679) (lf 1130525563669954602) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506533) (lf 855780690921766960) (lf 3506533) (lf 3506533))) (node (node (lf 1204243) (lf 9150620983040286703660) (lf 1204243) (lf 1204243)) (node (lf 69823216705583) (lf 8486529214475047567450) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906676941) (lf 7969660047360073564168) (lf 15906676941) (lf 15906676941)) (lf 963870384875814966)) (node (node (lf 2214830107) (lf 1026940568519524404) (lf 2214830107) (lf 2214830107)) (node (lf 1663051) (lf 1130514566540247052) (lf 1663051) (lf 1663051)) (node (lf 16577650871) (lf 6125012663782550487052) (lf 16577650871) (lf 16577650871)) (lf 1080949679992504348)) (node (node (lf 10847144912193109418018) (lf 954868679756480570) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1761367) (lf 1130522264061280282) (lf 1761367) (lf 1761367)) (node (lf 3211553) (lf 7010501423015074758682) (lf 3211553) (lf 3211553)) (lf 819749693805658152))) (node (node (node (lf 13221601413) (lf 1026915279751774252) (lf 13221601413) (lf 13221601413)) (node (lf 3557187621) (lf 123158188245056) (lf 3557187621) (lf 3557187621)) (node (lf 1859683) (lf 16845832262) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 117108525670547) (lf 112155286782004) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624272048) (lf 1103458883646619656) (lf 106115624272048) (lf 106115624272048)) (node (lf 131957436235982) (lf 747672307484590088) (lf 131957436235982) (lf 131957436235982)) (lf 1035945571099918422)) (node (node (lf 14966579351) (lf 126450951569460) (lf 14966579351) (lf 14966579351)) (node (lf 5167996997) (lf 138001058529300) (lf 5167996997) (lf 5167996997)) (node (lf 69826438225983) (lf 909828289194442764) (lf 69826438225983) (lf 69826438225983)) (lf 1080949679992553500)) (node (node (lf 58827831861283) (lf 981901273039798330) (lf 58827831861283) (lf 58827831861283)) (node (lf 1108004270019068054) (lf 16844898336) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178801) (lf 1071975465952673824) (lf 3178801) (lf 3178801)) (lf 112155286732840))) (node (node (node (lf 1206988891270258692) (lf 1116987273641410604) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 9076653869361651925142) (lf 9150566957436944203852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906676933) (lf 1130525565414785092) (lf 15906676933) (lf 15906676933)) (lf 3383707)) (node (node (lf 10134659209) (lf 1026926274868150324) (lf 10134659209) (lf 10134659209)) (node (lf 6778560579) (lf 1103478674856214536) (lf 6778560579) (lf 6778560579)) (node (lf 2056437) (lf 6494019600652427411464) (lf 2056437) (lf 2056437)) (lf 85765799608348)) (node (node (lf 11476967587) (lf 1116992771199549494) (lf 11476967587) (lf 11476967587)) (node (lf 130856783569098) (lf 1103473178237517846) (lf 130856783569098) (lf 130856783569098)) (node (lf 3514795) (lf 738671707447132180) (lf 3514795) (lf 3514795)) (lf 1008918477186629660)) (node (node (lf 97318390292645) (lf 1035947767908483130) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711885013) (lf 134701180829732) (lf 16711885013) (lf 16711885013)) (node (lf 3211591) (lf 882795691616272420) (lf 3211591) (lf 3211591)) (lf 125351036928040)))) (node (node (node (node (lf 1335429) (lf 1026938369496236072) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 8456585274) (lf 1450033) (lf 1450033)) (node (lf 15101305037) (lf 1103512761730449446) (lf 15101305037) (lf 15101305037)) (node (lf 3359063) (lf 855775193363628070) (lf 3359063) (lf 3359063))) (node (node (lf 1302673) (lf 1008923975818592300) (lf 1302673) (lf 1302673)) (node (lf 532525) (lf 9150566962934502342742) (lf 532525) (lf 532525)) (node (lf 16644882660) (lf 630578719320277000) (lf 16644882660) (lf 16644882660)) (lf 1116987274916986924)) (node (node (lf 1270064574820999186) (lf 116555346772020) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 56630687883331) (lf 137998104789004) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121147479) (lf 909801896486158344) (lf 8121147479) (lf 8121147479)) (lf 774704906270769180)) (node (node (lf 1026915284114751620) (lf 8486484158687564480566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544182333624451366932) (lf 1130494776270176282) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227925) (lf 792716002487304214) (lf 3227925) (lf 3227925)) (lf 1080987066341130268))) (node (node (node (lf 1409392645) (lf 136347495776296) (lf 1409392645) (lf 1409392645)) (node (lf 105564995944592) (lf 8412679173491640680512) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008928926708973774) (lf 1130507971886301232) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424615) (lf 909834889216999492) (lf 3424615) (lf 3424615))) (node (node (lf 3422740499) (lf 9150666019036560490540) (lf 3422740499) (lf 3422740499)) (node (lf 11732696719070832541742) (lf 1080983764853407834) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 62129856929895) (lf 6051207670890045292552) (lf 62129856929895) (lf 62129856929895)) (lf 126453166161978)) (node (node (lf 86322065875085) (lf 1117012562409111604) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607107) (lf 1130485979774369812) (lf 58829979607107) (lf 58829979607107)) (node (lf 206716307161176) (lf 8781343810401557757964) (lf 206716307161176) (lf 206716307161176)) (lf 7084369465202851627036)) (node (node (lf 1035927981061849222) (lf 1026926274868150330) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232641470487) (lf 137999715434528) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178789) (lf 7969849208440028119066) (lf 3178789) (lf 3178789)) (lf 954857684640038952))) (node (node (node (lf 1122439) (lf 94566456131628) (lf 1122439) (lf 1122439)) (node (lf 34638307680279) (lf 1080969471202246720) (lf 34638307680279) (lf 34638307680279)) (node (lf 7181492323) (lf 138003608961118) (lf 7181492323) (lf 7181492323)) (lf 3506547)) (node (node (lf 954848892909928580) (lf 15032860724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 1103464381204840456) (lf 1597507) (lf 1597507)) (node (lf 202317723713584) (lf 6272631650169745866760) (lf 202317723713584) (lf 202317723713584)) (lf 1035947770391609434)) (node (node (lf 19327623196) (lf 8456585268) (lf 19327623196) (lf 19327623196)) (node (lf 121509793849541) (lf 134700107087892) (lf 121509793849541) (lf 121509793849541)) (node (lf 1720444884026638398) (lf 972854491232124940) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 7822284264148849655836)) (node (node (lf 10994736881380318601250) (lf 1080980466318344250) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5973401685) (lf 138003608223776) (lf 5973401685) (lf 5973401685)) (node (lf 3309873) (lf 747687702794911780) (lf 3309873) (lf 3309873)) (lf 125351036878888))) (node (node (node (lf 9887797121271134789636) (lf 7896071249239915102252) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 136902151184567) (lf 9150611993433217990732) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808365639) (lf 134704670638150) (lf 61029808365639) (lf 61029808365639)) (lf 3539327)) (node (node (lf 14563860617) (lf 1116998268757737524) (lf 14563860617) (lf 14563860617)) (node (lf 6778691653) (lf 1103486371437723656) (lf 6778691653) (lf 6778691653)) (node (lf 2056439) (lf 828759097586614280) (lf 2056439) (lf 2056439)) (lf 981870486713860124)) (node (node (lf 12013854883) (lf 1008911881861595190) (lf 12013854883) (lf 12013854883)) (node (lf 5839167571) (lf 1130500273559961622) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 7969759133148945661972) (lf 3227913) (lf 3227913)) (lf 918820094346887196)) (node (node (lf 130304007577765) (lf 119855223881786) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232909905995) (lf 1103503965503078436) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490121) (lf 1071946878650204196) (lf 3490121) (lf 3490121)) (lf 8456192040)))) (node (node (node (node (lf 1597575) (lf 1026940568519524392) (lf 1597575) (lf 1597575)) (node (lf 35737416605737) (lf 7896125303430559924288) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832738461) (lf 1130507971483648042) (lf 14832738461) (lf 14832738461)) (node (lf 3277151) (lf 972868784883286054) (lf 3277151) (lf 3277151))) (node (node (lf 1302663) (lf 981879283881033772) (lf 1302663) (lf 1302663)) (node (lf 368669) (lf 1117010363385987158) (lf 368669) (lf 368669)) (node (lf 1630363545429098570) (lf 666607513789169672) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 15033491508)) (node (node (lf 711654513434574986) (lf 981902372551442484) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294601) (lf 1130496974353940492) (lf 4765294601) (lf 4765294601)) (node (lf 7986798679) (lf 8191327221019652587528) (lf 7986798679) (lf 7986798679)) (lf 918820090991247388)) (node (node (lf 30239321546787) (lf 123157517156406) (lf 30239321546787) (lf 30239321546787)) (node (lf 121510599237829) (lf 138001058578458) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227927) (lf 972859988790263830) (lf 3227927) (lf 3227927)) (lf 1035913683316555804))) (node (node (node (lf 4630683653) (lf 819749693805723692) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 981890278997311552) (lf 3691421747) (lf 3691421747)) (node (lf 1008928926440472734) (lf 1103500667773452336) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457387) (lf 882809985267433534) (lf 3457387) (lf 3457387))) (node (node (lf 10403094675) (lf 864791188308672564) (lf 10403094675) (lf 10403094675)) (node (lf 12886466718) (lf 1117012562812010586) (lf 12886466718) (lf 12886466718)) (node (lf 69826438324271) (lf 7231799291609604079624) (lf 69826438324271) (lf 69826438324271)) (lf 9060728890)) (node (node (lf 120956816408724) (lf 15033253940) (lf 120956816408724) (lf 120956816408724)) (node (lf 113813212455107) (lf 1130493676355878932) (lf 113813212455107) (lf 113813212455107)) (node (lf 1121531563521802424) (lf 76970511826956) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 918820090991296540)) (node (node (lf 26940786663433) (lf 1116998268757737530) (lf 26940786663433) (lf 26940786663433)) (node (lf 103367511432038939215151126) (lf 138000118136864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227943) (lf 90164651393056) (lf 3227943) (lf 3227943)) (lf 1026915279751708712))) (node (node (node (lf 145138219294724) (lf 864785690750566444) (lf 145138219294724) (lf 145138219294724)) (node (lf 11437512784544503578662) (lf 1008922878454431820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 1130514569895690302) (lf 15504007363) (lf 15504007363)) (lf 3424633)) (node (node (lf 152837888065559) (lf 131948912001076) (lf 152837888065559) (lf 152837888065559)) (node (lf 14161584323) (lf 134699301470216) (lf 14161584323) (lf 14161584323)) (node (lf 16175177905) (lf 7969732104954111623176) (lf 16175177905) (lf 16175177905)) (lf 126458870685798)) (node (node (lf 2617548835) (lf 918834384642457654) (lf 2617548835) (lf 2617548835)) (node (lf 130305886822541) (lf 1130525562193559572) (lf 130305886822541) (lf 130305886822541)) (node (lf 3227907) (lf 828747003763834900) (lf 3227907) (lf 3227907)) (lf 8486367050803601473564)) (node (node (lf 1417261) (lf 123159664312378) (lf 1417261) (lf 1417261)) (node (lf 123709622509781) (lf 1130496975964553252) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408183) (lf 7969759141945038684196) (lf 3408183) (lf 3408183)) (lf 8456142888))) (node (node (node (lf 95118293049477) (lf 8486367059599694495788) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228341811) (lf 1117004865827848268) (lf 4228341811) (lf 4228341811)) (node (lf 13208400238163494748198) (lf 138004682096710) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 963856091224653852)) (node (node (lf 14564139157) (lf 981896874993221684) (lf 14564139157) (lf 14564139157)) (node (lf 125908377182403) (lf 134699301781512) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056403) (lf 882806691161735176) (lf 2056403) (lf 2056403)) (lf 1116978477548240924)) (node (node (lf 8338730055520019054755) (lf 8855301946572114755638) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839151123) (lf 1130511268676403222) (lf 5839151123) (lf 5839151123)) (node (lf 3195149) (lf 7969849205141493235732) (lf 3195149) (lf 3195149)) (lf 8855392004271011168284)) (node (node (lf 1062944631225090188) (lf 131956428636218) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224209946) (lf 1130496976098770982) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391821) (lf 765703200816054310) (lf 3391821) (lf 3391821)) (lf 1026926274868150312))))) (node (node (node (node (node (lf 286739) (lf 1117004865827602472) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 125352782102586) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956933029609626) (lf 1130507971215212582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260753) (lf 7969786164642314584102) (lf 3260753) (lf 3260753))) (node (node (lf 7526974222789667537028) (lf 7822338316140471222316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638576050203) (lf 1026943874570682452) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846502) (lf 1130534363252768862) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9060122664)) (node (node (lf 118759605059720) (lf 1080976068271767604) (lf 118759605059720) (lf 118759605059720)) (node (lf 1026937276964839618) (lf 1103503963624030216) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9224480056518695862450) (lf 7231979435594699227144) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7084324429206577840156)) (node (node (lf 55528894341157) (lf 9150503894947532996662) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698602707) (lf 1130522263792844822) (lf 14698602707) (lf 14698602707)) (node (lf 3211535) (lf 8781623037976501747732) (lf 3211535) (lf 3211535)) (lf 1008926173768138780))) (node (node (node (lf 1597603) (lf 136354475212840) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795126824) (lf 7896161332227578953792) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 192422991355990) (lf 1130514568553513002) (lf 192422991355990) (lf 192422991355990)) (node (lf 3391845) (lf 909820588183830570) (lf 3391845) (lf 3391845))) (node (node (lf 11879456909) (lf 9150611975841031946284) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956087) (lf 1080987070501879898) (lf 69823350956087) (lf 69823350956087)) (node (lf 16175177957) (lf 7010429355525432049672) (lf 16175177957) (lf 16175177957)) (lf 136348502523956)) (node (node (lf 1286173) (lf 1117010363385823284) (lf 1286173) (lf 1286173)) (node (lf 5973254153) (lf 1103489670241091596) (lf 5973254153) (lf 5973254153)) (node (lf 16712130743) (lf 7969660049559096819724) (lf 16712130743) (lf 16712130743)) (lf 1026906483658752028)) (node (node (lf 10847144907794660253730) (lf 100064014712886) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 9002984002601856041108) (lf 137999044624410) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244315) (lf 84667093221402) (lf 3244315) (lf 3244315)) (lf 1080949680932519964))) (node (node (node (lf 13221568645) (lf 963864884029063212) (lf 13221568645) (lf 13221568645)) (node (lf 12282388643) (lf 123158188081216) (lf 12282388643) (lf 12282388643)) (node (lf 15101313244) (lf 138001461477438) (lf 15101313244) (lf 15101313244)) (node (lf 3375473) (lf 7969903274725300846660) (lf 3375473) (lf 3375473))) (node (node (lf 10182836931262867980292) (lf 100062672109620) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362477601) (lf 136354475212906) (lf 4362477601) (lf 4362477601)) (node (lf 131957436235982) (lf 828747002958528520) (lf 131957436235982) (lf 131957436235982)) (lf 123159530496084)) (node (node (lf 12819095707) (lf 1080989262411497524) (lf 12819095707) (lf 12819095707)) (node (lf 981896882577490058) (lf 1103478675661520916) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007261) (lf 792710504929165324) (lf 2007261) (lf 2007261)) (lf 1026906483658801180)) (node (node (lf 58827026571307) (lf 112157300195386) (lf 58827026571307) (lf 58827026571307)) (node (lf 1108007568621101266) (lf 138001460477984) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195179) (lf 96761721258016) (lf 3195179) (lf 3195179)) (lf 100059182432296))) (node (node (node (lf 1663115) (lf 1035922479140782124) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 1008926176989364300) (lf 101717107859607) (lf 101717107859607)) (node (lf 1603336999258325028) (lf 134703328313412) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3219847)) (node (node (lf 14429708439) (lf 963875879145439284) (lf 14429708439) (lf 14429708439)) (node (lf 1613893) (lf 1130494775062216712) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 747672309632122888) (lf 811059) (lf 811059)) (lf 136348770959466)) (node (node (lf 6644097059) (lf 1026920777309962294) (lf 6644097059) (lf 6644097059)) (node (lf 14966972619) (lf 137998775877654) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 972858889278324756) (lf 3350935) (lf 3350935)) (lf 7822338307344378200092)) (node (node (lf 24741897609229) (lf 117656200593466) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711885015) (lf 1130507971080994852) (lf 16711885015) (lf 16711885015)) (node (lf 3309887) (lf 972878685588357156) (lf 3309887) (lf 3309887)) (lf 112155286781992)))) (node (node (node (node (lf 1106053) (lf 116556688949288) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 126452293746746) (lf 4228243495) (lf 4228243495)) (node (lf 14832853197) (lf 1130514568285077542) (lf 14832853197) (lf 14832853197)) (node (lf 3424597) (lf 909828290939273254) (lf 3424597) (lf 3424597))) (node (node (lf 2211886) (lf 9150539918246993887276) (lf 2211886) (lf 2211886)) (node (lf 483373) (lf 123159530422356) (lf 483373) (lf 483373)) (node (lf 16712081637) (lf 630578716770140168) (lf 16712081637) (lf 16712081637)) (lf 136348770959400)) (node (node (lf 50031738724379) (lf 981901273039798324) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172895966150788) (lf 1130484879725854732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023543) (lf 7969876220142187741192) (lf 2023543) (lf 2023543)) (lf 1008900885000323100)) (node (node (lf 125905692565637) (lf 8043744286519220420662) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933972254741) (lf 137999044313114) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223)) (lf 981870489130188828))) (node (node (node (lf 1409359877) (lf 1080990361923141672) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607917) (lf 8855392024062220468288) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025162959) (lf 1103512761998884906) (lf 123710025162959) (lf 123710025162959)) (node (lf 3539301) (lf 882802288686039088) (lf 3539301) (lf 3539301))) (node (node (lf 1543675923) (lf 1035922480751755308) (lf 1543675923) (lf 1543675923)) (node (lf 11732417495893935570990) (lf 1035947768177016922) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15906676909) (lf 8191020976244990836744) (lf 15906676909) (lf 15906676909)) (lf 123157517230134)) (node (node (lf 15944730714125) (lf 1035947767908483124) (lf 15944730714125) (lf 15944730714125)) (node (lf 50032947060803) (lf 1103500665357533196) (lf 50032947060803) (lf 50032947060803)) (node (lf 2039929) (lf 828747003226963980) (lf 2039929) (lf 2039929)) (lf 1116978477548339228)) (node (node (lf 127005875298467) (lf 963875879145439290) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244321) (lf 7969732114849716273178) (lf 3244321) (lf 3244321)) (lf 94561892663336))) (node (node (node (lf 11074183301) (lf 94565113954348) (lf 11074183301) (lf 11074183301)) (node (lf 3557072917) (lf 1026926276613275712) (lf 3557072917) (lf 3557072917)) (node (lf 6913040483) (lf 138002266783818) (lf 6913040483) (lf 6913040483)) (lf 3359091)) (node (node (lf 10537312389) (lf 116553870164020) (lf 10537312389) (lf 10537312389)) (node (lf 12953567416) (lf 1130480481410842632) (lf 12953567416) (lf 12953567416)) (node (lf 16040902862) (lf 882780298318970888) (lf 16040902862) (lf 16040902862)) (lf 1080981567373705302)) (node (node (lf 14966841503) (lf 1117019159478976564) (lf 14966841503) (lf 14966841503)) (node (lf 5167996941) (lf 1103486372243030036) (lf 5167996941) (lf 5167996941)) (node (lf 1720444884563640414) (lf 972878683977744396) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1116978477548388380)) (node (node (lf 10994520702001000833058) (lf 123159530078266) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1108007568621101206) (lf 138002265882656) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3211569) (lf 6272640672762163413028) (lf 3211569) (lf 3211569)) (lf 116553870114856))) (node (node (node (lf 1207006483456303108) (lf 94566456180780) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 9076626847213796245654) (lf 981896877409255500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845)) (lf 3408255)) (node (node (lf 12416376981) (lf 1035933474257109044) (lf 12416376981) (lf 12416376981)) (node (lf 55531042021443) (lf 1130500272620437512) (lf 55531042021443) (lf 55531042021443)) (node (lf 2007267) (lf 765686708141637640) (lf 2007267) (lf 2007267)) (lf 864776894657396764)) (node (node (lf 12013838499) (lf 100064014319670) (lf 12013838499) (lf 12013838499)) (node (lf 925773) (lf 1130494776001740822) (lf 925773) (lf 925773)) (node (lf 3383707) (lf 7969732111551181389844) (lf 3383707) (lf 3383707)) (lf 8486421093999130017820)) (node (node (lf 97318390292621) (lf 119853881704506) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711950553) (lf 137999715713060) (lf 16711950553) (lf 16711950553)) (node (lf 3227975) (lf 909817289648947236) (lf 3227975) (lf 3227975)) (lf 126450682773544)))) (node (node (node (node (lf 1597573) (lf 117654858416168) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 131949851967546) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101304989) (lf 1130534359494672422) (lf 15101304989) (lf 15101304989)) (node (lf 3408215) (lf 7969849215037097885734) (lf 3408215) (lf 3408215))) (node (node (lf 1695889) (lf 9150548925446248644652) (lf 1695889) (lf 1695889)) (node (lf 532509) (lf 1026943874704900182) (lf 532509) (lf 532509)) (node (lf 16644964582) (lf 7453115184498247565320) (lf 16644964582) (lf 16644964582)) (lf 94567060717612)) (node (node (lf 1270064576834273307) (lf 1080980466318344244) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1468229559387742274) (lf 1103472078054785036) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 8121147447) (lf 972852292208869384) (lf 8121147447) (lf 8121147447)) (lf 819740897712701468)) (node (node (lf 125355399856260) (lf 981884782781349942) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531270608053633044) (lf 1103475377529241626) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277077) (lf 101165136658454) (lf 3277077) (lf 3277077)) (lf 1117015863360159772))) (node (node (node (lf 2483134469) (lf 8456585256) (lf 2483134469) (lf 2483134469)) (node (lf 131954281685164) (lf 8855401031261475225664) (lf 131954281685164) (lf 131954281685164)) (node (lf 8265145767599913156766) (lf 134701986136112) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457383) (lf 111063023042630) (lf 3457383) (lf 3457383))) (node (node (lf 3422773267) (lf 1080958477025542188) (lf 3422773267) (lf 3422773267)) (node (lf 106115691372703) (lf 1117012562409242714) (lf 106115691372703) (lf 106115691372703)) (node (lf 69826572574827) (lf 6124994647185017716744) (lf 69826572574827) (lf 69826572574827)) (lf 9060565050)) (node (node (lf 121506572230797) (lf 119855223881780) (lf 121506572230797) (lf 121506572230797)) (node (lf 1486237360156401730) (lf 1130488178797658132) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 25233924184) (lf 738667307118886924) (lf 25233924184) (lf 25233924184)) (lf 7527091322972686172188)) (node (node (lf 126456052375686) (lf 1035933474257109050) (lf 126456052375686) (lf 126456052375686)) (node (lf 52232641372183) (lf 134701314785312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 882790194058133530) (lf 3195173) (lf 3195173)) (lf 963864884028997672))) (node (node (node (lf 1237127) (lf 819749694074175532) (lf 1237127) (lf 1237127)) (node (lf 30239992635415) (lf 105561572851776) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504023779) (lf 138004682702958) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 1237015) (lf 125351036928052) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1130485978969063432) (lf 5033730115) (lf 5033730115)) (node (lf 16175194349) (lf 7010501413119470108680) (lf 16175194349) (lf 16175194349)) (lf 1117012563684425818)) (node (node (lf 158333969637404) (lf 131949851967540) (lf 158333969637404) (lf 158333969637404)) (node (lf 130305886871749) (lf 137998641971220) (lf 130305886871749) (lf 130305886871749)) (node (lf 3187075) (lf 8781623033578455236620) (lf 3187075) (lf 3187075)) (lf 8043645193033766928412)) (node (node (lf 11544125578) (lf 1117009263874179130) (lf 11544125578) (lf 11544125578)) (node (lf 66526426882133) (lf 138004682096672) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 7969741127546529169444) (lf 3391797) (lf 3391797)) (lf 7113965608))) (node (node (node (lf 95118293082253) (lf 8043645201829859950636) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622839) (lf 1026932873683042380) (lf 16711622839) (lf 16711622839)) (node (lf 61029808136231) (lf 138003205521478) (lf 61029808136231) (lf 61029808136231)) (lf 85771235524636)) (node (node (lf 14564139159) (lf 105561572507700) (lf 14564139159) (lf 14564139159)) (node (lf 55531042086981) (lf 1130507969201946632) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023651) (lf 7231916385199915925512) (lf 2023651) (lf 2023651)) (lf 123155771621404)) (node (node (lf 15235080355) (lf 8412580088802280210486) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 138001058545686) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 792714902975676436) (lf 3260681) (lf 3260681)) (lf 7896161312436369653788)) (node (node (lf 130304007577741) (lf 125359358771258) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909840411) (lf 1130525563267301412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 7969903257133114802212) (lf 3195211) (lf 3195211)) (lf 918839882200645672)))) (node (node (node (node (lf 1335435) (lf 1117012562409111592) (lf 1335435) (lf 1335435)) (node (lf 62125695672361) (lf 1008918479602548800) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826911) (lf 1103489672254357546) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 999890383050162214) (lf 3318163) (lf 3318163))) (node (node (lf 1695879) (lf 981879285223211052) (lf 1695879) (lf 1695879)) (node (lf 1564735) (lf 117656200757334) (lf 1564735) (lf 1564735)) (node (lf 1630363545429098538) (lf 6051198663690790535176) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 15033524276)) (node (node (lf 8043492070650799079562) (lf 123159664312372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 729159) (lf 1130500272888872972) (lf 729159) (lf 729159)) (node (lf 7986798647) (lf 6051198665889813790732) (lf 7986798647) (lf 7986798647)) (lf 954848888547082268)) (node (node (lf 30239724216359) (lf 1026920779055136822) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311307415701) (lf 1103486372645683226) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 1071939182068809750) (lf 3277079) (lf 3277079)) (lf 1035913684658733084))) (node (node (node (lf 4630814725) (lf 94561892728876) (lf 4630814725) (lf 4630814725)) (node (lf 3959857203) (lf 8855419045659984740416) (lf 3959857203) (lf 3959857203)) (node (lf 1004422578034032798) (lf 1130522265537675312) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506539) (lf 909834881834991684) (lf 3506539) (lf 3506539))) (node (node (lf 10403111059) (lf 918834384642424884) (lf 10403111059) (lf 10403111059)) (node (lf 12819284126) (lf 1117018066946818148) (lf 12819284126) (lf 12819284126)) (node (lf 13503521126143666995246) (lf 675614715594063880) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 981890281211904064)) (node (node (lf 120956816408716) (lf 131956428636212) (lf 120956816408716) (lf 120956816408716)) (node (lf 120410282221763) (lf 1103473178103300116) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056411) (lf 972854491231813644) (lf 2056411) (lf 2056411)) (lf 954848888547131420)) (node (node (lf 26940786647049) (lf 105561572507706) (lf 26940786647049) (lf 26940786647049)) (node (lf 103367511405016791359471638) (lf 138000520839200) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260711) (lf 101166210138144) (lf 3260711) (lf 3260711)) (lf 1035922479140667432))) (node (node (node (lf 79174032212100) (lf 918828887084318764) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512784544503578646) (lf 8855392030659290234956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 1103500668712976446) (lf 15504007331) (lf 15504007331)) (lf 3449251)) (node (node (lf 1252047979033059346) (lf 136347495383092) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 15235326147) (lf 137997836353544) (lf 15235326147) (lf 15235326147)) (node (lf 132507124990128) (lf 6494001586253917896712) (lf 132507124990128) (lf 132507124990128)) (lf 131956428824688)) (node (node (lf 2885984291) (lf 954863182198292534) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097464516) (lf 1103512760522489876) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3252619) (lf 7969687075554907602964) (lf 3252619) (lf 3252619)) (lf 864776897476165660)) (node (node (lf 26941055131685) (lf 1026938369496236090) (lf 26941055131685) (lf 26941055131685)) (node (lf 136903762043093) (lf 1103478676735262756) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522871) (lf 792723699068698660) (lf 3522871) (lf 3522871)) (lf 918834384642424872))) (node (node (node (lf 112710479093893) (lf 864785693569187884) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228341803) (lf 1117004866230616140) (lf 4228341803) (lf 4228341803)) (node (lf 13208400242012120989734) (lf 1130525565817438282) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 123155772399644)) (node (node (lf 14564139145) (lf 123158993141812) (lf 14564139145) (lf 14564139145)) (node (lf 125908377247941) (lf 137997836664840) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056371) (lf 101164197134344) (lf 2056371) (lf 2056371)) (lf 85770363011100)) (node (node (lf 1351717) (lf 9150449851752004452406) (lf 1351717) (lf 1351717)) (node (lf 14430150867) (lf 134700241305622) (lf 14430150867) (lf 14430150867)) (node (lf 3244301) (lf 882786895523250196) (lf 3244301) (lf 3244301)) (lf 9150539909450900865052)) (node (node (lf 1062946280693858444) (lf 136354475212858) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558295504352788506) (lf 1103478676869480486) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490125) (lf 7453250308979743342630) (lf 3490125) (lf 3490125)) (lf 105560230330408))))))
set_option maxRecDepth 524288 in
private def p27475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb040a94a97830a2a5a792c2c91e17098c15d4ee38b722fe478a8f0b182e3b8c0dd8b0d00aa3c6e020805e9dc7305c78d8ee318853c8e32b8f218b12023a771c1cd1e2a07bc6188209011e16242af85bd0d2e094c77182ba9e3716e45fc8c1702ba07340ee8eb38406023c76885890582157c15d85bd04a606922dccf15039a07740f881f31862310c1008f1b028e2ec45eb808f0b12157c2de8eb3182e16e476886971e3f0b0412982ba8b7306f45868c571e3e3bd22c9c5930b713c7e07c8bd702522d82759c05902d63acc0d84f1d8cca16e278dcf15039a07cc15f82bd1e3309cc1694f159e2a026478d4f1596662f5c78a8c311e323c6c04e814b028e2e2c5d8812b01663bd40478209182e06c412980d91de73bcc2cc4f1b839a3c6c7894f19839a3c4c78c8f1b9dc60af278ccb33039a2f5c0118eed176204ac78a8c310a8207f40b58c170412009c29f80a1029e052c1a48c8717163204783c0b307ee3c1a78bc6670b493c5659981cd1e262f5c0ee853f03da076c5fc8023004e00dc7768bb1025601b42bd85570b463c5415e80a1029e052c1a48c871716320405983f702293c560e68ee31e271504788c1fb03fe3c360328f0c9e1707342a08091012a0af41168f0b03f63c3e0ff8f0d82da076a785c1cd012a0af41168c4305821a4c0ee80a505a62c341318c17040606f47684f0986b231f418c8c6e9e0f04542d2855b8ab63c162c3808e839b073462b45f98b52190c2fc4f0382263c0677985a29dff3b4c2d54efd8a7e3bee03181209d973b2c095806116653b1e27f84f500ae01641378ec6839b073462182c91df30af4777c095046907367378c31039a077c5fc81e31666012c03082010a7e2f5c7778b0d1df2049c04280950d260484129826504c62ec45c58c17016622660b188989df3080477bc08f1deb1614779c5570b560552778c2bd05823baa777c04b00c2150c0528191010a008c07c813d1ddb051c75b4eeb82a63ba676685aa9dcf000402e4899837a03640d2859f1127190c2df468581b201742cc85938cca15c22aac6670b2507364498c570592310c34281cd0aaa064c5fc81b9182e098c15f4893857a1a1644986851131224e29f84fd09ea053c0a58c87171631f41e883b711253b96336864e913313f427a814f0296321c5c5889918f93b8e1648c5691330f441db88989cdf01940eb48b580ce39ba342c54309fa13d40a7814b190e10841e884471129073629f84fd09ea1f143dc81cd0d0a053c45a8c868d0b1a1415e4edf8cde18e633486388d0b315c16087c10f5e1a140eb8c3103960b247688c42839b1f043d7868503ae30c40e581cd1dbd3b8607782d29dbf052c15f825304d2305c0d28edd8b823b6e04785630b193b5e29f8ed68327064c00a81989db3018c76b469782c606922aac5551d8e1a5a76bc0bf02493b562e68ed38cca1612768c2251d9f1734766c5570b0a023a765c127025204ac5b08b331d9301240424ec7813a0afa34bc55505760afc0a7814b028e321c34b8b0d190a315c1648c43037a06fc60b864917f1321629f84fd09ea1f143dc88b588421edc3dd88ad87ca0f2a34bcc5717ae2ec42a180ff01f211145b0813d02521c3a349c095057d192e02c864982d606c2323c0551d8d15562aa8c850a76315a2b7c05902d606ca2b5c67309aa15a62b5864a8aab192445c88b1190a0a7c3498b0d0aaa122445684550a3215bc31a85690ce215422b7c32108f115563e188b90a860a7c45a869709aa191c2b7866b0aaa228c45bc41f088d1a5e111888304e6315a349c6930d2e3b1a324cc8507a60a7c75f86490a2a22dc44c4ec780be03fc762c09501523b0616982bc916f0f9445246978a8213ec2768045008e11c2324c29f190a0f4c75f88b30d2e150429886590ade18c432488b7091222bc22a847906422c3418c84df18de02a4023805e8c9332141e985310cba15a432486590ade0a7c75f84d5042a229476088af0f8a088c44284fb09ea121c761c26305a53b0631888b308aa11e418983e511313afe2888e9f0aa13af600b8ebb804e0642642cc85063e31f275cc0a904713ade29f8eb580c6049272ac5111ca93ace1318c569d6314442994eaf8cd615bc32c85329d5b14341ef853c82eb05d40bb85069cff107473f4eab8c2614d42b6c56d0cc53aa674a8e9f9d3e19aa753c0e904dd3a9603c83649d47144c2984ea18a22154a2ebc6690bad3a7e2b786590a693a7628e831307753a6e293850904ea14f274cc865051a213274bc5110a693a5628d85529d2719b42ed4e9181a204f2747c37907f53a36286837f07c2106c06883a49d170a4c4264e8986ee0e4a329c65309d1183e32f860e9d0f105c09f4e8587763a0e30586158cda1852740c233014539fe03c813e9cfb13ec2778e5e9cf7106425682ff06bd39e61ea8e7786ea0e4273ac013004a0c22739c5b90cca1732738c09b013e00a20b8c16f02e2141a737c367069139b61b580a29cd710541b04e69882a0d92733c4990926148c29e4e6580aa398e054805e9cc3015402f43cf89ea0f2c4f143c9879e13e41e4443996020fdc58444358872028421a4e5f883a152a250c3330941397629984651cb7196c313c6690c4d396620a854a9caf0ccc1ff4e558a66154432c8e538cda19aa728c761052226ea727c383070a00a2726c1a30381) (q (ReplayFast.packedGroup 6 0x154c06b8fb9883e10844918fb912793ef628d8543051a14cc32c866d0cd63a8420f844712793eee14689549f730f8c1e5465d8cbe19727dbc58d011d3ed65d08ed716f52dde5bb8fb39dae2e727d8c6690c193ebe1f284448fe31fc414687d69f53076c60e49a78582269c7d48a149f5b269c4dc4fab972a2e8427f84f516c609c412c89a712d5295e1648b9c934f269c15082ab14ad269e4d382a312f53ea6153896a9f4f018c0eb4fa5828e0afa76bc1451dad3e86031853f1f413e8e031853f005a00bc5928b511f4302f409a81229d8319b43358ea090ef2e6424d8ba88f6f066410a87b71d8110e621c8ada8f6f066410a853f09ea13f40a3814b029e0b4c15d83d104a621dc6268c551f421f143dc84210f6d3e8610b8b77173a0edc7cfc0b31ef121de29f888510ee21d42108c549e6f08041018bfc8f7f30b461287bf1e6d3e7616c800c9f37052c13282be961f06fc5ed47ef817a3bb20ccc2150fde3dd42a188ab0142051c0a784cf161e04f407e80cf088a1eec07c82151eea22ac05084cf033206fc2428ae6833322ac05084cb099e3e6c5ed848903313e6e4558f9981423e5e24284ce9f2b05ac0c84b0f961e1c04764c28d0e092c3e050809501322c3c7598ec91f2a04ac2428bb89f2b12145ca4ec9890a2c6a759c09501323b22587c5430a7e150444a80850116005c026834906bd225644a8eb3161e04a45894eb3826204ac59b489596722e3c0978b148fdf0a7c2a187ef0966225407c8c851156051c09e8eb309660a7c7ca829110d93e5672a829110dd3ace38a8e550e25321613c827705752256455854309ea13f40a5814f190a06f456b8b0915fe0f4422383b7112932160a7814b1cde3acc6428c2c9d67058c75948ab857e09cc15e47ef842a3e4c0e6819b09f613d42a087ef096e12ec24384df11553e4e434828d109d3e4606c80b3015e2cda7c7c58b011d1fbe437855f851a21522abc207011e16242af85bd0b0a155c2e681631e9e1a5c759847304a61fbc15d8837058212e41154f8d80ca075c0ed81dd02b63aca7c5c16308ee06b259ecb3d0d2d3e2632b85bc9f0f03645b94f85837206f45714f8383d2078c5ee4f818b5e3dfe32b85749ee706f47b94f75839a081c2dc8f7502963b5c1328b9505762ee416080ef168204a47754f758b722dbc0e68207011e16142c485570abe16ac2ce8bb91eea036412982bb058205627bec12702a53dee2af8c329ef3023c76180de9eeb02b40598f749eef0b6c1b24f759dda2e52529c0a1057d29465288a530972295a7b9c02f00b93dc6607847718e53dbe333857c9edb094c34b4f6b972a3da623b8ba69dcb13a477286249ecf012c0424f659eae3d6a7b1c6670b8d2cf659e85bc9ec304ac047806f1ebf1614332857a9ebb07a41134f5b80c201040424f59941e12dc5044f578a863d56076813c9ea7150c02080430281159e04785670b1d3b3e76782269ea3056c0ed4f4f82c6069a7a6c2d9076e0c5a7a0c02303b53b5e0318ed69867167406c47bf815a02cc7768b988b7307342dc87bf18660b4c15d82bd04a609a40a38f409e9720cc0e487f29e93017400080d88bab17540474f4780da08947a1c57d0cce173a619c1cd0b7230cc3dfcf131cde01642a1853f04c60afc0d880990142053c0a3802702b605ac09f83490f7e2efc5cd8b1f17c230646208c3b02560fdc0f3870c8f7f1efc7a18f3303be078c58c4f43840e2f3c5968ba902563bda3dfc543027e14fc58e8bdd17322ef46138c2d03d204ac1fb870c8b7301642dc816b0f7e0734760814b028e0b4c15d82531e853d1632b859c94a7296452a84bb14a53d0e7a08c3290031ffc40184b710013d061038b77173a3cfe0598f3581b23c560478ec38b3a2cf632b85888bab163411485638ac617522dcc5b91d8517e633285988b7316e42a080611e5607e402c81cd012a051c2fc820d167a3cd40d882631e363c5259ecb91176a3bdc0308127025202140248b3c9e6b07340308f2b0b7217e410680950a8207e479a8bbf1e762bbc02080851e7b049c77b4f3b80623ce602e8ed3811e3b4c2b84f35839a018479585b90bf2077c79a4f37876e037a79ac20d1d9e0834783c4d3044d20b602c87bf84c606c22fcc0590362098c60d45b98a82018479581f9039a150c29f80150046009c77687bf1d860254050814f011202141a4813d0696049c2fc814b0b7117e60118eed02b608344168f071e6a2e6c6208c3b01660fdc24d833b0bf2045279ac1bf03be3ccc62780f916013cce106849b1e630744797c55b0b8d3c1e5c88bf71e0e2fc2761c2bd1d860afa78acc33037e2bca416c5411e5607e441682bf04c609a45bb482d80463bb4013853f0142053c0a5834916ea2dac5b18b831712077c24d83f7113916e62dc8b728f7f15040308f2b03f2073478a8263035e1efc41687ef18353ca604a8ec0905b150441688370972137c4194beb97d62b8c18e8bee8fdf07243fa84bb0fdd1efe3e087c509761efa78ac0231dda009c00a854100c23cac0fc853f05761a4c15f82c1010a02840a7814b024e0d2478a8b7516e62dac1038f289e2b15040fc85b91e2a083461d8bf11e53077c7684f1589361f0414787f08b7330645cc8c2d184e081c78341cd8a82073478a80610b723b8c7948f2d83f23cae0b981da9e533b8c7928c569e4f) (ReplayFast.packedGroup 6 0x3b5c5b3814716f60b140478ed10b0a07743328fa70b9a2dcc11581c909a2176c4df50039dae19d4588802d028e2dec1078b67011e161c33385590b0a19942d585710af6042c7e08095013214fc02e819d0662048c093815300da0b0459ac1dd04690cc676b8b670142026429f8025015a02f41a4800d166a2e0c1989001826201ba33aced7028e2dec107808f0b0a19942d585711f422cd4017805d03762dac33a85de9fff051c04c853f04b23e8c02e85710ae6199433385850afa023c1018209186a30747d38fe903b60774592802300da3ff609381229e4f30d412c8b748ceb049c76b8b6b16ce3c9c33a4ffb812a15040fe8bb51e4e08d27fcc2091f1d3fde059828704b2044c7eb8f450b4d3c3626d84c897c32f847868c189db709947df45e79db6179a7f9cff3176107b60b681ec9feb0d245f84ff3850e30c27f8c16d03f53fbe0538fe917fa082c1068c07182e3fb61648feb89b608ea7f4c06103de075a7f3c4db09953d7e7af808e9fcb012c0f8816d03213f8e05880af172a3b5c5b74f918a7e3e4406c8063015a048a7f0cc19050e30d27efc0651e553f7605382349fb7049c09585df164507b603281ed03b13e067c08152905b05ac4164f95809e3e527ecc28702253f5e05980d89fab0a1c0e74fd393ea0a3449b4fd1828e0af27e7c37707213f36149828b11b5048603185430a7e08d404a80a702423f2e75b80bd02850f3e03185430a7e004c027804b079d3f0e10e821f14a93f06306819900b63f047dd82731f86236a7e4c28f11b53f1e14688689f8b15040ed81fc9f870a2c4784fc18332183402d8fbb04e63ef6146829313713eee76b84ff09ea04043f7826c975b054c06c8f450b5d2cde32185ca8c1b183459b8fbb15b62e7407e832917593eee07c8b9c8fe3150c29f87f09f5708bc0c84f678c1217a42c14b8797222dde05381f304691fc622584348c1b18345cd8543018604f45ce819904e628b444a85df1722029c0308253170e2e843f8826716c63cac11a8f91173207742cf820b02be190c5bb47f183322e7413987f1172a3eac0dd8f2d81e62b6a5c3c60d1736150c061813d173a06641398a2d112a177c5c880a704a6098c1328b9516c608d40ae8f9103ba07bc2cf8b990c8608245bbc5cb03a128b63af828b0e9518362a180c3027a1834501c72b0c330a343a5460d971e150c0618199173a09cc27684fd112a18641d2860d058a2e841328103134f015435cc0410d6f029402f460d8c1a23c230cc0c3171e06645ce82530fe203dc07f8b6315b63e440de8599172a199413185ab17420b140ac460d818a28b22efc061014e07cc7b345678ace18222edced7014205242658b890a9a2e2a2e2c64d0b8915b60098041079f050c0914199879e177c1e7819905563eea1e7c199134e3eb414f83cf0ada2d8c2ed80ef059d176e2b68b3713f6150c27684fd0bb6274c1f583a48bb7150c09e874b018a236a2b6c3cf0d7228540cc89a71f5a0a7c29f8ed70ada1d2c0908123012a02840a48013017a2e241688b67166a15340988b8b1622132c11780848adb150c2b680bd1d6e052422389fa8adb3b5c1e78199134e3eb414f87f10a8615b45bb88db05a2050c2ed83d31e59176e5c380ff15ae06ec5b581f3053221a22b6c8db079e25ac50a851b0332269c7d6823d04c22ddc2ed82790cda284c32c860d0a690f3e4b58a150a3614fc4f78199134e3eb414f84fd01ae09642b682cf04f2236c5098a03079e1adc4e983770c1a14d432d86690c323ef41fd46b7942a14fc4f7854309da13f41d28e8d07a6278c29a83790842196c1f183fa879f1adc35c853f13de285427e874b0242048c0a4802303622d0460980c50842274c4f183e1079d280e0cc89a71f5a0a7c2b686b912d60b4446d82590d6e1fc42a184ed09fa2e5459b813d0c921d2c0d88b91112a031400a8185014e274c501808705fe0ea22b6c199134e3eb414f856d142619ae13c82ce8adb25ac50a851b0ada18361e985431e5915b6061853f13de14d432d86690c1a15b474489d28adb034446d829b0e950a262b6861283330a240cc8fb50a8619ac796c44b13f519ae62380d713f60fbc335827a915b06e45f34199915a0a2446d82bb0fe21ae435b81991e5a3b5c335c53f13de285427e82790cd6284a796c54309da13f459b813d0e9603144e983a507d627ea0ccc5410fde2e747df8b9b1f822e440c081b903323cb45ca4fc18fde3efc5cd8649172a06f407c8ada8ceb150c04a867504693efe16482ba8cd73ac432c866d0cd63a847dec41f0842278c1e783e513f50a2614485df851a231a144c28b0512177a456c2bf028e2e72144c289057e0a247dd81470296053c5d7853f09ea13f4456428985123eec29f84f509fa3ed45d080d71eea30d47dc814918c622b614689310842248c456893c9f73018c29f81250242150c0118013017a19d40c84f75842a0b4233ac1f3028517867ba8c008bbf0a3447843e38cd21862144c28d1f763ef44a982890a7e24c428d85430bbe17ac33a8553083e1084491893d07c61112144c2411f7e19b4312853f1262146c3f8854104be097406b81a3129a122c4a28fb91d2a19bc33485e10c320a241478291038a0fec427872b03fa1394041846305e624127dcc53f126213d427e8fb89f7f14fc498851b09ea13f42ed866b04be))) (q (q (ReplayFast.packedGroup 6 0x190c2b8858b0b7e176c0de81bb170e3fa45bb867517b92e1e33a8be080670b041988543054a04fc2be8fd70b3219942b8859f0c8616fc2ed81bb037a167432b85a70166049c019811502260fdc5c38be1188207140a78fe0970f3fa45bb8bf717ba053c7fb8be68bb70284342805d04060824108800300622f840d48fe908e6133c618457d854a15f4342820304122e6c7f48b988afb0a940de81bb0bb500ce09380330c8616c40aa40338aee00cc2be45db970e2e6a019c5bf0b16150c152813f0142026429f80330bb60d141ac808303ae308433ac209011d176e018800317e219d40de85da8ceb028434281a9041e08442398c5d099e3b8a2bec543054a04fc09e805b00ba06f40dd857d17e2176e5bb8c3a8afb012405080990a7e0d141a4835917d6020c75d433186423032152c0990a7e051c0a483310bb60a942be8c0718262ee47a88c0917fa3e9c0ed81dd0046048c0938675058a30048088fe90c862c6c2c0806c8ceb3d440a98bad0b623f8c3218b410b023e840368b1a8afb19d47ef82a50bb605240a38ed70afa30747d1808f0b123d3432b800118653e8e7ef854309ea13f422383d1184a0edc54d82ad13b93d362ed8fdf177a051c60e82a5012a026429f85850b12199432b857b0b56167406c8ffd015a0b0416281231832049c11a900f03ba01b22bec2a50bb6051c2be80011f4617c606c820b1e2915f633a82a50bb6051c050809d013214fc2be812300460094056834901b2167c321858b0be2023c10581b318ba11cc7a68c5a8afb051c7fd9017024e023c2c2900f0cca15f42d581e302aa2efa80bc20b040230d27fdc1270cea176c0858fc10292051c76b854309ea13f47fd900f011e082c0e5844707a2316c809c3b713b9403e15285db0b0a162433286570b56167406c80af02aa2c547d08b389ff7049c7ef810b1f8201a42be81dd038e079c04785850cca16ac7fd816b079e06422bec675054a176c0a3806d0afe15f432b86670b3a161c06e808f076e2d761058c5a8ceb3f7c15285db0292051c04a80990a7e318c5ea8c2d0416023c2c285890cca195c2bd85ab0b3a3ff406c82c1058a02b400080af1882048c5ae8235024e3e840ee806d16610a96152814904a60cc46098fdf185a042c7e080a1013a026429f81b1004e3e641a48c87093631fa152c331028e026429f8675180e2ee47a88c0917fa3e9c0ed81dd004605b40918bdb024e0a94333857d00da2c6c7f48c01058a402610281bf1da10a962c385ad011e0a940a94c098662176c0a38c0702163f04050820b011e162432b85ef1812303c24d8c17099e11cc7a68c0c9ea300b40178b1b1f422d02604c3310142026429f8349181a0b6c18e8c088ceb3f7c0a386750bde195c2c48f51183a023c1068f9918c93d4633a85ef0cae16247ef8f511f32023c7ffc21318613d4633a85ef0cae1624105808e96fb0b14115496f9fbe1f8c5ee46758cea3f7c12985db0292051c76b80a1013a026429f84f509fa06c4011802702460d240938bcf18ba309c105808f0b0a19942d5815318e60f4415382a1076e279a33acfdf04a6176c0858fc1013a19d424d81b708e63d3461247e3813a192233ac2530bb602740db84731e9a3e6463e45db8662042c7e08ed716de3f7c5b986751706126c2ed46758142026429f834917020b6c18e8b7c8bb73e645c5433182163f040a481471dae028404c853f09fe13d40cd82711ffe1f8c5bd8b89041e176c33a808f162216142c38589005a199433386570af615642de8f5103762dac0f68b7302c60cc40d6812308e6049c267806d171607242a6896e9ea3026434b81a51ea22dca2edced7028e1f8c5bd820f02163f0416885db16e91f8e3f18fff201206f40dd8bbf17c23fe43219010a0133ffc804820f0d09401e04c8697034a400e7a88bbc8d0b3d2430f85c1034a001c00186848fc73ffc0a480992006402410787e31e92187c2e08697034a3d446164f498af216847a447e3a006402410787e30c863e3a3f1d00320123ffc76b814709fe13d40cd827120221f8c0509006a0133ffc0a380990a7e3e8c5e3805d0ae215d433286570b3216bc807500382163f040a381bb200640248028be6a0130254801823b03763ffc76b814709fe13d40cd8271029240247fc86432026404426d8bd6a02b14fc4cb82a312c5404e0dd81491ffe3b5c0a384ff09ea066c1388095200608ec8048ff90c86058c1078fff011e162432b85bd035a11dc5e690118b62167c04c853f201f03640568123024e0552804c543201207b48098c2ca013150c5fb84db20222fe2801c1bb1ffe3b5c0a384ff09ea066c138814901420b04801820f2012403c5ee8bf71f4e08bc26585e717f21534159500f8292150c0f68c2d201e404e26d8c312023111c2a6899ca01f07b405084cb1862153404782b30b16403632185e4a0172ef40f68bb4a013083c7ff814901423fe4321859f0b6217941598ffd17aa401e2a68fe717ad3ff604c853f1ff9400e7ff8147013214fc5e38be703da30747fc86430b3e16c47fec0d902a602b47fe4fff82163f040a3900304b23ffc5e381bd0376067c61a8be7200a0b0477fc08f1dfe0562802c1ed183a028404a80990a8614fc2a0823b16ee136c632849b18ba3dde1a28f770691400e0858fc1028e3b5c5bd820f20060b4479385db837a) (ReplayFast.packedGroup 6 0x32041a48c7d05b60c74637457d8002052c40282a50afa304c6318baf0bb630b414385db185a058c05080990a7e023c2c386670b8e075424d8c7f069231ec16d831d18d9176e04c81db02b605b45fb81bb14a211dc63d457d8002052c29f857d05a22e8c5e18ef50bb62ee46038c0f1802153479345db9e92176c0de81bb17c13d260a582d1013214fc0ad815d1eee076c5f0854d177a309c793c2c507ee29022edc08f0b12195c2de814b05a229440d2847704a6316c2a68f270bb62f3c1fb812c9e4f15342ed82c51e4e04b22edc53f1482176c793c3f718752f0e000814b05a20a9404c8b9517422e3c5cd8b99037a0b140ed815b0bb52e8e000814b0afa0b441528bc3172a2e845c78b9b02c606f416285da8afb0a9405080990a7e15f47e08b951e4e21dc1a48ba705b60c745d14f27854a02640ed81ed02b62e440dd8f6914a115f604785850cca15c45e1857d17722c8c805457d811e2f0c77a858b0c8618742c286650af600040a580991e4e153421283f7184e075c7f481dd0afa2cb2793c099183a075c7f481dd0afa2c92781c53f183a309c2a683f715653bd605080990a7e39ce1a4802705b6076c610831d18492f0e40280010a86111c0a58c330a9a0a1c5004a519dba069a449c4fb09ea121c5044805829a000600083211701167e27d84f5090d06a604c815b02c6076c5b940df841e3b72000c0010352167c06f8259041e201434245bf8b7e06aa402c2a5171e06ec0de8259041e2efc80582870bcf179c15740df8002037c5e347df81423f9a2edc211011e16142c486650cae17342de822b034e134425a847314a1170610180a1099e132c23984d1034e16fe739822a81bf00042e08bd50b3e06a415280a1171e16fc06f85db040608241088bbf177a2f5c737822f0995176e050809917860b245df85db17ae133c265847309a208ac2e886570b7a069c7a790028ca3076c5de45db977e3e342ab8bbc8b7f0a945c781bd03762f0c5df900b0bb63efa2cfc001054a16fc2e0859f171d17060a78bc68b3f16fc16081a90002167c0de81bb0b820aec5df900b0bb7094c2ed45c1812a3ddc61a8be7046a07b480281dd183a0824798459f81ae00042df8bd5058206a405080990a8614fc27f84f50a82037c138859f0b82080c1048f27183a076c7f48027164a0d241b08c5d069e0fdc40245c19eee028404785890cae16f40d38473099e319423b8c5a8b4319a432884e88b3f3ddc2d0859f0349168605080990a8614fc2a08203041230d460e81db1fd2009c592834906c231741a787de81bf02cc0d480010a8614fc2a082bb04a6037c5e783f70b42080c1048bbf177a3fa458a8361069e20122d0d0070b3f170430f85a11fad037e05080990a7e0d245e68027076e076c06f8bbd0b3e082444986968b7f0b040d48001054a2e3c12c820f012a3f5c2cf86430b7e172c80381bd03762efc8058235170f058c143897383ba073a2e9c6570b3a3f5a0d4c001177104b629f901505420a9c4fa40338a7e25cc52082ab1361000609680330662053c0d485d302b216bc2d886570c8615d42ce858b00023bd402e400180022e1c06d4ef5833e023a5c3c67518820edc61c4b41824e3baa33ac203011d174e0d482531f7e174c5f28b230aea195c2d781588ba70a945ce81ed1fb6306c77a867483530a947a685d317362e7416481a88ba73d340598fd7175a16642cf81270256199432181a90ae2162c5918b870592174a591c1bb006201722e9cb230bbe2f92096cc33025a174c7a680330132083c34281bb1682075c78180b31fae2eb42ce81270256195c0d485e305a20abc1438b1d0bbe2f72781c2a50132075c04a8b9b173208e40b184db1762023c7b585891f1206b25a0c5d3025a3d3406b84ff09ea09c415280a109f62d047e08b9b035208bc2658bb11ed6121c4d284b713452d061078f3e8ba704b41528033172a301c0598fd71e062eb42ce8b1b024e04a432b8b410bc63acc2e98bfd04160aa614382ae825b0a947a48b95180e04b415445d383ba3fa40f88c0120122f6a154cf0316360a945ca80330132054c60485b105520a1c3218bfd0ba6076c0eb8fe902da07746008bdb037e0892781c2a5172a00cc04c812b02a630242d882870c862ff42c081d703ba00b40364c0981663c0a019c2c10066094c15d8f4918113dde04c815b02c63ea27a4c25918670c8462d4c09858200cc12982bb054a2e5460380b305420a9c6028c09024e3c0a604c2a5172a150c3a881291682280410bc0fd089500ce16082a5012a00cc0d48b951fae16642cf86650c8615ec2b8858b011e085c5ed803100ba06fc6008c05046a3fbc0ee8c091635085e04a8099042e0174015802d1636177c0428c0103e23cda10bc2a5172a0b0404a82171802177c11a8b1b03ba15f60168c0883530a9405080950132150c29f85410afa3d346198b9b1f8206a45c881ed0476136c5d88f7710ed06a615280a1037605743428f490422187c5d885c1035130ce7a6857d1fae16642cf86650c8615c42c58c33163e2e1c01681bb00b93d360de82030d0930ce7eb859f0c8616fc2cc86650ae202842ed8c330d0a0174108800300622fac0d4c1a91d7711cc2674c33812a06ec11d8f8f0422136c5f54c09825601b25f5cc3103da2fe22edcfd70b3e190c7fc457d8afa3f5c2cc859f0cca)) (q (ReplayFast.packedGroup 6 0xa1c2a688998a86111c50042a5841a0004607889918ba0afc15e8253054922666078163041a0a1c2a681cf052a0ac22efc0651e56076c607815b02da08445f881bb1ee22942152c697037a313c1648c3a81e303c410ec32118f507861348fd71d6504460f081ce81e3087408880010a8614fc2a080f1054a132c26785df00ce0d141a48027003a005c16d80a306ca01ec0538489032a3c9a2efc2a5099e132c088821d01e20fdc000854318ba177c15e8eb3016622642ba84470d65226600082bf04a630ec24282011132303a2bace8105923b1a152c111043a0fdc2a184f509fa0da463985df07a23acc1db844713b903c61fb82a5099603c40008c5d184e0af40328f2b03ae303c1178c3b037a3e32152c10b0a86026c1b48c5d184e3cac0ed8c0f02da2fc40dd8f8d18763fa45968bcf027e04ac376421d853e00042a1853f0a8208740e2820b054a019c1b483450692132c2678027003a005c16d84d101460d9403d80a7091206541908bef179a15d461c4ba3965a07ec5c4c1e317450a961fb82a4843b0fdc10e40f181e22d32152c32118e50446087811118120a945c4800118de318c15f82bd04a60b045d68bd4854b150478080670a7e0da41a2854306920b6c1b28017003a009c07882a50002132c26780a300f6029c2448195169a3c9e1908c5b17de30e4792c1df0f6d3c0615283f71812044408780011d66317415f82bd04a60b045d68bce981304446048c6f18c63e6c62a4c6f850e30b40328f2b01e2076c6098c7f02b605b41078bf70062023c2c386670ab23e7463d4c0980ae0a941908c5b00020af47cd83f70bbe019c1b480a3099608cc7944b5d814e3ca22efcc5d1f36313a152c3f7050e08761908c2518e603c603281db004e14fc1b4834880030a941908ba701e231bc6048001064203c40a78b5d043a023c2c386670b8e316c14385de9dab163c0474eb397120fdc5c14c6f829a053c19080011fbe2f347808c6e96bb2d747ef8c2498df2e046128c5b01663f625a2c6570ab925ce3288b448bbf049c5e6812902562d5c59585df1d6625cc5f74c0980022f267ef8b4d86423092078c0f1043a0004152815112df3c94402c321189903c600083211fbe30940a58c5b050e082c04780f10b0e199c2d285c7100a044c00381cf03ba31ec047858b0c861794190821d012a31f42a6896f056103c60008fdf064230940a5880518f6316c1438c7d0a9a2f342a181291402111407b80f116992d1660e820d18c929665de8129168925ce0af897294ab028404a80990a7e0d140438b2d07ee2cc24b7c2c1046921de7e0880190ee2ec23f1c53f0a9a0fdc3c7465184163ffa161c25303610876000821d058630d47cc85b8866b126c0ea81d3000e0a74089400984160a1c004800b02320cd40ea42c380023f7c10e8c190416023c2c586430bca162432b859d054a08745cd80011fbe306414380a1013a02642a08f9918862efc1618c41029a2dd405980d91812094c093812902562d2458f87e303f23aca161cfdf1832082c143853f0a9a27d415a83f704a630ec1a48027036108760008f99043a00042dc8bc7058600047ef85b9043a0a945eb8b8f177a0b4414389b9093619423e0c031037e0172161c001043a16e41618bc68ca3028404c853f179e0d245e682db063a2f222f1c3b71ef108760008fdf0142026429f854118de132c2dc82d10afa087440085e3058a088c6328c1d188e1944013816b069207e462e849b0f81194600082a5174202740d8825304ce3cfc5bd45e398de000405084cb0b720b4410e88011fbe15f415285410ca225bc5d88c31174607e40b580011fbe0a947f98bb1013a06c462b825304ce0abc5c585d30bc525be00080a1013a026429f8ed1037e29540d8896f1f5a009c0b5849b1fe92956152808f0b16190c2f285850cca16ac29f825305660abc25b860d147a043c0a94651854a00045d0808f0ca23b42400c0a10996088410f8a551002319252ac21f04421f9410f82210142132c15280011fbe20047f9421d8002028463784cb0b720b447ef82a50a7e3b5410e8a59147e26ec52a81c918622e6460e854d0222043c1558c2d029a2eb45b9421d9fbe0b1410e8f4b18393b560008fdf014231bc26585b90afa175416282a517420004767808f0ca306fc2c48be70ca2195c3f18b7b0b3a094c7eb4c6f8a82201426f4bc398c605345bd4575806206fc02e85750cae17441138b7d03be30725d1c2c5050e2172328c65117cd20167cc80008ca3311c13387e28afb405c1028c1c80030a9405080990a862014000814b0afa132c2688ba30ca22e545dc8c0717860b4460082c50baa07740eb8bfd088e0a1c4d94bc38fbe15f2328cf27174602842be84cf08e62f0c528809902b6058c3284bc39e4e2f0c5d180a10afa132c2688c6f011e0b1476a822a9e4f06f46374ef58fbe2e6a637c57d0fbe31b61908c3897c30a1c4f44bc3974602842be84cf08e600040a58f7714a206f45e14ba38afa00040a58ba3041e080c5e1c7df18692e8e2be80010296301c10287df180115f6000814b0afa176e2ed82110426301a2edcc17041e31922bec0010296201404c857d182e2f5c6328c87011e161433285710bb630c40ed816d16462fe22edc2a51762023c2c386670b8e16940508095013214fc1438163039e0774765811707ee) (ReplayFast.packedGroup 6 0x1a5c612432f981a3d3c1974c77800a30e2637c4d3169931a62a6847715652e1e62083b716e92d3629f8abb156a12ec558496f8bb62d3477148059e6e082460040bb817630aa3f1c53f050e15344fa47bf811e00242c344c3841a3c52002c00512de130a36cc53f13d1130e0028fdf01e20c8462d8c25050e082c04785870cce16942e381170232001c26142ad8a86111c29f89e915562a940e582ad18391b5624d8c1a8da7150c29f844715562a9425d8aa2800b00142efc001057a0b244024345965a301c29f84fb09ea11dc24386d30daa028a19dc22f03ad087609587e2800b001461940098cce17da002c009000a3f9c2ed853f000210fc1d68321181a08745c083c3065231da198c06706890016004836b0bb60cc404785870cce17dc2e385850cca15ec1b3809b01e20c842ef8c730f7e0cec19b849b000a2e1a004c32118b6002419080f100023f9c29f84fb09ea31ec63e84870a9a2acc4fa8ab90db212d41438abb184a2fbe03281d7104308c405140098642316c19080f1001203c429f8c7b181a31f42a689f5050e30940f68bef03762082004c09b06d231cc606820f011e16142c386650cce15ec2d285c70bee1efc19b800500122e1e6128fe903ae2cac0ee80708f7f083c04b809b06960d341a78c6916563fa40268c25170e02222f7cbfd1fd22c6a2f6c5ed0bde199c32b85f70b120cdc047834f041216fe5928fe9183904362398f0c8177027c27f84f5017603ac07b826a8177026c01180ad0176076c08c8115050e2962078c10d0f7e03c429f8001087e0c842df8f97165a3f7c1d68c6f057e094c1348c25170208347cf45bf864203c400087bf021a16fc5968c6f1ce620be2a084df09f613d46068c39090e06f4269882e9ce714fc21d843f0a8613fc27a82bd057e112c16483c304dd31be190810d18b530260478ec301b516fe19087bf1fce16fc61c8203181916fe08687bf1fce0c8462d8001057a0afc26584cf0582094c2688473187230340de85be980b09a415f48398a7e0d2603383488f7f043407884fb09ea15041b58b2d0642316c3df8c3909be16e42698c0d090e06f4417c82f106612ec41c47bf800204343df4bc99416285425c8a1094173d645054b4d840e084460049c58a861504034834f06c2271c4e584bb13892c6612c8a17893625aa4f1cc311fd22cca19ac5a50b8e0cd2086c53f01e204341b3806706920b6c190832518d1131e16289b8821b0434105808f0b0e199c2d285c70642131c19a8c72898f0c8407885df18fa3e5c63980f10bbe0434105808f0b0e199c2e385850cca18041438c0d02c607541998c7d13c6279c26384d106e1279e2398a51037a30e24f1c5df1fce31f22efc36b18f9130e14e81ce866b0a1c105833483c30dac7cb410d81e2043429f836700ce39ca086cbc90986084c5a6810d06423034109808f00ca161433285cd0ae230e40de81e103ba07640b68b2317dd07861098f06831306241498224821b019404781ed1fd2075c0ed81dd02b6043463985870cce15642c286650af62fbc595803103c1043604785870cce15642c286650af6177c01889e3181e2c6c16c810c93c711dc0dd8a508bbf161c33385590b0a19942bd8bf116320b64016810d821a01b2261c0f10bbe0dac7cb82b50b1a130a3fac1bd0d0b0964342458d840a083c60044c3856a0dac04785890cae16f419084bd9d760cbe6068c25187201940ed81bd02b6069a15ac36b1fcd087605982591ef103c6078821c8563304c64384fb09ea31ec243823788ee28220f0cf0100da0cbc086c10d001903c60f080f1097a08dc15885b918650ac607881e1097a1fd411bc2870416071411b85df0a9a150426f8a1709a631b211bc08f0b1a187c322858b0c86179402c85df0a9a0ad415882530582278c02c85410986134411d80a70c9207f411b49e388e606da2abc097047512f60f080f1097a278c1908b2d18b630342ab8c3893c712f43fac0010f7f0c8462d82bd059231323d3c253057d12f607881e1050e082c2ef854d011e162c32185e5056a153427a84fb090e283c19084bd1819177e1908c7c897b068c3fa41e181e2000427a84fd0bbe2cb40f08fdf184a307415f82bd04a609a41608b7307a22ef405983b7175a3de408789e3097a279a0f0c7bf01e2177c59681e100021e9c2ed820704220af460082c918091e9e29f806703b6009c1a3834b03ae077427a84fb090e023c2c286650af618047808c0906b23fa404187a706e2319625b84b91eb2043c3ce4b2d839a31923dfc5df01e230c45fe8c1d04223c8c2ce8001057e094c3df8b731f36306a3d3c5430a820d9426f80830f4e043c50a8a0f096a285a2efcbc901e20a7c2ed84f50a7e078427d848700ce150404785850cca15ec2ef854d165a075c0ed81dd004e0d1c1a58c6f021e285450784b5142e137c7f48c091e0300b40384c6f8696077404785850cca15ec27a84fb090e15040398c091fd2020c26f87a78f4e1e9425a879e98130c845954b2d8a9a03c427a84fb090e30945fe84770502283a2efc0670a7e30c40eb81db03ba009c0b6834717f20d2c784803100e22cca152cc8109f613d41524557837a155a152c4871ee2283a0f0c3f701e2320400085df184e083404785870b12162c33386570c86171c2ce85bd0bca0a945968c5d057e094c0f04b2d9902)))) (q (q (ReplayFast.packedGroup 6 0x25a2088c4ff09ea0014138811117422e645ca8b6304b213d427e82b5174e0f445d783b704fe2582088c005025a13fc27a8271017214fc27e82b507a2044462e8c0718b6318c5bd82d9076e0fdc4c78811034617b418b4111856a0a1c2a184470db23acc15280b3181e31cc0888c7e854b0fdc7598c130166178a096c4ff09ea09c460e8c2717fa2dcc12c8b730a7e13d427e82b5184a0f4461683b707ee263a002c12d000a19d42ef84f509f6121c19780a90a860a9462e8c0718b62cb41a28477093628240878f550f390a9627a84fb090e015c29f82870aea303c6398c81054a11dc2a68a0b0d6a31fc740843f136e0a9c07489688aeb150c29f82b1087610fc1e1844a85630a1c2ba849b142a153415845758a86321c1fb84470ae919d6400860c8bbf04b4002832f0bbe03cc62745df89ea001427d812d065e121c05c85df180e316c5968477093602dc504810f1eae1e722efc2870b2e025c60b8bd702c6023c2c386670b4a171c0e781dd1d96044c05880ed16c1165e2ad83348aeb14fc5f0432f800213ec27a8ae715ee2c0458682870936121c11b8afe800b3f9c05c800485870a1c2a1844707ee1b62134c0f5078d08ae61884fb09ea309424381191e0504b60008aeb184a0c7c07a8c2a817302e41058209180d02e61978c1c800b0dac0478005017204b20e3c3f718a904b604b8fea8173150c1b5844700020b3c79680010172000414380f3017710e436c40b981e62bda002c58b0c8618742c386670b4a30746138b99184a30b41fb8423075a0ebc05d40038c86165a000c003000202e4002812d0b7100162ef80028003000c05c8001057e09a41318fdf045600140008003057e016c7dd40058006000415e80051f8221dc5cc82010396071c5cd82c3099615d4117869085872d8c2a184f509fa0dac5d783d1088e404c5d3422b817208ac29f80630002049405680231dfa049c00182bf04d20164778808f18de2d9a113cfd11f4a0b2413740b98006000429f84ff09ea02e415e82bf0582094c11380631dae3bf4092826f024e008c05682c903b6201463642278006000415e8005172a080c52b8b9a817302e429f8063000204940568efd024e3b5c00182bd057e0b04129808f0b0a162433286570b5616740a980d916cd02e605c800517362e540de8005000600040478f8d0b122e6432b85bd1eda0afa05cc003000a000427f84f5057a0afc1648fb304dd000e00280031f6a2e8429f8063000204940568019004602e41138c071fbe15f463b42278172000c61a8005174214fc0318001024a02f45a88f730ae206ae33285850ce9000e05c80030fea3f7c2be812d0a7e019c0028001064231f461c8ba7024a00941a3834b011e161426986650c020dc2096c3691f2d000e1908c730586000c19080051f823f7c63e849b1849000e05c82c30642176c4178ed7000631ec61c40038586176c05c8321105e3b5c27f84f504e2279c7d381dd0a7e018c0008125015a3bf40938ed7011e16142c486650cae15ec2b8859d167a3aec0018f5100da2c6c02e81f1161d000e04785890cae16f42c286650b9a15ec0ee80051f8206f41138ed1096a04b452881ab0666000c0ae825900e22dac0f88b109d772dd43198c0093cf279c63e4e73858a054a34bc6971715303661d8c190936310a5c3cb871ef10b0e1618f970feb02e4190882f1dae163461c8c0d0fea2e0263dcc0f0fea2e0a5abc43f18f610ea161c0b9000214fc04d809f04563b5c0928023015a02f40ed857d064230e45c08b57011e16142c486650cae15c42ce8f7301b20b0c6064c33890a06ca2bed0170afa3062115c00506422e9a05ccc33064202e4000822b105d279e29f8063000204940568ed7000a3f0424d89e698f70f941e6422b8a8614fc1154877800a21da636cb73175a2ef205cc09f013602e4000853f064231b47ef8651105e3b5c0928023015a2e0463bc08f18df06c42c482531ef531b619080b90bb6026c000853f105e3b5c09280ad181a178c5c04b3d971618cc60b49e797fa2dcc12c808f1d863e1a417c005174d1a5e24d8b728c67096406c45e384b23cd208ccc3108ee2ff205ccc331fce0c84002809f0136000429f80b9174e082c76b8125011e2e0405685890cae167406c811904b23032197c20f17f908ae0318efd024a006405e80f181e2028a08cc005000214fc5d38ed7024a2e0401180ad05860362088c2590bc503c6053814281730014000853f174e30947a08124816f301c596853f09f613d42438c5b08ee2aba019c2c51361001e0968032800b0c840028007016e16e44178ee2816f02dc19080b918b63f7c0028541000e137c19080f10a7e31f461284d3050e27c205cc0b7000a150400384df064203c427d84f518fa121c63740b7800a31b2003c3210002001c15f80b704c6313205bc0051872000415f8253181a06f41018f8d011e2cf46124007864200140788c77016e3f7c2be8c5b184a023c14385870cce16942e38119000e044205bc32118b60c8463b84b3000a03c429f8205011e161c33385a504560a1c4f789f50232001c05c80b7065e27b422a851908f212f62d08632865f279c606422b800a0c8463b8205011e162432b85bd097a0014078809b181a316c10781bd011e16142c486650cae17342de832f08e613242688ecf0456077409681d704a6) (q (ReplayFast.packedGroup 6 0x27a41518aaa816f001405b811900022c0404a809d05a22f3c78d826a823302dc04a809d000a13fc27a82d10b4a05341388119025a0a1c78d800115ce2bbc56f8ad7058a09644ad411989fe13d405b809d012a16940a681188b7f2ee45c48b1a8b4b0014168803304573c6c11540b7800a02dc61382871876150c29f82d1179e0b142d2853f136226fc2a18c7f084226bc7d789b284d7309c61d8541174508ae2a1854103f604fc115828704d616fc1fb8bd517122cc22dfc53f1362218416281e3162909ae29f8bbf163e310409583f70e8508ae29f8c19163a2ef4616812b058a0fdc3ab4033800214fc5758aef15be10e41438032816f02dc5fe8287000a30042a1853f05a22ee416289b107ee1694609411789fe13d413582cd000d02de00280b70b1a150c29f82d10456045c2d2c36b068b10ec21f833b87ca112a08bc0a5065e0a1c0b1808f0b0e199c2d285c7039e07747ad833b024e045c08980b31d650cee0528f64865f150c223853f18322ef461682b1858a0fdc51c422b800a0b442a1853f09fe13d42a08361027e08ac1b5843b087e112c1e1811984e20462115c5430a7e111c158828704560c5e1fb89e88563150c2238c19163a2ef41a782c5143d02de2c6800115ce2bac577808f0b16190c2f282870002150c29f8adf01760b141b5843b087e0aa4225825907862b5a002c005013202dc5d08ba9172a083c158867503da3fa40eb8b911626077418b42b1842a3bd2134cc5d0a8615045928361027e0d3c0958770843b00042a18b0d08722c2456f87e315d63fa409f821d159d08de2a68aaa825b025404e80011e362baa08cc5430a820d8409f8237050e04641348259177204b458d426996ce04b45884237977a2ff458e8b73069e04ac12c873684572cc45ea812d82560d3c39e40bb8a86111c00080ba823314fc4b589630666257205bc00501423f9c2ed811918ba301c5968c5b1eee0b640968b7b016602dc24d8c1d0b7e07b45f3803704d102de27a8c0701423f9c5968c5b08ee000457b84fb090e150c05b8a09021e1e74623814181f204f2096cc0701423f9c5968c5b08ee13d427d84870a8614fc06b8bc3178e0fdc05b849b183a16fc7f4812b027e1e2208cc4f5000a02847f384fb090e026427f8119181e32047b8812d04e22e0c12c89691342269414382a3096e309c4bc833b134504b62a1814d088e31fc2a68ac2823300140508fe70bb613d427d848709fe04b4138814100d23fa41158119046e165c2f7423784b208dc1438b72823304641438a16845713d427d8487182e2e2c63e8ff304b202cc4b483131ef1050627a84fb090e150c2a08361027e05041158b1b17720d3c4e2812b0e6e0aac3ba422b8a82150c1b086d90d6a0d120a0cc1717162ccc0a08259069e0a1c4ae412d800a02847f385db09fe13d40a685ed056208ac0f680f304d60b3c00383f717ee2f547f4812d166108ae1158c2c8283278c5f58bd7025b0d3c01b8f60800b001409685df17622e545d48ba11fd2150c27f84fb09ea15042438ba708ee05041388b6304b20d841a24141825a000456d80f3173904b600281c5025a16fc0f68be7006e177c62e85db00ca076c0ad8c5b05b205045bd80b304d300342ad85588283301c2ef8b2d18b611dc27a84fb090e000457b8005038a16fc62e8fe90a8615041b080ed069e050444a876e825b177c2ed800509fe13ec27a848704d209c41978c0f170632047b8825902590cbe2a085431fd20d8403281ed03ae07740ed84f509f6121c0ad81c5065e1a4436c85ef17b60d3c01b8f6117711b662a0854306c209645888b81069e271423b82ab14f51a467f481c5068a1ad434885ee868b14fc1a289948d6b11dc5958691869e261425d8988868b26841998982865f2e2c4f18beb18fa02cc1a2426989ea177c27d8487000a01940ed80230036075c0ee8fe903da07142a184ff0a8209a41b0832f015203cc051826b01d603b42178141112a315c34885ef0eda0d3c6274691989a11dc3c942698bbe001403281db04d217b627a84fb090e000429f8ae7161a2bfc21c8c691611177e002806503b63fa4000854309fe13d42a084fd06c217b41b585df175e2e9c5d08ba915b62e545898269069e09c45b183d104b20edc4c045df800a17b41b585410a863fa41b0806503b60714000853f09ea13f42ef8af718ba16fc6318c5b04d20d3c1fb8b7b07a20edc53145ed80ca076c00d8bef0995177e002806503ae07747f481ed065e3f9c04b806503b615d600d801500bd0d1616c8037069e01c40068b450afd0cbe000832f160109a6011801b09fe13d427e80f304d609a4075432f80022b9c5718acf041e0c5e01b834f054b3d7c038411187ee3acc12c8c12800b0a94088867509ea001400084fd062e2bdc62e8b2d093602dc1fb8c63188e03fc1e687f0862f13d408884fb090e0a9433a84ff000a09c41438317181e2e0c6408f7104b225a218bc2a5022219d427f84f5000a09c405c82b1062e14fc27a84fd16ad08de12c8b8117161a5c11b4317850e14fc18b89ef12c6126c1a28c16862f0a1c18b832f068a165c60b434584b22e045c5869708ee224a197c097013e150c2a0896b0666257478d8360862f00045738ad716322c32152c1110cea13fc27a800504e230745fe8b7304b2046627d84f5184a121c08c812d8502) (ReplayFast.packedGroup 6 0x150c77e8143014a14fc0318125015a008c0058fdf0afa3b5c0858b4903a630340cc82530241074e02c80a3036230e41b58253170d056e0058fdf0afa056c002412d80022bbc0968ade8267002c002810b000204cc7da8af7180e30d407c820316a202bc07f8c6103a63bf40f0c14918c6075e1d88c0883a72f1c60382031e7904ce002800b0b1a056c099809503a6023a099c005001604cc0a08e6083a7018c29f8efd024a049c05685850b12199432b85ab0b3a036412c8c011ce62ee20adced716ce04b45ba41338b1a3b5c03180010a7e2b9c5778ad715be0964162808f0b0a162433286570b56167405c8ad3017a3df409140b9815e0362005c0b9000a002c0008af702820164731400b800a02e402c800b0362008c75b810b033204cc00a809503a504ce05c8fdf00022c04575802b09362c32090c0af1e69002e05c800b015200140a081d2801702e40028001160200ac58680011fbe2bac24d820b011e161c33385c70bee04cc09081dd03a2002c0af833915c60d3c5bb8ace8267162c32185e50b0e199c2ac820b0002094c031853f05820acc2a68b09029204947dc8aff015a02f457182d915a6057c01d800c821b000457940b9800a04340008af700c6150c29f80b91fd2076c0118123028603e462340b9978e02e404785850cca16ac623800115ee03e45a8813302a904360028ed709fe13d4138810d1cca050602180630a8614fc2b64111830a3972086c10b03323b5c03180010a7e2b9c5808ad7041e09640038b0d09362bac7d381ed1fd2076c0ee8ae3159e008c01b82a51d6e0ccc0a489970a9a2c22003c001011e162432b85bd021a06b40ad816303b62baa002c005000e04447ef8ba1171e2e64105812d1735044600380051fbe00ac33a40b782d601d602c8c32805712147864007805631740028fdf183a001c03a8b2d093630d40008af70a8614fc2a084df09a6284455a810f188e05043d040759fbe30742a1853f1f2e0dac2238c6307ee0a0c4f4402b800e0b440028fdf00b200040158b01179e1ae4135403382d6065a015c005000e0b440158fdf006604441438075016e074c2a1853f012a025c1a241d380b2017a088c54109be30646188bbd058a134c14089ba816f0cbc161828718822f5416280b680eb150c29f8541008601047a98047112a0d8c3a1874b06661cf2019c005000e0b440158fdf00b23e5c04b836b045500ae7ef800115de00cc0f08110800f00ac62e80051fbe30740038b2d0936000457b80a9178e016478d8268805700ac0008b01015200140038fdf184e25cc04780750152161c2c586670c86171c2f28fd503ae2cd203acfdf184e0004580805902be01d45f840bb81d20f32015c0051fbe001c01589730176023c14380a900b2161c2c586670c86171c2f281d7046a07740e98fd502be017c022849b17f1075e054805905820aa4129805f002a06c205dcfdf184a02a47ef80590632017c0238c2080573f7c4b98001161a165c5754007856a00140038c5d18c60fdc631800115ee3f7c62d82ad011e162c321861d08460edc1d78b7b01ea3182003c0051fbe001c613828700022c0463f85430a7e13d427e8447113227a421089dd078e03d41e84007800a001c10e80a91fbe016403a8543088e194405d802b190e30b4143849b02be3cbc0ea402b8a86111c29f83f7058608dc6184007800a3f7c00380a91fd6136c01540bb8a7e2f745fb8287062d00ae167802b01523f7c02c854104723c6c0fe402b80b209cc324400780022bac14380ba800b00140038ba10b1a2e6c5c7808f0b0a19942d582c502b22e3a003c007000a31740158c35180e080c59682d10a82137c26982b100ca075c0ed81dd02da22b476742b18406023c2c386670b8e30740b1849b03a23f0c419402b80560ac208bc05500eb011402f402b86d630d45e38c070406000457b8055011e1614332857b058e025478d805f164a00ac022812b069e01d408b8f82858f150c29f834485632f1c61a8c6307ee0b442a1853f088e0b1c51c4119896a2aca05bc53f136226e41fb849b190d001e002858d000e30ec0968bce800f0014003858d016e046408b82b117722f5c03281d703ba07c42698bb503723b3a158c58d025b0b1477f411980022bbc08b8041014a00047308aee822f01942a08f0f03ad02de00282d1000e02dc08889a7000a001c16880b70a8615040fd813f022e16fc002800705a202dc2a1813f022e058c2c6855b050e171c19a81cf03c62cca08bc54103f62ef458e82c502561c1c147873a822300045868aeb15be126c14384c6816f16346068c0118323f846218a1513720a9c19a86670b763e2c61c4007816e01940ed816d03ae0774002858d000e303c61d8bf1179e06e40964007800a02dc03281db02da056c00d8015000e0254088805f00022b9c56f8f85058a1702088c01b002a000402f8aee800f150403281d703b605b40ff815b003607742c68001000e0dac05180a50b4a2bba003c2d10b1a150c29f81190b4a111c0038bb90562304a003c58d011e162432b85bd05a213fc27a811704e2001c1fb811117ee06e40d241178b1a023c2c486570b7a161433285cd0bb611cc26484d10bbe0fdc07981168bbf2f545fb81b916f9176e0d381b901e62f922d2c00115ce2b7c7c2812d858a3b4208cc5430a7e31041fb84471472))) (q (q (ReplayFast.packedGroup 6 0x189c23184e5072118c61ba8fb1072118ae285854a8c5303a429683d084d30dfc1344623883e153a310c37f0565187e17f828284db14b4074826c8c3b196c29a40998a160262309c0d30455183622d84590051182606882b28bff08bc16845fd81fa04f22fdc22f09bd17de22884a28beb0ddc1ff45f3883a39fc0518061027d12f625e847a8b63054c2d8806c8bdf013404345ed86620d2416d8e688bd7013c0cb45e5806a17942f4c0b90bf215ea2f2c13100d9178628581968bbf105c0a145db828a02fc08e45d989620d8a2e9c06d0b6205522e6c0a90b97011c73045c9870e102c21482868b8f14342a545c18836152a2dfc41506bd164e0ae8b230b26069215cc2c9057116f611c80890952397a2dcc14f1cd916de0aa806f0b633dbc2d645a986d613322d2c35100dd168e01381968b3f009c185459d8a12152a19cc0030671166600d81908b2f094c7bc45958832152a2c7c46f0619162e036858b0afd1636094802f01d90b7e16f82dd0a0d162e7bf805c8b13106c09f4587806e07a47a3458586ee0bc41c8457d8a76125a2b6c5d30b910abe2e5900d055d002e105800a8873000421c4565809e06422b0c5b90bc1157632f86528ab7197c31a45598cbe18a229ec6690bf90cd632b833489d3195c2ca44c98bd61762263c6230c2511c631185fe8847188c2fa44098c9a18f2203c64d0c6d101632685f28807193431543418cda0d021d5c66d0c610ea62f48620874f17a430443a58c3e19121d1c6430c390d1e32185b0865f199c19743458cce16da1a1c65509d10d0632784e8801b159400643398ac2003219ac55d00190cbe2ac800c862f149475642c780ce0d02046c061011902260308088836301640d842c380ce0d0a15ac067068d06d602c81b4836701640d941b780b206da0ecc06503b10ace28683a4856314fc20242ad8a7e101a154c53f08110a1e29f840281d7015c075408780c2021a042c0610109022e030808a8507142c238426b8a1a0eaa134c50d074d08de28683a2845714341d442278a1214f208fc063023d0476031811c8247018c0914007865a001a0edc06503b508760228e6483c3000458641d780022c220eac0011609074e0008b00839b000457f41cb80022bea0e3c00115dd06a60008aea83330004573415b80022b8a0a0c00115bd04ce0008ad6825b0004569412580022b3a08cc00115b503b67c0805c813312b42a5408f896207e2005c2870226075459b85a8800f001427f84f5000e3b5c1134007800a150c00382bf057602840058fe91cde04fc11784cb039a167c04781250c19023e0028007057e028415d800b1cde08bc265859f039a14fc08c8005000e0afc0a78fbf0259002e003800b000a0afc0a78099039a167c369400b811e183400280070015023e00280071f7e023c04cc0050fbe0afa047c6d50399002e15f814f1f7e071a003c005053e150c27684ff09ea001c137814b057a002c0478fe91cde04fc11780ed112a03d4074853d0fe2280c04c812d838e2e7204cc53f0f1e1e2c3c684b71ca9023e00584f509fe001c1378099011e04b2092c53f024a2f2408787a518ca1e82096c543027e03b444a8a02824b2ae45a684b9155d02660028ec701523c6a047c00509ea150c29f84fb0a8204fc04782b5090e073433a849b17fa2ef458e8c25025611dc3c4833306c21dba047c543027e002c27a84ff000e09bc2a0808f16260d84223834f0eda03b444a408f81322ee45ea8bbd162a08241fb8bcd011e0d3c16c858f066e17a42fd4099800a13d427f800704de052c04c812482332d3425b8118824b001427a84ff000e09bc0a5800b0a8604fc29f8c1b01da22543a181cb1de102661fb8c13185a2cc4104812b1de1002e086800784a600142a182c9057a053c0058007013207b47f48e6f027e077409681248133094c003800505920af404a809d01323c6c00282c90a8604fc096c0f9112a28b204cc253000e001416482bd012a00045738aeb0412058c11a807383ba3cc2003c00b000a0b2415e814f0132150c00381ed1fd239bc0ed813f03ba0054092812d01f23e4444a85990b3a199432b857b0b4e07740998b13069e01ca099c0b3022a29541998072824b000456d8adf08722b8c56780b3006e04ac036811500bf15ec33285a2800f001416482bd0132001c0a780a100be126c7f38ee280bf150c29f8b99185a0fdc07f80f9088a04f452c8786800f00045738aeb0412126c0038b0c8017001416482bd029e028476d853f16de2d8c0d48eb300be002c51e828b13dd017e0028edb05920af40a78b631d662d9c2a1853f1fd204fc588812b0eae0a2c3a1400b96e61a5c10484cf08e63b740d6400580160434002814100aa049404a805e825b150c2a08360824b00140a0805500c6150c29f8efd024a02f435b81428017002c002810b000204cc7ef857d025a3ed457b80f916a202bc07f8c6103c200145e3800b1fbe15f479e8efc825b002c0998fdf0afa0b44002812d01f203fc0ad81990292074c59c8bd317aa02bc0eb41d389ea3b5c27e83cb0a86111410e82c500c614fc0e98b410245087661f8c41076228cc4ee82a31535074e02c8023015a31da0ccc00500163f7c2be815b00c614fc09280ad033230245e983ad07621fc45ea4199800a3bf4093800b1fbe15f4096815b03320b147754199800a) (ReplayFast.packedGroup 6 0x20c1b24ad7813a006472f811e95a710342a54ab995663274644812b19352ace5598c8f025e330a559c13102523232305c01d001e12a4236830a87670ecc30586c18a76015400e800f07da0f9c36586c1091a123c55946c18d1a1b0404980550dbe08ec1118cf5064238aa559c6dd061a0c4c3f8c68719fd182e13c83b307da182c2458ab301860ecc1f387f10d8e0ecc1e98ab88fe30c943f84acf889e118a561c22f05a52ae636586dd06ea3a7474183948c17007400783b315660c3406183d300aa1b1c36d83e705ea1b2c1ba83950c22182c201861508c605ec1908cfc9567015c02a81008fe3015418c8cfe8d5b1ab4357c321064a35fa356c0550d3332ac18c8ca88d0f0c841928e328cf30074007846d06190ece1d986790fe209e413b868700b2003c00d86990642387435781bb032e37c234cc09300b20154007801b19d21abc0cb8cdd037233ec11d848d0d3119e61d9805900aa003c00d8d1d1c461a340dd8e3b1bf209dc357819687671a3402c805715663a6c33c82790fe2384c1138e391b32148c1d986ac95672acc2938277044d2ace35085090126015400e800f00361abc0cb831f06520c8c0e68d0d19b60c3418581b9083233e411d84dd0a951abe24586ae8cd308f433446e580b2015467386b19baa06fc70246a180b2015418f832919cd1a6634c81850d62068c37246998d32068c3504a7b837206ec67d4a59813e027402b843d14b210ea334c44f0cd2147c7724a6386fe0f32357c6af03461b72366c6af0dba068c34646ad8d9a1ab40d1868a94b30e1c1e647f1813e02743f8843c94af3ec41cc46898836107418446878d120a4c3434a558822152a516c05519fe06ec6f24595895216522d2c20314a1017e09783f70b4a017c5164a3d8822050a51cc097099d28b6058812f022910062008eb4942f0b8c2834a158126024416d80510051225644a84be94230a4c46e4a0f882a111a505c13f0bbe02f475a461b8812186a504c273059d280e02b80550205279e1c1830a89cf139c12849e385ea27862288462938b105c22349a385e6118a4d0c49d1dbe153a4cbc13f027a01240444645896e1144322849c932b12d422a849c8c7b0fac31e498f87da089a4c4c18308d10d0e1a18985898e0e424c1c4a70a95260620e836092e735946ae812b1a45258e030801100ca007c0cb81fc8d3f0184032822f0d3d162603080630b11258628b853292bb14a41e648ad80d60ccc6a0489988260f743104895874a3eda449cd610256347a43bc06700c20d82419c183105f114423248119bb2362c12c8dce9003019c031840d100120160e483331c4a364c12c8dfe90030e04154469f895607ea33cc2790fe119de34f867905220a3433b46b380ce018c1c382a88d3f19e434d828d0d3d1a6e03080631d0d19e634d867900c2018c09f84170d651fd6030806302751fc629282268fc7024411c47df8a4a0f9c113469b85361a6a3d2c12f1a7d1e760b981b289c30134044417b89c213941dd417982f205ec283478b828e04723abcec10cb11d2e2288e5c8e93396c299473d80ae0f22394c4d50ad21982382c60f0c751b661fb83368dab0cbc2b946d380a611bc0cb46b9850612b4257808c8aeb025c2ba81b281d7051405f80ea8d233c5406e4675814e022232fc2ab1d5115ae20e80830285154e29385530ad60a2c148828d051e19d435c86910e4a197c42546b9851a0a4414585270a4a148c28784f911de239c38d88bd11d6105c155824107de1114159841f11ca3a541ba88f10cde11542d0467591ee215432f87308ad719d429385530ad62354348c27907de0414167814b057d19d62b585530a4e0a6c348865f0ce91a4614c829b0d6a19b4382456b8ad60a4c46a856b05260a5c33687188ad726cc35c88ca8aa715ac3488553052626cc2b586910aa60a4c35cc29b0cda1cea2a9c6d30ad61a4435c85530186149c292850f09d613d446888bb11ba232c15384b9052a0a5c2a8883f0e3219bc0688fb1119e0dd446a8397082e152c25884af119a0bdc46b46d38ad61a4427584f50da6232c14a8297107e1c64255854b082e2352369c56b0d2213ac27a829b05320a4c39d885d0956152c20b89b28d7326fc14988e08d6f238414c886e8d6b235434bc29910c51a463488279059e149c15f814b012a033c29c8e61020d1a462b58691053619d63a282790a4e19d2348c2790ad6149c46a8675859e0afc0a785390891195e209844a8ad719d413c828d0522149c2b5872507de0b3c15f814f089115ae2a9867504f20a3c14685270a1e0b3c169829f042a0afc0a78657109608bc4a1893f097215ac2a84675851a0a44145871b11d619b61f786648cd3113c2324667889e189c23245538a4e148c2a9828d05220a2c477872904f20b3c15f814f1276195e1f784170889154e29188d905360a4c3a489b704f2199c291852513c2283c061850f01a20b3c4e8829f06ea0e4c3058e530cae154a333c52307a623644fc829b0e92199620b844a8cbf09e416782d3045a0afc0a3814b0276040403e8e608caf14944f08a0f083e10844f689f90816111a32ac413046d194e1c382b08ca312dc2a8464f89ea152a326c381046d192613c82268c8b118c2ac863a862314fc2a54307860e005c1884643809a0d6416d83088c7b10341c082b28c6f196c74b46359f62)) (q (ReplayFast.packedGroup 6 0x154006805f1a2e0c8c686844b02cf00740078413161d017e1e98055001a026404f809d0126007400c800f07d6059c220840b082a105c68c811f06120b1c0438ccb1a1a345464a803d00bd059e04c8055001a334457e81cd0126003c223854b083e19e46868167024e04c464a8087096202120b3c099007a015402b8cbf015e016467381550b5e13a47a280c901720dd4175825704b60eec30b85a102ce0cd20b2c1310b6d003602a8cff00ae32fc1d88d170a76015404c8057197e0ec468b8437076a0ee41d680af00b2339c06183f10dc2108c173803d0a6219640b2800d0dbe0dbc361841904560e0424c809f003a0d2473d400d89a2003436d84890dba1b34346825303423cd2006c2f305da0dc41d3800c886f015402b8cbf0762345c1d680990186027c04e8d19076610dc1f886e10702103428a822b05ce108e298842306550ec61d883d907661b82356c055199e0c64668437d8632324a0bdc31919ed02660bd809900aa0df45168cfe86fb0df404c86ac8acf080c2b346ad81fa1ab2367c05700aa0c6465e46c9883e027c04e805700aa007400c84fd09ea14fc09988391d6e0f441db84390d91159e1048cec899b339c213c31919c905ee192817a86f707a4038417b864202641be8e3301fa35fa04cc37d001e007404c830b08da0154184839f025a0e7439e409981320df407e817a835b0d6c579417b82f61b4404c805700aa0c8464c83b706f601542378c9f16320d2c0d683a98ace0dc20d6c4d100aa0164650815d1632015c64c8f211daa3e241d48427099a29440d681b904b2328c65382c915d51336268809f00aa11cc25c84cd19610dee3688321013201541be853b02f6015c64c83b7003a003c1868b25073a015409686c706f61b7c1ee86ce8da302641be86d100aa32ac589853b00b235cc00e800f1e423b547bf83a716360c2c1a58371164b134424c4b1b88de2c6a58fc1bb1e752c6e5918d6c834b05740d24b1380b235cc101820f042235dc6bd8d850592136c57546d1813203f41be4289851214da04cc37d00aa02641cf8ca5064235e204cc6d100aa043404c473d8d8e152a368c055021a1b1c1be817b003a003c2a4839d06121054207835515ae1cf41908e370da236ca39ec055021a152400e800f073a0c24363840f15ae0d5420a8d01198e1b461fb86d08c17145429a43a185120e421bec17b083e006c39e84490c160e843488329064a0df4720460b883e112418f83210c1515c60de82031d9a30242b88ee68e7b1cf419083291b011cf602a8b1319551a761928c668c17107c39e805700aa33041db86ca8743107c39e805700aa345c65f83b10d9505ee58d832102f50dee305854a82f705ec1bd869d16360ca419283a11c81164e0dd8592963b08540de86e496371a741bd817b00aa2c6c68b83230742343258dc055063e0c641d08d0e96231d5c75843a18896007400783a1161f10541844b018956152a2d2c1b90b492b7e02a8adf038d1b1e00e800f0a1a142c186469d8d3a05ec02a86c701fa3412575c09304751b1e0bd837b0d3a1b1c02a8441063203f41f5810d15e22bac67e4ae79e4a06a256fc09f00b2015400e88390dab001c0e946c78d3a1b540bd46bb851a1aea34ec00106f605ec00e800f0d3a110407e83eb0d0e0c3433c862a8d430c846e5469d864203f471c4099803a003c186809906110dee1d986e10d420dec1e9869d0dba0c4c28986cb0a62196c7d88adf063a0f4c1f086c695bf0dec0bd80fd07661b8434e86dd06f60f4c28985310cb63ec4350817b00aa0c6467e839f0d8f0e64363469d86f60f4c35083b30dc205ec02c805700aa007400783210d3a03f41cf8b0f19760fc418683ad0a5211ac24384b315be3afc371469d8d420c8402a869d145b0c6467e469d82f603f41bdc69d0d420ecc37080550d8e0f6c516837b0632343a1bdc3b30dc21b1c1ed82e706f614da516c3210d430ecc370817b00aa1a8434e86c707b628b452bcd17064a3902516c05501fa1fc236ac05501fa33fa350c17b0d3a0ecc370805500361b1c1ed86d50d421a4236ac05901fa38342c78a2d0d191a760bd80d10cfe0a6c34e46a19a2e0df65808b1b06f91a4602c86a11c390df61948df082f7016402a801d001e1a446b98cab0d5a0df40bd830b08de1b520bdc69100aa32ac6bc83291b0214ec1be86e1064a1ab402c8d7314ae2b9c17f86cb02f61b6a52bc05519561ab402c8d730b1e1b5658d8d6c86fb1a4402a8cab065236043568b551b0604b4588437b94ae196a0bdc5150a62196c32c86270c2a05ec1dd846706f60df4018815d0daa2c8a58dc1bb0d191a461908690962311043d3c3eb15d51a4602a8b11075a016465080571932329404e8b1915be1a443d38ca69633015402c8ca10126084410782031962329c7f68ca282cb059c0b28340962b0d0432c4b13863e32b2588c055195e015c568812d02062c4422083eb15d61ab2588c055195e027c04e843c8017058c0054b0f80b2015467480fd19c1108e2118662961b2c142a54b098932125c22b8282960b024c26e8499095e08e2580c46f0bd52bfe20c862095f700b479c458f803a003c2c74af780ae0154061810095e70d742a54aef95de369c0978d3c95df04c40948d3095d719e42a54ae780ae01541f0810295c714442a74adf84b2083c3484adb8962) (ReplayFast.packedGroup 6 0xb6016858a81830304200425988be00a2110c949051a281208ec5110239083e0b981d883bf1ac40de82c683173bcc7eb416782ce062c38081850e21062e0c081830e4d059e37486f9030e1baa04cc4171601024e27b84ef09f6140402ec175036500be0f7801b809a0212007cb150a65000e001805d001e0c8402b8055063e3302007c05700aa0174001800f064232ca007c0030642006c02e80030132030c02b8055003a003c0178c8b0262024c0ef83090cfe0e740a140938132017402b8055005e322c098801b018619fc01dc41d028500be02a805d00ae2b5400d81330762000c0ef802f0a762c3465c803b00aa015c02c8cb7003a003c185846f196a06e4346403b80aa017402b8ad50006077c017813315e50036098800c8037017400d83b10006077c04c853b02ce1b1c02b80550266007400783eb07ca32cc18683090b1e11841a58cb500762c3465c403b80aa015c02c8cb702ba080c0dc820f00aa015c02c8cb70372057401d8093001e15ec2d585b50c0240040c58371191607741108f7d0109083e78e81a706261a2a0efc3210d9d06b627884eb07a1059604f84d70995047674f854e80df05742d2405d80ba02641d88055003a003c00d806f0d8e06b408e81df00d205942a48167073a10dc1848ad7083a2acc33f4165800601740d6806f03be01a412d83eb07c209640b2820e84b7007400783090cf20d82107c05d07d60f8412d41df800602641d8805d003601bc0d6811d0d8e016402a81df192200bc29d820f161a337a107c05500b233340578019041e036c6048f45040a16bc6718155024e04a43c58cc4841f00bc02a80590d8e027c04e83ad076e33ac3d3843c83bf01bc02e81df07d619e40b383b100de06b408e873c83bf02641d8805d003601bc0d6811d015e083c1d683e10572036c7a285af03bd0ae633c86c700aa323c017854a841f083c12dc01b0006015404f809d0d960edc21e8cd284b30074007834b06de0c2c36586df09120c4c36e420f80061b2c1db822507661b841078b110dc5089677481df82b20a5c0aa41ad803a06b404f82c2835b01bc00e809f10720d541ab873d00dd059604c803502c905ee0c88282823b0274455800480df015400d806f000605ec35681ad0406026404e801906323ba40aa812702520474664406f803601741d8800301320154356853b160a077c0378aeb1612077416081f306fa00d409885b083bf000c02a801b01320ec426d81df035a02bc1128211013a015479a825304b20ae468342258632000a0efc3191a2506b602c8055084d01be049823880db04c40948d3280bb02640618a02805f0074007835b0845006e1908002801b07a40364003801a026402c80031b82006c6e3802f00ba07dc03781f31b7a06ec049800f010e2f2c02a81cd0a96105c346406f80ba07dc5e58055039a152c1ad80ec80bb2f2c02a81cd0126003c2de8084805f015c6c480af00b23704017801d001e34f402e81ad0afe01b403781dd0696096c6de8b2302ba15cc197855505d203246e5838d061106b602e80571b1202bc02c8dc1005e3dfc2748b23019236f41c6858f01db0c946e5405d813a006409380ec80370264001800d013a006400d812700ba03b608e8aee80bb026400680030036049c02c8dc11ee615e42b18203037a024c007808503ba0a5c112401b80ae362405780591b823dcc2b983450aaa00bc064838d00b237040de801d001e006c19286a10b1e0c346de846102ba062c0ee81df03b2370a001c1ad0006003404c802f00b2015c19281550b5e3dfc274805d05d60d747b98d9101da38621aec0571c5e3654076c58f015e0e34064400387620034194832506ba06b404c802f0186024c00e800f076a02bc00182c902aa16bc11a84e91e8a15ac06480b9071a094c184827b1c820fbc360400386ba003419283a101320ca41da80af035a00bc06180ed05820ee41c6841b0192050c2c8800316ee17e42bb8633164637a21dcc099001a06b4192835d07420ca41da80af01da0b040618093003a003c11a856b061238f410785e2874301540e68059003a003c3488c0b074238621dac055039a015c00e800f16fe366c6ce83a18a761a2458640ed805e2eb40a980ed04b216bc0dd8e3d09d237a4064838d0b1d0d760d680990186015c02a810307a60034192867f07d60f941f7867b0cfa1a041ba8515074214c20d6c0990262049c0068055039a024c02c8057001e0c9419481ad06ba2dfc6cb8d911a52366c6ce808706b614ec5868d95076a3b4c7b9435d8032049c04e8099001a0c940d6811f0262024c02c800f07721a446a28e19010e0d7402c8055039a10dc605854a8773026404e81270032003419281ad023e0ca40988055039a0ee46a58d531652355429d8437161a351c1da81bd0d0a1e2c6a84437803a003c2078423873a0c221dcc00d0772024c0078087010a12c404e8019023e103c02a81cd06b21a742a543b98126003c04380850962027400c811f081e01540e6873d06bd0ed600c8203041e1e2c71641ad8252049c02a81cd0126003c5d28aef1b6e06b404343b195ee0262176c211041238a2175cb1d0dca0b1e0dd8dde84b7003c2cc400d80aa015c65f8099001a334405780db1e8a16bc0aa812700aa015c65f80af01b63d142d7809d0032055408e81291995017e0b1832e801b))))) (q (q (q (ReplayFast.packedGroup 6 0x289e1498a26916b0a9c75f45ed882e152a19ece6b0bda0cf445a4ba387b2289a5d0ccbd0642366a5cec4511345128e0e2832d09452e6e6ee8df7093637ea24ec45109392e661998a64969b0a7c7ba48818a2e1d22394cb4d110112d625b87291d2d11e625a8478972b107c2244b91842e0b4a5c7c097087d2c161f786488c370bcc4c4452988360aca22ece8105a50ff624e861b07f90966294850708ba096254dc3d7153514d628885348ab312a41b244d38ab22e0a103c4d3040e3b3a579c5311cb620ba495cb05125501fe03f803a90f321e457947c5830e1f123dcc1850f712c661ef862090ab1f1414c8b188f8b1f1442a4b8b883a2cc243fc87f109d2d361498b4c910322044794b898526252a5c3c0d107da0aca5c1c451093d220614c88809703115428f84b516fb068c23d4b7b81de04f2170c36905c20d222fac5f516ef186c24e4b759d26097a50bcb75142e23b24c2c87f130921ce43988e496eb0a547454b7390e20a644714b6f8d8e11a25b5c09708792656196899496cf0d9c1984b63896e2cda59cc32d05ce0d7a2a7c4b70aa1146e25b851b0a9d0ce62888eaf167109161b382c284870bc473c40c7848a090c19c80c684db09cc1364b6186ee395a57bc015004e0c222dbc0e91501169e2d38af6872b1074256807f0b6d087e10f8b3685130a241ca4b57847a145c12e4a8d95520ddc5464b5192820f6c488498b87b6262a54cc9a702012a0654083db15312a0654083d915192a661ea8a98934b144428b85131349211e423829511cd2d36428829511e52d260538238968b050c05281029683025c11c49838a16260a59ec2db05852ce625b8ae2966f1ca4758487985320a4c43c4b35895a397a599c2db0569227614c889c8d930dfc364487f852621fa598c4a90b392cae0c381850f751b261ef86c895ef2bdc47a4b258a56117c2834b1d830e06143e14b1b88360d6a27cc50109f22c6a180c41900fe0c041b247b9830e1ee258dc1af090d2c660c187dc962b396c2984b138302208a505c63b0ab611ea0bdc4a706620ad41b485fb02f5281625585fa86af14441ab89be8e931d244f049859416213a383c2f513c6261431644718e0e11c23d8c187030a1ec2238c47114091c1e149829b0e0d2c3e20e8ea4910726c419845a78526220a274c0530619044e08985a709d2031a579caf311d52c3625d85190a9d2c1614c889a8c6b0bdc31a48838532220a57bc29510a52bce14a884a95df2bbc149829911092bbe42a829511ed2bae422829d0e3d1f160c287c495bf00540d84adb853a1c5a23fc47f03461f5a56bc3ab0cb12ace22785131cb9294611e851f06811c9e1498726942f0a6443d4a0b852a23c23d3c7a711ed1c1e14c8706940b1c0414a871a9407144c29949d78966137a046c04b01190b861708a1682f7009c00b817a9363025c4d849bf88aa12ec24e4471852e11c2385c2990e1521ce14c887290ff0a6443f49b1846a19ea238c29d10810b8e238835282f70b8c16d817a91930c2414148ab8096021a3efc21503f11e9e25d88ee8e4b0a4c39247a5853623aa31bc6350c6d1e2e38e829711c51d8e0c286ee8ebf0ddc00746b18a52121a356c6b10d59184e20c83010c25156631d855913c11d5e14689ba8eab0a2c46a473f8516236239ec8d5051623aa395c28d13ad1c4614689b28dcb0a344de46e3851a26fa370c2930dbf0a344d846dd91a60a2c47446db851a27ba128c23d04a11b461498a2a8aa3146c15385508d9f208426f46cd85221c8a365c529078d003e22a8513001d1b2629283c6894b115428c84a48d8f131c31646c386d21b0a1ffc61b07fd1b0e0ed8027069116f62de86708d830b9c14146b185360a4c3b146ad8e5e0a5c47a469186d2132a346c65b0a6d17e634685f88b57146425c854e86ab11441aa44d789ae16aa346c29b05261d92345c3d5123d1a2614f8b108d0b18d432d468185361d6a33fc27b020119f600b81968cf70da426f46799d560e6232fc28d1425197611681fe8c6718cc1468293135918ce467828b11c9157614588e0894b157425245358eae14d223cc31308f1129622a84bb094915de17a8e7887a315dc1e846198e5a0a5c47945f98e620a5c47b43038606178e0c782828b7b1974758455d8aba18ea2dbc30306c9109e29d84268b6b23b414b87268b5f16bc14d82930ea916be38f829711c916ae395829711e1169646e82910e5916664fc84bb1401165e2c7859185360a343a2458f91aa162e14887248af315e4146829b0e7d15e638f8291119d15de14d86188a770a4c14d828d0e75135e149829b0ebd12062888517119110de46b82910e4d109e1df8423852e0a2c38c440184f631421e8c8db05221caa1dfc71b0522232a1dcc0190a950ed620b8a0a8767146c32f425b8a2a096a1bdc03706f50ec61058fd4805f029c01743a1806a40021cec41d15b5052e13c898e8247052c602409f854e3a5204ec53f0246009477d80a10692051c00240198032027475b805700aa04cc08c80b3039a007429f809f06922b7c02c819904061b240eb843f075a00142cb82be8183052406040938902024a1bec2790fbd0d7619882c307020b6c115435b81a208aa1abc63b0cba14ca1aac18508c90bae0118013032d0ba61b582c7829e10ea15cc04f01a9096e1eb8375077d01b603687a51b51) (q (ReplayFast.packedGroup 6 0x7428584a70836152c00284fb0506013430f80ad15862d7404440ad803a142c253841b0a96269c002815b09120b0426882c9038e085c0ee81f90f3a066410185d480bf142c253800b0836152c74884fd083604d4237822a80170074253812700be12240568411082e107409c813700160134184802703b2129c17284e08017129c24489a70506140c22c845b03b2002c167809302120fc45dc810101ce0afa0ecc22f03b607e2005c2b5134e076400582c909be133c050815784e60afa005c44d05a2136c04982c104e6002c08183d307e20eb40ab827d03ca08a421ace55064f1664146828f109509f61268805117109364d285310cb63ec416b828f0c5107960f282299146209c0c0894083cb2694758865b0ebe24ac1bb85a1049a09f446a415782ae04546e98dad1b1a35ac10480b11811055e6b48dab1b76362c40880b11759045613f86b4801709cc16080d701ee002c0ab8bc916a204540f28299114507965e489a51d62262c32c823d16e9045608a899b055627fa0abc22902ae36d46858e171b9207946be415782ae09fc50042299b6233c47008dc51aea07960dd858c82af055c0f2827f107d055e0f2824f04fe10d46c3400b80162f245a881570652335a0abc1571bb60c9c66a4157822a228c56381c913fd04564c582ab0d2d002e6ee8dd7173635bc6d7800b1bd502b625384890582269c03084d1024e142c2a584fb003204340ad82830c86001416481c7028202b409e811901de04cc05981570b5a16cc78b8563022a10e410b81dd00ee07e411485b90f3a25ba10bce6f15cd02b632180051dda22bc73a808303b22b9a02fc01d134e129c28580ad082e17b4237810d042e017a0eac49b03a102b623789a7094e142c0568139026a152c08684f509fa03f45bd81d50b9f0f3454040ad891200744d3805f083a02b411782d1094e2b0c13982bf0142133c2fd455d9f620b5c146886712360bc448542d793b227d42c289ca825b2e9c4a040ad894e157202fcfe500960b0425384d10a16152c29f81cb021a06a4096803d12d206440ee8083045e05ec0e3800503a6080441682d7033204f47768229015a017c2e74969827a22be01380230a7e3ad477680a10dc720e4002455d809625a21adc6e30526157216fc2df115d0b0e727835a8553106c748401d8586105c00e83d3089505be04a8b8e803b0b0c00e84a70a1605bc14184fb0bd905be16182a90912269c253850b00960644011816f082e17b408681d512f609ea4dec53f0bd926b609a810885630ac475f85a69353142c122497f9caa0a8c14a886292db286415089a892d30224172c0a70e210b0e154887885630a2c14a8434801702c400542a9803a1224253850b01060b944b484170bda13ec29f8283056a07cc4b6411b8822046a122c53f14a9046e1c5811b0562091415442b188222ebc15882c3023639c2172c01d0912269c253850b08b20a0c17289690bda043420b802504f6112c4bdc4f50bfa03dc776856f04e125b61b684de92d30b74475c2930ea922ce4eb8e5485cb129c22c801d050607cc041850b09fe0b942a584110cf719ec19842e58a0a0b92457ce5505262ef200ec489003920164d48a19159629fc4028abc913f14ac188850682a325b40a84891907217b2433c91b1f9e24da42dc8e5051a26b23afc911051a273a388ca3909bd0f0646f81c912a5007600e8fdd078118a643788b91166224444f88af10b609043af43c1803a129c28583c10c860b6c1ac84e1012e20e42e04311848e0c421e0c4a70782137a21ac867097621a21e2c28d10c50f0600e84a70a16013451c8089083a0db626780a1057a0da6002854a803b11bc00e4311849200a200ec083094e142c00e864305b6106c18882b485bf0a2c2cc42dd8e2223aa0a8c9bd055625fa072c1b30daa152a00ec4a70a16007420d80d10a9600147e8813c803b129c4bd81f9009a020c1b489a70a160c2401381b30daa17b42a58137027210442a1804d01060c2401381b305ba007403b89a700c20b7c20f836d0146054407242df85ce2aac1e2825305be0fc454084351bf2388c68e8e4b0422164a16fc2e715560f1416e80271cea18a41e08a4705bd0f161e28a2912d2292a1e2c3c516192aae5e48aaa948f092c074810307a62aac5ea8bb5148e12ec5224bd5955626e4586c28b13fd26e608e8b11054616624bdc1ef009a020c1b48979894e137a4b4c11d162225ac155896892d725ec25d897892d326e425d89b68f4f1e9c47843c59d622c4432c82a3054e394c4b58b0d12d10f061e083c5020516662cc89fa97a7284c25d8a0c979f2804146894286d3129c1b484db03f10da6253850b099e076c0508369004e0af400285c10611033620d8e4f0052033415947e58fca0a2c14987c88fcb1f943e54bcd883e16f25e4cac9178f0f6c54740e581ca04225e1ca2905262d42072c27b01ca040a5dfc0fb02752ee62968ea682a30fc4073815117720aea555caab0a6e2b22555c65b1f622aac7e78a8e977b0a8c46a402d9a0600b46a74bb98c520fc2514ca4b11eb0f6c51446e58dca0a4c14588de8dcb1b9447a4981810626024b6c2a7054625b247bc41702791b8e37188f6976b16f45254bb18836050a2ecc41d0bb12ebe2088286975308fc11e8964974f0a344ff47e5851a1f92571c8ff06de24fa2dec5bd15c5) (ReplayFast.packedGroup 6 0xa640cd83c701d62dec3bb419b8a120424129827b05a2066c081867700ae05342aa84910a1a17fc3da81a31119124628585090921155610a84ef09d6143424384b306d6136c26a80f10ef903261398a26815b02b41e980c30a8e269c0a1844b0a1214345a880c507b61e5a056c88b1016222c2e7816d17c603cc5b480af015a166c2aa89a7162e00d409880c882db142c022819702da064c2a289a7043a07ea2e7c3d309d6142428684f1178203cc2e7488b87a61282405c50b0a1a2a1c4058185122122267728462834f080c0d3488386b20c3a43cc44f14a121ce1498a3281e3151c0784867860e2be2250c54708950ffe295827087fb0ff419984a109ca0ffa1fec33307f9216628f8b7c8fbf07143ef4811842a10222e0c50d0b81167e00a859e85ff106417f82368c6f0bc431b440f881e0a1a2c3c54103f2085a162c2c5040a161a2f5c16b0bd502ee1bf852d01752016286853f15a51f6e2058417023d0b0e02082c28f6f219441f81850f5d1b8e37182db00091aee28887488d6b278c1ed8b148ba339dc1ba8e848b7712dc24f44cb86d6132a1a2c7b70d6a1aea0c4c5bb1f120d142e881888f87151c09e47b782621aea3c9c131025234b235ec6bd1a411bde6938d5f0256359a35ecd5b0256358a35dcd3b025234ba35ac12f1b491aae41487db030e1f0a353c1810306252206dc0db118a060442c40db830a060c41e40b38166036a2e3c4130b8d1a361f9811e8ce714bc24c465d813a0462321c0130c851936146886a8c87009418545fb8e721bdc0d1879282e705cc0d84093812615bc14142cb895607e2157c0e9020d0a1615b82ca839f101c3394169850a05a415781ce8813114420184090bf611920f5c4b703d60b4410a8b368bb30f5c2ec43978c4e3ec4234824f072d05d60ba81b48bd317a41d0463184e609ba314c6bb0d4d187e30f86aa8c13106c304461f851a1af22fdcb8302fe07140fc45d99d2e18c432d400d806a00322d9c0830bb116c620d8b86860712c418144238526108a2d6c40d0c99162629382770b11169e11680a28b1b189c234458987de089a2a6c3eb088913861ed8a88870b01dc32e436d8142132a1b1c06100ce0d8a070c0e104dd0b0e0528088849b0ddc1cb40e5829e0af200ec98b1335002e00584a7003a106c2a6848901c9063e1c083851d690396001824d00160394270818d003a16240c7841b05850b7e15a800481cb093400e800b08360bf4253850b08de07f40ff854b0f3a173429f82b50da90076244800b003a10742538365049a002c2c6801d894e002c1268f11049a002c1b6801d09c2093400580e4803b0b7c20b801d161a292a2ccc96d14b50b7e00584a705be10741b2824d00160b7c2c6c46f083a129c28584e10abb00642a5445981420cc400242df849a002c16f858d031a129c2ae80e5831a129c285821d01ca1164050827c8b1b138425381fd00ca142c23581391f8a152a21ac45b027100b62e68d031bce00b40dd8e1085bf00742088417086a0b7420b82de8abb076c0fd44e1894e07f4141845b03b510d65e4855d0d190db6126800b094e0db4013846f05610db6126800b094e0c2400a818f0563076c0fe424d803a169c27082b107a6093400584a70a160db42f6801909fa19521b6c2b1003a10d41b64565851620fa1b6c3db10e50da61ed8ba285f7398408142b18912142c25382b1003a002c1b48e691cd60bec4d8889086d3142c25382b1137a0da20f1c1c703c604921b4c4a7003a220c126801d094e142c1b6836909bd158e14689ca8a9b0bfc1b243699df20da2158c2b1003a169a09cc4a702710c9e0338326842f071c002821702b50ac600e848915de0b744dc82b10a9a25fa2afc28d135d138600e8878894b024411a4459894e142c2a5853f10720cc417d8364886b0a4c1458295107d09f62a58fcb027d093620d8417049a00745e1424d882e007420e841b08222bbc13e85a683d70a7c72a4115812e08d200ec00b094e142c00e84170bda04fc0a181150fde17fa00ec00b094e142c00e841b0a960934253841b0229078e73787b703c606a208ac50b0a9613ec00c81eb0505007600584a70a16045400e854b03d609361178f1283d704fc0a188af0ac9007608a800b003a129c11781fb031a076a00ec1eb003904b60a38eb4803b10742088489025a0b3c14f801c825b10742088273025a0934564412d883a104409643c5952a2e6454e41158016129c28581150a9613ec1418019803204fc0a18063115e02f43f78051000a0c9e16d8028825b04b413ec27d0d690b5e1ed89ce84fb3a5c32d8fb1051e222c4448585113508fe15a845905b60a0a08ac41d0822129c005805f09120454167829f003a07ae1148b50803b07ac11f8ac713fe228c00e8940847f0c9c75f4115801604545a884a700be08a200eca8d14e62b0455481c9047e0072114c299078904560058115094e017c208841d03d72b2429b865b1f620b5c0f2c28f0abd04561398489022a136c1688a53099d04e600a802711910456253800b00be12241608127022a0c9c6fd8dcd1aae00dc0f585b0822b129c005805f0822122407f812d086a0c9c75881150cb624ac7d8875f1cde3f3c1928cf2826f24d414689f2815b02bc06d405f845e07fa00ec3330949002e00e850b094e002c20d854b0a7e13ec02f861f02f6))) (q (q (ReplayFast.packedGroup 6 0x18a202bc2e901ca050c02b85a909b62e4202bc14f01ca016402b848302ca13cc31882be82cb0ba40b283b88bd70ba40b2859c8bd30dac26742e98822105c17444d989b2152a2dbc3670b6d179625b8b8289cf12ac40244658c4e175c27384648bc31064598446385ee118a2e9c4b103fd16de16d83488b3326fc22a8a0a859b08bc16642ff86fe0bfa2c9c4af050515ce1b789c289870c2c026814289231d24200c2e707390fe6275864e87630a3c46a4359896226021a2c35916650c3e0a3813a854f05cc32581fc846308c415341d5841a0752153cc8906423492133c14f057d08c61188d2480ab015405480a2840b08147664231863e08c2132cadf1cc108c669380ff1a45082603b814283a30c641908d0e831700d41478295119505de1a2897282a3267c52782a1140d04e609c8977055626d209cc2a70546259a081c1510b3103564ba82ab1365014e146885e80930de41fc403585260a64146885c8067009c0bb8139061d0076029801d00662b7200ec0530a1208bc00e825304f6224401a80fb04ca100201ac22f0a120074129827b169607740248b21026200d42e94049845e0074129805303a10076029822f03ba035400e803311222b54024810115a2098c2f280af15ea2b340f785f115d1012600e822f00a600cc4488ad501aa209c2558049111606bc081804f0bc1040e06a84ab020501262868049026a049c0c58ad88067035401982310956398402081039fbe07f2019c0450065007600e805301ea128200ec5470896040c1048c510a1214342db801c8413040c1048105008608c473042098762041a081c0d500a6151c28584eb0a1213c4117827b04ce082458181030bd62b84225880b079a124448f420981f20354117850904f6099c1048b5b09d613c41e684c2841303e4284822f01aa09ec131826703ba15cc5c2820918be02bc0f785f1185115ce05683ad0987151c284850d08962a02019c50b0065128607b8af0876308bc029889101d214242868b0309422a02132c31f189508265978b850bca2d6a0e8c9a71121035626d850b09de13ac28484870929014e4138509045e014c06a81ef113609ec12981d104c6099426d83b10b2608241088c2e87632fec1d884c318290ec62868b6d01723f5c59f8b93026a01220e8c89b076203dc0e8832116fd0746029857302be226c1d880fd01aa07742f48b4f0416136c5af8f051ec60744192849b16a6220c5ac45e980a615cc0af84f309d608bc284889b04f60ec407b827100b2094c06a80610062209c28580af0172166c19782d5092a06bc014804d112515ce06a81ef0642308a1d8c22f0a12226c13d825301aa07bc029805b104e14342b985e902060124093813507622e5c5b8818b17750ec606a805b0a1208bc44d805303de09ec2b985e9020614344138049026a094c0ee815f111a2f145b283b11719223606a805b0a1208bc44d805303de09ec2b985e9020614344138049026a049c129888d16f2062c5cf488d80a6057c06a805b0a1208bc44d81030a1a209c024813504f6094c0ee8329170a2eac1d8c3b11fad17a612980ef04ce2d0c5a78b3f0416164a2b9c22f0a12226c13d825301aa07bc029805b0a8e030c08182670ae630a460882090b250ec62cd8f63076115ce056844b10150356255805302fe07f411781dd064a0ca41908b2901aa142c2868b230ae605cc63a8c671896094c183826701fa0d2c5bf8b550bd22f2a2b9c5091806304413d80fd01ee094c59f8b6d0bca2eda06ac321064a142c28681dd0ae63dbc780834b060e319a024c04901a9220e026850b0a1a220a029c4ab064a014c0f9843280a710cc029888c9147014406a488385b6220a450c013004a0c3244dc3211895209e2858827004a004c286830d11270c94446c32118cd10062848400904f004c1188e611125202e4138509111a202a413c50b0a12202c1eb8abf030a209a449c0130a160094286830d15f20c6457e48918a1209ec578488d87ae2502445c79d0ade07f2029c5470a161434183805306c20b6c186487385460a9c4b247fd8f961ec43fe48138956258a3e1c29f16ad1bde1ba83d7072501b603686f687f30ccc5bb83f88f3712c472f4797912635623becd371b4204bc6b04777825e34e2395c39f0619087e25b821e8cef2c544f0464586ca0d84173832d0c8918ae29f89ee8bc712bc31545a3895e0c142f1408783fa029c043433b8a8e0cea2aac2f713c110ce1908bec871f142c284849881930c8463a40bf8f36061437f40ad87a6151c22580bf07a6030c0568103019203a448f40c9819202fc1c784331186145c28589390e9224f2219c509017e25020cdc7d31272060c42540f180a6168c18640bf818602b40cd855507a6040c3e180eb028a02fc33b8509021209ec02b84eb09e23e9416883c701e210cc75a45cf96562c4c4504555819203141e983db0a1212843cb419b81860f4c056810904e6040c074819a89232a5c409419b8a8e0f4c225887281930f4c06180ad020604240cd849101921434146895e8193143407480c88923143448680e91181066e1e984eb0a121434278819b121a24641e38517083e14cc32c8e5312363a8415588ce8337066c284850d0e55066e11e83d3018602b408180d70a2e14cc33086590ad23a4c130825f053e094c08481030a8e13ac28684f10536) (ReplayFast.packedGroup 6 0xa4c49c478b8fe626d414688ec8eef28d437b8a2a8eb712dc45a467583e619d238cc88b0e020a3c38c470b85361c2a381c29b10da1c0a393c78b0e4e1d6a39fc73f11dd1ba61468293136d0b2e54d8a8e83f712ac0fd82ca8d7b1af43c987771b451ade14c828f11ad194e14d82990dd1176e2ed86e905321baa2edc29b053a1eaa1e4c6530bb60f220f2c1e50d6d2136426828f051a20f2426c857053222ea2b2c8110317235c147884c806b00d40c5856510810a5614b82950e29222e14e8879852220fa436c29915b5217e0fd81f890bb200c427c851051e23721b6c36d057d209e7e7893290430f6c5154811851a0a6443247bd8f7a0a643ea480b81fa0b3a027c04b009e050a0b0c0e902c10e2e1c58286900b241c05a83331265200e14c864c8fb3025411c405980b21f622ecce970cb63ec42ec8fcf1525157e2af88e683f722ac0fd42ff87c20bfa3f9c28b0526235a044c40b0a95004e00980888caf0fac32b47af8fe60a3414c87ae8fe71f2414787aa8fdf1ee43e847dd812a2daa3ebc50d0a7e0e0428341e38daa078a3d0cfbd01691e663ee829310051e5e00e8eee84930a3450340e1849203823c5c297053623b23c3c2b70145140e17b874887bb0f742814783859e0afc0a789c48efb020c20e813e84d709ac0418bb089ab12dc26a475386f221e22fbc54903fd07260e485f68e9b1d341a7834d1a911d3671a83511a99130e1a68351192d09ae20d82b304d60e0c2614741825a0b42395c1470279030620d828101a20fac22280c102791016053808a8007000c202438b80060e2a12cc00304b11b3e001889e8c1b000c306432780060c9a066c00301990c4600183108d4b000c41045f3800617ca2dcc0030b711a8e0018e808147000c0514029800600a2342c0031c9d19c61998e468cd31394231461d8c6a187232ac1850cd115a6258808303f913562b4881109a9106614680b485f30be420c447988aa11e2327c1b915c9170625785c08ba7020c2e94637837e33a2195c44f0655173e20d826a86af0ccc1ab419b8b9e066a094c1290f2d18c63c3878308421e62094c77d026204a4695462187b62a2a038c07106e1119e25484de80e33d9c03844059c9e08aa1c5c38b071200a2022c045032d0ae615c88a30505100e22786110657100c202840708ce0cac0dd847c8c2f09dc293898e8c13108c38d454d8f160a4c2a645f185220a3439745eb889e061423345c585360a6476445bf91720a743d4413b8276050c208812c8b570804790435f82920d9c75b80251071006e1b0801b06bd169e22789a28b4b0f7c17f459582923bea2c4c37b1e863d722c2c17f0b25156e1ed87808a070dfc32a405d8a0601722a6c29b0ea50ee61dc831682a30a6c3d0413982720542296c5a50a470a3414d874c8a43248414689de8a1f143c46882910e41143e14d828d0e8111fe286859488ef2794146892688eb0dbc533442d8a3214b208dc023023509960548264831707740c541e39e26078a215c4a90b7d0b2e11782ca81770f8405d428584e60a1202fc4ab00bd05160a28ed883b312ac0ec411b8026046a1dec0d117610eee1238b2483a30eec18f81d08777295c19183291a190cbe3428536862b12ac2e042a38a420c4c22781a308f902d605a893c81cb12ac11780e500bd095609383d0838312a4402417d835e05f205ac0b5054609544a98b0509ad02d612a89530382107c05a89510a1e149c2928523118e2554491894d0b5612e4338855b062611fa151c2550cda254a140c3eb0c1109564aa81c1083e1a8c3528eb11622196c14f83e311b60a8c47882d1051e0a0442783150b4e10c42168254862b070420f842f085609564918e8f1261073e1ed85848387148c32441c1816a2544223841506de24120b0c3e5079102d61e880b513890366209854c816b02d41e981cf12a60f641ed89230c2e245205ac631039e254c2f586210be2196430a8e530cc2171432d84df042a107c3eb80d90b1210b421880b481b31f5c31881cf12a617ac31085f10cb2185472986610b8a196c26f8215083e10bc21580b5924624c44aa851506f23a841dd83bd0c6e253423a8477062a16840e181c1016a09540188161065e166c06c46378426134423988948b1317ac31084df0d461a942c44631839e254c20f86308b133a042c4462189661882318c11d12a918864aa81cf179a254a30bc5eb082614340e78953085e0dfc4aa82371d62254c20f86591ca63a8414f86e30a9516264108984839f107c30b852512aa1f5c246894d091e25140e784b3086210bc2f586a30d4a2c1447882950d9e213a0e7c44f0b122c1446388f110b2073c04f4617891a248c31083e9122a0dd41e9841f129a3a7430b8fb1091e15dc4a246218c42123c4a24621924618844828629882a112a310c48d129a0c4c227851d134618941d5847d0fae068c2c488c68c3f0f6c31b45eb895617aa2f8ce9712a917ae7e4884e8b530c1c186804d1cd506260dc815d03d200dc0c4452d88aa12ec23d4419883208da265c0510e55120e1ee846d8852112202ec05d04dd1176236849287731884174c0ef07990596146886c81cb064c0cb84ab1fe1015e1b582e9029e04fc07280570996018c0ab845c80b30a343f94057829e0ba409f81430fde0a7c1b585eb00ae10f415f852d14b20f4c259861f1d7e)) (q (ReplayFast.packedGroup 6 0xd6a0b5c4510e9205ac41740b1806a027c297800b077d027e007803f013e003c01f87590a2e027c299865b1486189c20089e0813f0f94314403f801e00fc058809f07ca145c577872905ba14ca04fc0b108e200fc058800f07ca145c20b8445083e092c29986591ca6027c577424b8a5e002c28b8b7304b2285a120c45509762162063c2930c32153c2fc40b1848202c428b85330cb2394c1ad854f0ead02c606384af0a2e0904299865b07c63ec4007803f07ca14bc0058257049616bc14b82930516153439183db0161092e12583dc82270f6c74440c7801e00fc12085170a66196c12d80c702260a4c28b85330cb2394c140890b0a9e241a140c5170a661964729865b0c4e1554140854f128d096e3138e8d0f49031e120803f001e031c12d85af0a9a145c299865b0c4e15543b1425b8a2e14cc32c8e530cb618e431383e5082e111420f809f04b60a044f18a768503145c299865b0c4e15545c440c78956090401f800f1d1a0f74063824b9666092a12bc40b08520f22120c28104ae003c01f83e50a2e16bc2a6828908fa0f6c17885310cb63ec47e7824106de3942120c5170a621984203852f04f6314c24489830482102c14d88e8851316bc28b8502850300fc12b800f0a2e14bc140800b0a660f9432d8fb10c720a2417782dd144a28c40e78a4085df28bc51181cf147d0b7632c8e53172a146a144c429070e1b2c2e48757132a15a2140c2570a2e0a0451086b514350a0601f841704ae003c1f28517060e0964515882105e211142148b670ce228ea12cc2f30e91095e01f800f07ba0b9c746888108fa12bc17e8483056a092e2e382bb000900fe01f87250eb200fe475803e82270a2c14988ce807f00fc0078e8d11e9031e1f085170b5a0b9c14987490b6902c67448fcf16c200f40588112807f23ac01a87590a2e14c432d8fb1007e003c0638111031a3f3c178824391c60a344d5418d8dbe23a2088c4af1351042e33084070cb63ec42eb850b0186032c067839907263a24173837309ca042c29f84110d6618342c9817f031a092c12c82510b6623ba085c8e90d7e09443068584818f3a3442d403f8f16145c298865b0c4e0442007c281001e00fc08580c704ae0f6c17740c787b2247a007c10b084600fc085852f0016003c394875b15dd003e085803f018e003c140852f0016090c2b580c305ba0dd4200828885bb24943ad89288487245c3ad891a801f031c01f810b073a0a0416e83eb0a2e14cc32d8fb1048612240074243852e090c39043eb852e1c7a1cec10b007e031c14083690a2e14cc32d8fb1110a0e743ad89290486246a1cec9250486245a016c02d054f11bc1ce402d8106077409385d3073a0a9c016400f8a2e14cc32c86150cc2101c47c88fb001e240a1b4c52f00150bee4d385cd03fd0b7614b871a818f042c01f80c704af093c21140c785021d54085403f8216095c16e8293007e24841eb8912807f145c299865b0c72189c22887491cba0b9c01f817f05de0f5c23188fb018e128c42342ef87b2243216ec25702160b7414085b50a2e114433b8af3007e031e28b85330cb63ec432c82970b5e031c39042dd85ba1e2a063c37505de1bdc063834085bb095c28b810b0a66196c1498af302fe19dc173863908a20a2c01a84a30c390a06149810a84af00d4085825708460f4c28b80d10182173c17387490f25095e08582570182108a12bc10b08461e4c28b85330cb618e4313825705261cb2120c6ef085a1d72085c10b077d082620b814300fa15ac14083eb13ce173a085c2dd0a2e14cc32d810b049e0bec1b483fb082e04f4297800b049e0da401a80eb0a2e14bc257856b0412138c1208a3706de2872120cfb106ea39dc12086c089c7045c33f4241889a09042d043fb8a2e14cc32d8fb101861bdc33c88e705ce0bc414c8a1d073a21d217dc85b049f105c06883eb027a173c0758305168a0bea085c5170a66196c1f1862705ba042c12783fb09c615ac01a44e386d23ec427187ca87f7145c299865b0c723ec431380c30eee1bdc22889e1105e0bdc50e816b0f61093e16e85170a66196c31383e3021628ac28b85330cb6189c4178fb1049e2392085c417050203441f5863d06e604f42e7810b05ce278451d8b9507f51f2e5158a3504862882271c62709c62e7450d47b191ce0a6443a47a587ba0b9c4f087628e4b0a5c39247598f4a1d62120c23d04811e9e14c80b48ecb0d441d4453b85261baa216c1a3085a1d921dfc53b077d1d8e14985b48c3b233c30e88cc8e5b2e7447f46d185361d8a088c51708a21b440888b9d11c51b465ce87f68d031ec43fe81831081093e0c2824f0ff21bdc3fd45b38f961e9c42c45698dd223ba120c241119511f634088ec801f0dd428b800e84b71b44149856884af2bcc228867702d705fc17384a2801f1154007831308fa095c12d403382d600ca2ccc1471df5046e012811a8033150c00c40418a86010402181428313080c0c4420b89761662019c015006505a6105816888f3147423c456988a227844178b9d0d6a0b9c0bf88f9094715a425185b28e371c6c396875b0e611d2e3a580b4910b241c47188bf0eb6242a271c6b509c61c1a14ac2950eca0a744424081810201441b2488b9d621354330486d80f200ea3f9c28f05322372368c6d112251d5e3f9875711e51fce1458a108f27) (ReplayFast.packedGroup 6 0x14bc271822f092d0da60e3815b00de0662123caf703b505f6123817c85af08fc002410587ca0412157cf19013d08a61cd854a836b0f4c5408273055d04160748104813f027c0da88c3051a25920dac1b5001e142c20b8369072208a4257854b070a08fc27d80050b260db42e58665021a056c7df857d038e0b5c2b04391813e06d4088884c8453213404fc1b50a5e027c1c8800b04510d4e05a836f051a271a114c22900b10a8631082a106a62b141998aa6845308a414687d284530dbc3f341d9845207621c8c1b505de0da40da84170a2e142c29886591d26161425785af001e08fc2a5838509f600142c9829f0762172c3328b57021a056c164857d038e0b5e239806e813f145c0da83e305ae003c04f85af045212bc1c2823f0a66196474985b30b81027e0da809f05af0f8c28b81b50a16161425785af001e08fc1c283910a66196474985b30bda0a3416b43918b0a0da41f183910b26115c202828d0845101628b85310cb60f8c11e85850722164c22685a108ae142c25785af047e06d400783850cb23a4c2d985b50bda0ddc552840515450e462da85af036a003c2c284af0a160f8c11f83850a2e14c432c8e930b6617b41c8836f14b90e4617385310cb618e47d884af07223f3c272836f14d229bc25a87df0b7516d60da800f0b0a12bc28583e30b5e08fc1c285170a62196474985b30bda0da428b85310cb608f42da82e70b26113422b85a10a2e14c433084070b8a0ddc54545c595762ad41208ab085430a8453545b58a2e14c432d8fb115163f3c55345b389f600142c9829f0b962d5c0868f851f7e071a22dc4af08b6183403e82b08b5f161408881b48b1f0a34430458587c60a641f18585001e0a340f281eb10d116161b4864d07c5155614c8fc687c7145c1b481b5001e0f8c1d88ae28a9b209c48b43b1895e0e1405a850b0bda022427d823f0762164c00285330b960a7c32c81d31ca62014199865112150f8e1b483e2899b210c14788cc88db212414788d287c7003c05a81e503d6213a1d8c93303d624da1b4c36903690bbe1e98664853b03ec1f141d98762212a0dac29d0a9a06d421a842703b213320dac54d053a10d421381d905de06d438142ef836a0a742a68435084e07642aa41b5884e153414e8435036a076438c41b58b220a74244842707b61614213854d053a145c298865b053619647498fb1091210d40da84a70a1602242c7822f00be269c23682ef07ca16bc0d187c30bfd16be3b782f10bb111b637882f108d9163e14c858f05e21c222c2c5170a620a6c32c8e930dfe1e7c0d1829916ae1c5414f85fe853b14b414e858505360dbc45f458586de1cda14ec29d053615342c2836f0ecd161614e85170a66196c14d85850cc2101c7d8850b06de1bc43b8829917021c243b784af08ae02242c9876b05ce118a2c2c29d05360dbc3b6429d8a3616142d9829d052214bc58484af107d16162d785170b0a16ce1b7871c8b0b0b9c299854d053a196c7d8850b06de210c25783db011216122d7c54d06de23e22c7c4cd05360a64044858e8b5b0a6c14687328b1f3f3c386458591f23f3c47e456985361bea2aacadb107915362a684270cae15542b48489045e0b4414f85850a2e14cc32c8e9316ae0a6c2fd458585361ce22b4c5550ad2195c14d876c8ad3195c2aa836f05361e522aac6570b1d153e14686ec89231244384454d8a9e153443c87008a9f0a6438c454d8cae0a6c387451b86de23fa281c1811159138e2e28718899b1c2c5754491853a0a6c42144839f9e1e3a23ec211054911b637a8fcf0de50e760458a390739118e1ed8fce887f0f84134442d83be339c0dc8cf88853012c33a442393a2274c4ea840512bd0ff608783fc880b258456b8b80873b101426f4281873a0a02150cfcf14bd0216172808481ab0a8443980d488170c94350440186d610fa1fdc3d50efd0fae5e98a188543280452682a113390f8e1618142810f021c0fc43dd87ba2a4417882f514e90f7617982f514c1022629f80888087010c73243c985e60bd444342dd8a8614fc2a080050dc60b721dfc431085e1a8a094c1291571082e28f81a30415096612c883487330efc1928398877f341c1908e3c84170ccc105439d864a0c847174129825206ec35e4399863234221c3c38719c10e5e5d08325063232fa1c3c3211c190bfe68883191a310bbe1778a7b19ba06f46f042ef9c0e18dc6eb405180a20c32144c28909990b761b28330852f336c18c8cd885130c941908e18850333dc18c8cf884b7072c18c81cc84af095c3f84259900e0ccc40f42578d0e28b2127c2f516de15da125c2d304130b3c3ec82be82272b5c29940c78c4e18e44f08b39093902c60688208813f3a34127400f801e027c45e828d12b5027e149828b117500fe4d381fe801f003c3d0402d8cd20e5a007c035001e02c428b802d0a66196472980c6801f00b401f800f013e0bfc058811311d60f9423641138a2e14cc32d82930cb2394c7d8856b0186044c48d854f122d044e125854f022624da125c113126502c601680b10a5e002c211410b80ca01840fe40b1806a027e01f802d0846145c248878a805b00d41df800f016200b41f28517049614ca016c10b001e00fc04f852f05fe12c4514827b0059042e28b800f007e027c12b853307a6042c2b5425785fe216a125c75705ba)))) (q (q (q (ReplayFast.packedGroup 6 0x27840bf80b501620a4c0c287fe819b070406782e10c2612a420d846110ee091c0d780cd08fe0c0400283590c8e0654086821704c61b52180cb1b068a0ef20d7c027035e100c1a484c5090d0b86254841b0a1a118427e8505060221dc1238685035e10141708486880b12a4180841b10ee1a14201c3591cde064c0be43fd9a0234141fb8cc686a7142c1a943e98b3e1b4a1f1ce8d15fe17ba11dc09504750d4e2568e58812720c441a84550125017627b805c85ff12c4041841d04f905c617f8321064a390a043c171010d024e40c883b100e207c1a988348067129c049803303650f0649a872f10a6242446f80b507820ff21e4c41d095a09f21ddc88f018a1c4a127c185049d0ece18984030aed060e3f787b9030621221d8c6af0d310e161f48e9a856f0adc167438386ea0f54383428f8be2237c14d874e82cb0594429828f11bd059614c816486870dd428e834282f337b41908296810f05e4043436994ca0c4c53c433d895201e419e433588c21a02142c50d077a0aa403e81f3032e22bc142818f07750c464d38e61008e0d92069c07d01a50bde0088021061a0d8a12fc0a1099d091e01e800e84531ba439f40cd85ee0332096c41d007604fc065812c82330afc167405783061eba01ec247007a015c1c28083083a04fc7d285fe819f12a473e405780ae0c44067865b1d62046445240cf88c2189c0cd882e80ff033c03f40c79d6a032c01d4057870a091c01e8629141e0f4c20f8057018e14dc32d8627053208a44178fc6845311843e287b707660e0a02bc0830bfe015c50240c7848e00f431483d3090214c432d8627141e12a434d841d016a1e0c06389e10bfa12cc173814909be0da4215419f804e19f20cec82f016900f6230803d0ce501de0a489c4802708a40098eb4807b13441d8822f01620b440bf829f00ee2f3c2888eb11caa196c32c86270bae3a4c4178825016a266411e8b5704a22acc72e846904be067c0ce803d015e114c25f83350c8101de1d8822f048e0b4405884611026105c02780e500ee28142dc89c4876311841cdc1930161091e1238426817f0a6c05f43918586077a123c391048e0b0a1c8c1df048f138c7588661048e12c41e884d50a5a091c1c5c4b103690e16230867287070a3442b436986ce1a8a123c2470536091c197817f05221d2c28b88ba848f0da4197817f048d0da638b8517065e05fc3a5435388420122197c0b1084d0be63c8829b1271010e02182d282fb117c0be42f787060be20fdc22f03f50a86150813e855f0ed40fb85ec8543050c05e812c848f091c299865b0c4e20bc1e842478a2e16b2116c2a1086d075614886ea82670a6c2a740b181620754099822c81630bdc12380070162014a123c2f7055e07541168563051a091c4ec42f783aa08b4161c29b051a1d42157c1d5045a001c12442ad851a2702016c62700590a86146829b0e8d08b60ea8943045a0754003890b1296030448d824785ee0bbc197422d83aa077e398829111c107560ea80070ce50756029822f09560b4414f88b2836b08bc4eb8408828b1c7414888cc820f08bc78c405380a6079204fc299051a21ba029c1df020e027c14c8053036a0a640a287ba836b030414c84910ca60516758865b0c4e0614084c2f308d1027e08381df0212027c3e98eb10cb6189c41980b4813f027c0834109813e212a083ceb10cb6077c00381090532051414c8eb10cb6189c08341099d62196c313822d021206d43e681d50f9d06d6758865b051e189c4c488cf05ee1332084c22d1d62196c0da8183021108b6421861f1089077e0038e99000e1ada0eac2f7033611a20daceb10cb6176c3de814505321f3c3e682ef0c69051631387b30f561ed4016c2f700590466299829909010426313829908d2186c17a88f8820f06141e48468813f0304271406380c6019c1564007813e008c084811908ae164c25781b50b460bf42858145047e11cc08382fb0b82001408681d31e16001c1b441b58212115c08c8593095e12240118af705620134123808703f201dc11d41458a7e20041c086ce82370c9c1c54119804600d2084c1070a5e002c24b41078046109a082c1df085a336a02ec50109f60172011c11907a6027c29782af020a002c3328109095e08b458485cb036a0c1417e810700c207bc066802303a9042608c83d3020a14bc0058665013e0424297862109c207ac5e4410984e603441de82c30211046608282af013e14bc0058119070a12bc1168b090b96046c0a241d588b600a40be8496820f12bc584822d0b96041c24b414584e6034415481450201046e2578b0905fa0c14285853f023620041c0845b0d9e125a069c41b01a6050a009c0130769048e00282c902190466297810500160abc10a809f04a6142c1c284af045a2c242e582e715ee39d408c82b100d209140918bce82670a3450041239d2e196c29e8fb1054212d41a94119895e077428585ed0112056c00c81db068a06a400281d30daa057c776802b024604640f081330ada07521c2c52f020a002c157821510ba079425a83118aaa02d2114c417132d0416157809f070a115c271822d0b2617bc2e58105020f12bc0fe806508ae164c295850b0b460bf418882b11fbe1f5c11f86d5045205e2082c4e3095e0e1422b8593055e08b42f7824703f9010e074810507ca010c0834385855e) (ReplayFast.packedGroup 6 0x5e1e284d11d9a3edc7c78601074a0e8c00b842109820ccc1b840398f3a389c2d58f7f0f8215bc6f74017956e12ec2124007802e006c003846f000a129c26889c50072137c05b83251c5e38640de820315f63b3c6a981dd011900e600b801b000e11bc24484db03da15bc01c82ed064a386201cc0170036001c23782250815005e00d800708de00442538d0d009219ec15a833109b607b42148027002e025c68d8cef192a3eac11a820d00720d440ee82a48093004400d800708de3434268804909b607b42148d1b19de130c10683a88093004468a801b000e11bc68684a709a233e426f834d016e0dc467381ab0c0100de00280d880470a6c49a401f8f461e3419987728023129c2448011022e087438840118912123c00d8007032a269c00284a7088e195c22489c501f60f9407f80110b960bec73a80950fb605dc37e872f02261c4c0c08de480230014223844901fe03d400d85430912123c0038195094e08fc4d3850b0506140427b805d02ea00dc006400580362d9c00f814f000a004422089828023007c244825f094e137c247801f0912097c0a681490022026c00d841f0382065422580930096104c01983131c4236e46cf81a103463cfa00fc0110802007c50284a7039a008620084de803f123c00f8489032a026c00d8011094e002c1ce8023083e16541e0802108aa0a344f289f300922722011c0110802122412f401f803e008c20b809b083e16f414a402380362d9c297800b002205bc0458007022e023c4c1401f8912006c003852f002205bc005808b022e05ec0dc897904be1002008c0110912007c1df84a70bd2137a010ca7d156e284c3d188b100d6043c69a401f802206bc2178431094e1a9400f84890e21007e21784310145004600d8b67094e142c0328011004201840488e61003e07f4047854b0b8e110418481d0803f006c5b3848f003e129c2528489010a137a00fc00b012201940fd80610022007c0c880230dae1b14373868f0d521a0c28186948137026c0c781cd8382123c00586ac8137123c0c781c1094e12240ca850b039a17b4117809b07d50736259801b16ce00140a7848f057a12240ca800b07d6281404d41c180362d9c00381b90852087404741b98036001c10e846f130611040e8418f896625e204dc5bf09760a443d1404b81362a7200dc48f0016283c20a84a70a16012c24480890a960fe427e84fb09fe00ac0c785b70035012e20a84a70a16152c015804a82f714fc0bd808e835f123c0058470830f00ac2f1409b88aa026c55083c50976268204dc5190a3a2a82042c09b099d012e254846f09121564025808481b7036c3e387ad030e1f820d3c855105622a40c0894a834b01cc5f1401b89520d84172801a82bf1074258815e82b3213c4ab8eb10cb63ec40d28159122e069c1ed854d05e2241c033852c834f0694285893f0fe602242578850834b251c0d2892502b2245c1eb860b0cb63ec42bb41a5928e24fc3ab803d008709cc02141598cae24fa0a9c1a30019044e18987848173144c089847a814b08e416940378e9a201c0d18986801b383401b8387001a172a01bc3191c1500360068e11063e3832006c3871c1a0c6470580a91c0602946a18dbf001a02e42c183a706e2134401b40b9812e0d2c1a78b3d1c1d003602380b906960d3c70782db001a0c241cf8d7081730e8407d8d70806f011c0528d431b7e02a470180371c1e0b6c07d80f51ae2363c098800d0afe15ec2c08f45040a0d1c05c8e091e3e054a006c1a5001a11bc6e84037814a350c1a78dbf0152380c0d38dd1006e0dec0f485810b060a941a383a706e2086c0ac41a788de12641f680f0834b0c2c265834b074235c20afc0830c8904962858b34817b00ac1a9408f800a078c416810c8057150c257802b011e11bc0f88364811f00ac7ef80670a7e13fc27d84f509fa0d2c25781dd031e0bec32e815b0332023c0ff81250daa00dc361847d03c1023e7ef819900ca14fc1a581dd068a01ec0f7800503a6071c0dc8203040e07842dc81cd03ae0b643df86d8805713ec181853f00ce12bc0ee80bd03fa1ae404783450b9a001436a81a903a6056c14f802b02be3ccc59640bd8a8612bc237836508de269c12d4067854e019c20e850b010612bc2b5877d017a01fc306855d0505019e0338358832b0654506404f882e017c02780e4832b0a344a7418f8a160a0c2a0850683130eec429407380e61aaa0b1c04f032101ce03986a7163a214a039c8290d4e229a000c017004e00040ae807309a206c40cc81a5000a1b5415d81db038e0b042b385871d7a07742ea4073802e0574012802700e60db40c74073832a005c0ae8025004e01cc0c486d480e7005c0ae8195033207841088027034a074c0ed81a90b0e058c24d80731d79069600b8025004e06220cac0270361063e0028189864e096a0aec9a71cc2025c34982dc81a705fc05840d18a761bba067c20303720692066c15d031206e40d34053866a1ff4476818110f5000e123852b019a091c029846100060a140584003819a0344029846104d60f4c29b865b0c4e000c06982e7019d034e20d822b031e04f2001c0cd01a2091c02980d308c209ac1e985370cb6189c330881308360284395835d000a065406782e7045613e400141958956106c28684b309b210243d0405388c2064c02940cf88d2)) (q (ReplayFast.packedGroup 6 0x3761c7801d094a045402a80e9025e3f74129854701ba0ca45e880fd028611c206ec50b03263f741d6850d028a2c5c5b48329064a03745f98be90b3603f41838f6f16760d2c1d041458676142c0cd412f91362bc2095c50b0a12125205ec28d15c500ae05e811100c20b44214802a81d70f6c3af40d981b203aa063ce7f00f2031a086c1f30161037e17580b0819f00f411640b9821a3efc01b406b845e3c64035405f934e017a035c4af045e137c244825f057e17fa00dc4b9089e094c05c801b1566395406f80ce808701ac05d812b008614dc7588bc682573ac41ad4129941e16e4233402b895e00ac16b412187da021208dc6db0169045e04e846c822724cc14689f0821f1b8436e410593262ab40a9881c813b0a642c74045813a011203bc417027e01dc1da40f58106177a035c06b0a6d03b61f7808481d7238c14588cc81b30a3414989aa81ab07740ec40a389ce08bc3a040a187c610fa04ecff103fd026e1178498812705e41928296812304347628e60811f0214213408d855a23f2042c2790109022e11e851f1d262944130837301ae0f32044c19900820572042c553044d01ae019865700d6143c03583d70af101ae177803280cb09d4086406384462d8a030c4170bc500ee20e813d0076269c4d68a9907ce03aa02ec5150d69012e276809d0a82150c457816303e609f40a3853f079e065c0c384588093018c08d403985261b4201bc53f00020b7a019c00b004b0a34011400b8066250401b873d007a24e42cb8033004a002c49f403783b21cf40128107127d00ce39e8025127e1f4c4a18039127614641be891f091e24e401b8033029623fc27a85e080730094246893e804b02d428d81d91286009401c8938804b134401281d8806f1d7c17a891f0d160eca019c44f134618941d5801705461d7c30b88c2804b008c2c5806715c5008e011802513fa012c46a40258092008c46a829b00161d12011c9f711aa008c00f89ff0b2e0094061856b0d2d00965008eb10cb600dc232401f804a00cc284801f04f2399a01cc15f0b2d00ce4fb80390a4e00ca011c7eb11aa018402e89ff13ee270c1b7802313f9018602e89ff11aa149c1498033136501764fb89c305e623545008eb10cb6189c01b846880970a64431829b0e8a019c2b94049804a154c019403991aa1fac12389ff0047008c24689f8806f06143f54033803e1922012c8d5052626ca011c9650a3e068c5d48185156627fc01285dd00460972012c1850ccd008e14f80d503b209e4166401f86fa27741e983ed0ebe008c00f89f90c22147418984070fd600944fb848f13fa11e44fd402585ea0caa00fc3d30ebe0dd41c980c3003d008e46a875f004a1faa00fc7eb04f20df401189dd07da1d7c46a802513f200cc00f896480670df44ee80230fd609e41f6875f11aa00944fc83130a3a0f4c019841f0fba17446bc82e705e20bd40628257138627dc3a283951cc100ce500837d13ba008c3f5827907da1d7c46a802513f20c4c28480331e3238e421089e9048a28f40fb84dd169100ce4ee89f906261d140628d78804b122c12789f6804709e43f58e9b038625944fc801f834606dc006401b89722cda00bc5770d8e169a008c1eb0169001e0b9864b03f1001628584a70112007c1e8801f0036005c01b8489000a001c148829b0022236432d8a0280233ec42bc814511a60bc4008401f891e002a003c017006e1224247801b0016001c3b3877b0ef20d5c3c04007891e002c00d8017000e00dc2448005003e131c3318eb10f3e156c751401f803e0bc43ba86f10ede0f6c1898ea30ed21984203824102c21cda00fc023003e156c241402388c61e2200fc455097600441ed8ea31d7e196c31c849f04fe1d0a00bc0370912123c002801b032a005c00580230f461dcc3bf878d003e0bc44df863b0c1e0042011c48f002e122401b8195004a00e412a8023150a2034105898c80470bc401184bb08aa0ccc4df85f5006618fc09782e28073123c2448007032a0014189816108ed00ce199824d0e0a26fa017c65f0169009601b801b091e298453683770912065400b8a7d097611544038519121200944c381a3047a12f2012c48f0036001c2448369000a058200bc48f00161ea414d895880233f3c1e98448800f123c2448007032a00dc00880050036005c26d8449004a096401782810066095c14480f701fa06f410181a3197e04846554033891202dc21a81b2805f11bc57b81b302090096008801709b6006c253867b091238c468a8325007238fc70d846f037a080c79d8dee802f00dc24480050036129c22384df0066005c01780251c360c945998e18804b0124012846f16662c7c6f74025804a03b2024c21105da39240f6823e804b0c9471f823f056a0cc421480250142354c3ed8ef7025636da017c017003600dc24484a709be00cc00884d11a363454673823f166608442148d0d0eca325200bc01b006e122425384df006600144e2801109a2005c68d8ce704220ea41a7834d192a343405385ee802f006c247800704b200dc24480330022001400b81711c3e11bc0dd8df2802f006c01b84890066123c0038259005e001422483e5138a06540088016805f38840dd83251bea11bc7224017891e096400f8489094e137c01980170422084c10682891c2a37f4237846b1cea00bc2cc82b90251) (ReplayFast.packedGroup 6 0x60c417889d033900460088137006200f4021865b0c4e0d5436d4047925e0a344f64031804e045c0188011051a011a008c13700223f4a023c1371fa600c42578015008e00242f681eb0c55011e00a806714ce0dbc018403f8fa20a343f4403180d6044a013c9eb051a24b2010c9eb091e27c200ec37d1239005600a828d0d9900563a1829b11a500261c7801d001200542a28027007e0082013c16d0011008600489a70012008407c80f301fe009c2a385090a1a050c018804700922ecc58b8bf302620fec0564049804e142c2848072808f005459d8b4703d208c2018c4eb0a121434278888f03122d6c1ea83cd112d009e01380310042002400a850b0a1203fc61e8495134e05b42398485165e2fcc0668c1080630f6405640278042002407980310042011c5ad8027083e1434259854709d613c42de844b079a0b2a018c0510041009e0108031004e0024286805101d603e45ad4027804e00242a380c3134e050a023c0f90011009e018850d004200242a3850b09d613c4075805119060134635875f0016011c450830d1146009c1e38b5b00920314318405181fe0022026c50d0a161d7c17a82f880630084004854701fe1112010cc4b00420c6462440218012151c285850d0a8a011c183830d05b6269c1b0401d802a151426f400980120ca4004831f15f900260048afd003a0c6457c401d8256142c28683070012008400e80f1002a0e3c018848508cd0086239850b0a1a0054576838f0a8a013426f830d090a067c572806f15c10076286850b060e0d2c00480f1159a0054576838f09a2151457081ff0b12080c1008ae5041e2ba2004c009064a142c286830700b90026004832500b900261908c75002a30dc286850b0a8a151c17b8055071e142426f800907e20eb41e18b7f003a0d84026830d004e01d42b88c0a803b14341c780150a8a137c61b80550a160b6c441805109d22ca45aa8433179602ac00e4009871e00542a284df186e1434285854705ee01545e5800918e20b6c441805109d202ac5948b55086600762dc8131037e0072004c055071e00542a284df186e142c28688a10a8e0bdc1a584d1065a0dc42d486050c06180416a8f450012081419b8c5907e616e40a78021067a047c1d683c3174a02cc5bf405580aa01a40d684eb09e20f1c07b889a80ab016c02a8ad509422c0a034c0550a8e1424286807100d22c0a038c5470a1214340648069888e0fc202ecc6706422be202dc0d7035a01541c780150a8a137c285805b032602dc02e80690a1211da034c50b0a42035c25980691d7e091c02180150a8a19842048a9e80d313ac279829f04e2091a02ec015071e151426f850b00b6064c0ee80b700ba2c1c1908c7880bb0edc1c784d1002a30dc57e8c0b040606f4767405b80aa0e3c00a854509be12cc285850900b6017401884850f3a07e40348073034e04741db8c37037e2bf2034cbf5076e2fb202ec0d70a16142424a80150a8a137c259850b090a01743ea829b1046271437c405d8a12143402e880d070620d202ec4eb09e614341238271053e3afc407805d106d016e1c780150a8a137c28585090a1a04ac2428031102a2064404881710360bd435d40558a8e13ac284850d09e20f4c221805501ae0f2c54040558a8e0f4c2218329160e2b5402a8607068e016c038806915a101c605683af15f901a600a8ee080b714343af873d15aa2bc40778add15a203140aa4055871e1344285850d06e20ca4191834b10cd00c6018805515c206f45ec4055837e193a018c01515da2f7c0dd8bfe803b005461b8c5917960b145944015802a142c28484db093100562858509092a13bc27584870a16142424c801d09a20054054809304ca08d41cd827301b500562858193006200542a385090a1a2c2c5708afd00e60c7c18c8b0315f2069c1f88307088e0d2c20f80690a6900c602a850b0a121434190869d060e0d2c24c84d1003a064c5f6805b006201c202ac50b03ba064c02a81dd0a8e142c284850d013602a42e689a701262c9c1ee8323065e0a74597409b83ba015402d850b0a12126426d84d1159a2b84585807315e23f741cd82c906962bd4034c2130751016e02d83211651016e28585090932136c24a850b09de13ac28683210d3a121c026830d1fba009c62582c9141206c202ac1dd00aa142c284849909b6125427784eb041e121a02ac05500b617341908ae903ce2b8202ac05b00aa01a42a3854506ca0c6c18e81dd0a8e142c284850d07ba0cbc04d81e717e60a74570409b8a8e30a414e8ae880b72fb40f38c2280ab2fa40f38c1e802b0054074805b002a015409584eb09e609bc16483fe80b70054074801500aa016c06e809b04e62bc204dc5470a1614242e6809b0932269c03985590735037600a805504e62f8c10e8af080b7015400a850b0a12016c06e827302022f8c04d8f9481bb06b420f801500aa142c2798509013601cc0d3868904d9036e28585090326069200ac015071d024e2a385450621005609584ef003a136c06e86b100aa0b2428581930a1214340d88265002a009c1868093073201cc06d81a7055600f443287ed0302235a06ec12b09b613bc2758487189609941908af080ab037402a82ba81bb142402a827b188a142c08182470271015602a879704750156285838f003a04540c984a500aa0cec06e819b15c1))) (q (q (ReplayFast.packedGroup 6 0x3022007c06b0956003c02f4045808e00f2002c0050441010e00286e4808300140b2403d800a0a3a01cc00507b900be002802e80370e04001400f934e087402240058066003c0028391000a00341ad400f83ca001600d800f000a00f401c83d0807b148c0ac403983d6109c007c01b000a00ac0078039001a1d5c00687a100c60dbc1214039801e00f475886591ca6144401580411f26018c5b1865106de2d34438400f805600e40078041843e1e9a007c0390036019c015800f03d63e4a007c041001e094c43f806316c6210410c828d0bcd010675886591ca61444328887e8073006c0028067007100f600d80050073200c0ac401b8072006c116403980361e2c00d8033001a1592015c7e50056002c3d787c9001a0752015c7e5051a1ebc0998023801a008a00dc02b02fe00e43d082470086196c3138b9d003500ae12380430cb6189c084801b808200f4021865b0c4e006c058817f105e00aa023c0130629010600d80d88073006c058402b8832271a00dc0410072010400d802b048e010c32d8627009500e601c801b8056091c021866100360e2c1e84041848e00ac02080430cb6189c023804d06aa0f42026c02b0082091c021865b0c4e006c25884610ad220bc44580be809720bc26b40478056010412380430cb6189c02c8185105e054201cc02b00720102015c01b0ad6006c02082470086196c04180c308ca05fc015801c8083091c0218661003612c405a8041036a091c05a801b096205644458043016a006c32d862713c20b9c0ce817f0c72114425181de8083091c021865b0c4e06740bf8639016a006c22889e105ce128c213401b80360132013c0270005006e01a803d0086196c313882f02fe278417380470c7202c402080d5053220cc00d842a808300d401e80430cb6189c41784610f6e0a440b38033008e00d401e80430cb6189c417817f016212a44f082e7083a0d8c02089c508561994587836706be1e1c40588f6808f00d401e80430cb2394c32d86390c4e094c160804700960134228882f02fe02c442a8511096e0ce42f28651093a107c0b4832d06820dcc1fa840f000501360238f928097011c435828d02b101261438002808f00d401e80430cb60a6431380570339006e19681c90f91004e006853f0a86000c00d80130ba63c6416882d314a63e941638331027a03e421c4013845e006c29f8003024e00ac04181ef008e01240a081a9002610e434881e1041a3bda024c01b134e00aa023c01b0056020c4d38ed71f42040413980b88057150c2a082b1115e04fa00dc5430036150c29f812705823c64168864b054207c40158141038e3cdc775402b8a860b4478c82d301f23e9409e401b83e6012c09f40138a7e2d9c091400d882e19b4060802b0026011c1ee800d016209cc78c82b7021a07d400d40478056030400983070cda011c24c402b8182105c2f18067022201dc015807d134e0124000830904b501261398090808f008402789a7039501062548014807f12c420a801480770fbc336808e80130024043403180120f22016c0091601009e00482448043002404c401d80121e6a00dc00904f9005e00485ec802b00242a5401181860942006c2470f160044006803d102100460088015007a0be200ac00d007a0924008801501be14bc00d80eb002d006e15480a30931005e00480111d2e196c7d88015007a19cc255824514e21d7c0e78002802b14bc041807f01ca1262008c0cf0022004c20b80150186177c08682d1053e22dc5884015819e0044758865b0bae004c006803d051a259c06982508027002420b84b101ea1e6c041877d010222bc0cb82b08023003401e8248801b002401e86730016033c05a818b0132013c29f8001134e020c00182b503a60ccc4804003821e0054001800d02421d7a006c011001a00fa008c01500222642006c01305e20e341a58003002209e4169800d060e005c117848d032606dc08281831bc5005e00a801306de2a9a006c01300060044247848b036e00340d1836f15610056001866d0029004e009808d0006005400882790cd600ec096824b026a1df2009c003091e021400a801104f22b0c24681b7032604140c1801300762e2c07d815a8027027447e4011802a000c087801f0022049400982ad00060044009846106de0a340104013802a000c087801f00220494247893306de23f2008c01108e60054001810f003e124c5c58013125a23f417985a70c5a131c00b890f1cf2007200bc003021e0e14019401380060054087801f002211cc2498b8b051a27ac4e08013139a0c5404e40138006043c008801706fa276a008c0030022123402340118226000c008848b008d00460138009002a000c08780130036134400f8275056e0b4c15780bd0021007e13a808500ca010432382ce8037002413a82b705fd004e00184d1021e09d400a82b70026031c0524013821e000c13a8015056e11d416983b5014e004a008c461003e000e008800303190046145829311a5000e09b8fd3006200f4001801b022604dc018803d020e0122001c051002204dc018803d0086196c3138015009a02c40bf882f156a2abc5348003005a2a0a026c04d026e00c401e80430cb618e43138fd30a2200540b5811a80a301340088137006200f40838932809b04dc0188049809200f2008c011007d0126021865b0c4e) (ReplayFast.packedGroup 5 0xd2029c00100a5016e000896a80b3154c0034057990a001a02ac3ef000d01460008a44809f00043ae404d800226aa025c00112e10126000855e808f000450f404380021d8201fc0010ffd00ee000897c8063089c003402f800221f2014c0011491009e000873a803f00044ad4017800226d200ac0011375004e13b8006801f00043cc400d8002109a001c6330003001c13c8007007600bc2c88001001a0094017400185a6000475c803f0006003c1838256801f00041698b4904ae001c16980010fb208e42458007000600fc73a8af700320b3c000813b08ba285400b802706fa1f74025800e8007001c169801301da39bc03f837d083a00045a082390fb21f8c2f9886d00f2032c018804b03260054249843d02fa00a40018046802b004c16982090003001c00a841d1716007c335807f0001005600382d309ba123c0428539007e0c1c2468043003e0adc00a8049009e0384025804d04ad013e2ba8256809b269c5df4049800e0b4c119866b010a1e1c12b80fb0fe9010e003866b091e00fc1838085057e095c4d380fb061d00be00380ed001500060038279010a15040008647005d004e009801c8083001c01d800a807f0484003402f800e16745298267005e00e441c8438807b122c003402f828e0462011c41b011e001e0208007007a010414680230085003e1fe83211c7236cc1fb8e3680133a3401e8049163200fc1ef88990a4a298c0738009009a1b22004c00900920c5c0178493017614941ef8a6301ce02140278b190a92137c10a803f06fe14a457f82690c861a340798899012e003c02882e70e4e015406881850c110156005858d0b860a4c37787351c9a1d72027c52500920f7c53180e7163200fc44c804f0d9100be024837f07be257407386cb11322bfc2468269163200bc01f8529010a013404b8557001e17dc238404986fe14941ef82e9062d00261bf852507be0ee41bf85b10b4a14941ef80850a92150c024830505fa11bc53180e3001211c2028c06d06522ae2004c10b001200a2024c3df0a4a0c5c1bf82e9087d011e0238048809f0dac0264015808a005200dc01b007e0aca026c3f30875012e1f98eb480070cfc00140478712000a022c411000500fe2068002807314fc001402f88de0fa2007c3e10141001e01e8043001a002a002c005091a0102002c007091a0012003c48d00850016117869f000e001401f85ff1e2601ec09440058bfe08bc002809502ae0b4a002c22f0956137c259806b008a00e4003800d000a217c0e284d3005d001e117803d05a612ac78c800700d60114009801d060e003c0e883f101fa03dc1d683b1072e0a0414480af0406)) (q (ReplayFast.packedGroup 4 0x14020828d009900161b78041001a0014019829b0cca010a002c00700820014004800f00420a64017400f800e010414d804e801b0054003800500a10026009801e800f003c003800900820a3400b4007806a0034007802b08e6001c033801b002606dc01d81a30021006e009801a803f00c401b401b8056003c01a800d00ce006c1b7804a8037001c033847304a6068c0db80118112018400a400f85260102004c00b00060104004801300210026020801b05ea11cc2308493001e008c004851f047a113c33785510092222402c803306e6188c1e3400f801e19541bb809f003e0b0a00dc041047a006a011c627159d007e01c8044802b011c1b780288017195c005865700490046149801e801312ec004801308e63f3402d4009801212ec05a400985260054004865500550026019801508c212e41b9803f000600240118049046e0de41738039159e004402e802d00a500fe00a84bb06ea012402c8033089e018c045862500ae17ac01f4063834600fa02bc00905ea000a00dc2f5089e0f541a140118c4a18bc3a984c90022006a00ac4b90526017c003828d002900c602b803080ab03e40184013802600c6018803380aa00ca022c045005900c602c8030803f0a3400f4007891e001a000c0010451017e000878a80bb00043ab40358002) (ReplayFast.packedGroup 1 0x3007a001c000400380820a4c005805f00060bd4002803500120074041856b003201540e5400980820a6c1468026800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27475 : (runProg 6 (evenMask 217) (s27475,get4 s27475 0) p27475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h28 h30 h36 h39 h40 h48 h64 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s27475 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5124 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5571 u48 48) u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2334,Z6408,Z2334,Z2334⟩,⟨Z3689,Z7574,Z3689,Z3689⟩⟩,⟨⟨Z292,Z5244,Z292,Z292⟩,⟨(R u30 Z1450 30),(R Z5754 u48 48),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u116 Z2643 116),Z6672,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4114⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5367 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1756,Z6008,Z1756,Z1756⟩,⟨(R u121 Z2961 121),(R Z6842 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4921 u90 90)⟩,⟨⟨Z875,Z5455,Z875,Z875⟩,⟨(R u121 Z2115 121),(R Z6208 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,(R Z7154 u99 99),Z3376,Z3376⟩,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5171 u84 84) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,Z5602,Z1197,Z1197⟩,⟨Z2413,Z6464,Z2413,Z2413⟩,⟨Z3757,(R Z7617 u99 99),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z331 71),(R Z5292 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1554,(R Z5816 u127 127),Z1554,Z1554⟩,⟨(R (R Z2743 u54 54) u61 61),Z6735,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4294 u90 90)⟩,⟨⟨(R Z649 u93 93),(R Z5384 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6062 u28 28),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u57 Z3034 57),Z6888,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4943 u90 90)⟩,⟨⟨Z924,(R Z5499 u117 117),Z924,Z924⟩,⟨Z2180,Z6260,Z2180,Z2180⟩,⟨Z3428,(R Z7293 u80 80),Z3428,Z3428⟩,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5195 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1248 57),(R Z5631 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2481,Z6524,Z2481,Z2481⟩,⟨Z3821,(R Z7799 u99 99),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z431 65),(R Z5317 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R Z5845 u48 48),Z1606,Z1606⟩,⟨(R Z2849 u39 39),Z6760,(R Z2849 u39 39),(R Z2849 u39 39)⟩,(R Z4442 u48 48)⟩,⟨⟨(R Z703 u94 94),(R (R Z5401 u48 48) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1919,Z6120,Z1919,Z1919⟩,⟨(R u126 Z3197 126),Z6953,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4970 u93 93)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5534 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2221,(R (R Z6310 u28 28) u80 80),Z2221,Z2221⟩,⟨Z3505,(R (R Z7416 u80 80) u99 99),Z3505,Z3505⟩,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5227 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1365 u28 28),Z5715,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2560,Z6588,Z2560,Z2560⟩,Z3862⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1703 65),Z5974,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2939 57),(R Z6808 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4666 u48 48)⟩,⟨⟨(R u1 Z819 1),(R Z5422 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1974 u104 104),Z6168,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3323,(R Z7068 u80 80),Z3323,Z3323⟩,Z4988⟩,⟨⟨(R u30 Z1078 30),(R Z5554 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u76 Z2272 76),Z6360,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3591,Z7518,Z3591,Z3591⟩,(R Z5096 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5148 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2346,Z6420,Z2346,Z2346⟩,⟨Z3696,(R Z7588 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z296,(R Z5261 u48 48),Z296,Z296⟩,⟨(R Z1473 u61 61),(R (R Z5770 u48 48) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u116 Z2693 116),Z6713,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4138 u84 84)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5371 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1760 u100 100),Z6020,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6849 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4926⟩,⟨⟨Z885,(R Z5463 u127 127),Z885,Z885⟩,⟨(R u121 Z2126 121),Z6224,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R (R Z7195 u80 80) u99 99),Z3385,Z3385⟩,Z5031⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5181 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1206 u8 8),(R Z5610 u48 48),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2428,Z6478,Z2428,Z2428⟩,⟨Z3778,(R Z7672 u99 99),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z366 71),(R Z5302 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1564,(R Z5821 u48 48),Z1564,Z1564⟩,⟨(R u126 Z2812 126),Z6740,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4308 u90 90)⟩,⟨⟨Z653,(R (R Z5389 u90 90) u127 127),Z653,Z653⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6074 u99 99),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u121 Z3058 121),(R Z6910 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4947 u90 90)⟩,⟨⟨(R Z941 u3 3),(R Z5508 u127 127),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z2187,Z6272,Z2187,Z2187⟩,⟨Z3446,(R Z7303 u80 80),Z3446,Z3446⟩,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5200 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R Z5635 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6538 u28 28),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3828,(R Z7822 u99 99),Z3828,Z3828⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5326 u90 90) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1637,(R (R Z5852 u48 48) u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6771,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4590⟩,⟨⟨(R u71 Z746 71),(R Z5406 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1923 u117 117),Z6128,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3207 126),(R Z6993 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4974 u93 93)⟩,⟨⟨Z1032,(R Z5540 u93 93),Z1032,Z1032⟩,⟨(R Z2237 u99 99),(R Z6320 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3521,(R Z7457 u80 80),Z3521,Z3521⟩,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z5231 u93 93) u117 117),Z247,Z247⟩,⟨Z1384,(R Z5728 u117 117),Z1384,Z1384⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6604 u99 99),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u76 Z529 76),(R Z5344 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u36 Z1713 36),Z5982,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6814,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4904 u84 84)⟩,⟨⟨(R u1 Z828 1),(R Z5426 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2019 71),Z6178,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,Z7083,Z3333,Z3333⟩,Z5003⟩,⟨⟨Z1088,(R (R Z5559 u48 48) u93 93),Z1088,Z1088⟩,⟨Z2280,Z6370,Z2280,Z2280⟩,⟨Z3613,(R Z7532 u99 99),Z3613,Z3613⟩,(R (R Z5107 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5157 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2384 126),Z6434,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3712,(R Z7593 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z318 71),(R Z5276 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5777,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6718,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R Z4200 u93 93)⟩,⟨⟨Z618,(R (R Z5375 u48 48) u90 90),Z618,Z618⟩,⟨(R Z1764 u100 100),Z6036,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z3019 57),Z6860,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4931⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5481 u48 48),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6240,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3412,(R Z7220 u99 99),Z3412,Z3412⟩,(R Z5036 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5185 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1224,(R Z5616 u127 127),Z1224,Z1224⟩,⟨Z2434,Z6492,Z2434,Z2434⟩,⟨Z3784,(R Z7712 u99 99),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z392 1),(R Z5308 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1577 u15 15),Z5829,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u126 Z2818 126),Z6747,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4346⟩,⟨⟨Z663,(R (R Z5393 u90 90) u117 117),Z663,Z663⟩,⟨Z1877,Z6092,Z1877,Z1877⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6925 u99 99),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5513 u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2196,Z6292,Z2196,Z2196⟩,⟨Z3472,Z7339,Z3472,Z3472⟩,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5205 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5643 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2512 57),(R Z6554 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3835⟩,⟨⟨(R u76 Z479 76),(R (R Z5331 u90 90) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5958,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2878,(R (R Z6786 u80 80) u99 99),Z2878,Z2878⟩,(R Z4622 u48 48)⟩,⟨⟨(R Z754 u80 80),(R (R Z5412 u90 90) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u40 Z1937 40),Z6136,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7002 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R Z1046 u5 5),(R Z5546 u93 93),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z2241 u99 99),(R Z6334 u80 80),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3547,(R Z7491 u28 28),Z3547,Z3547⟩,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5236,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1393,(R Z5732 u48 48),Z1393,Z1393⟩,⟨Z2611,(R Z6630 u99 99),Z2611,Z2611⟩,Z3883⟩,⟨⟨(R u76 Z576 76),(R (R Z5348 u90 90) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u36 Z1723 36),(R Z5990 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2952 121),Z6825,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4910 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5432,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48),Z6186,(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48),(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩,(R Z5008 u117 117)⟩,⟨⟨Z1108,(R Z5563 u93 93),Z1108,Z1108⟩,⟨(R Z2289 u100 100),Z6380,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3647,(R Z7548 u99 99),Z3647,Z3647⟩,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5163 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1189,(R (R Z5586 u93 93) u127 127),Z1189,Z1189⟩,⟨(R u126 Z2391 126),Z6452,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3735,(R Z7605 u99 99),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z324 71),(R Z5284 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5800 u48 48),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6731,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,(R Z4254 u90 90)⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5380 u90 90),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6048,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u57 Z3029 57),(R Z6866 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5490 u48 48) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6248,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3422,(R Z7254 u28 28),Z3422,Z3422⟩,(R (R Z5041 u48 48) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5191 u84 84) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5625 u48 48),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2450 u127 127),(R Z6508 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3803,(R (R Z7751 u28 28) u99 99),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z405 1),(R Z5312 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5834 u117 117) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2830,Z6753,Z2830,Z2830⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z696,(R (R Z5397 u48 48) u90 90),Z696,Z696⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6112 u80 80),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u116 Z3105 116),(R Z6933 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4959 u48 48)⟩,⟨⟨Z971,(R (R Z5517 u93 93) u117 117),Z971,Z971⟩,⟨Z2208,(R Z6300 u80 80),Z2208,Z2208⟩,⟨Z3498,(R Z7382 u99 99),Z3498,Z3498⟩,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5216,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1358,(R Z5651 u127 127),Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R Z6574 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z5335 u90 90) u93 93),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u1 Z1672 1),Z5966,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2908,Z6798,Z2908,Z2908⟩,(R Z4646 u127 127)⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R Z5417 u90 90) u127 127),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨Z3319,Z7054,Z3319,Z3319⟩,(R Z4984 u48 48)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5550 u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u36 Z2250 36),Z6350,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3570,Z7503,Z3570,Z3570⟩,(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨Z288,(R Z5240 u48 48),Z288,Z288⟩,⟨(R u76 Z1439 76),Z5745,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2634 u52 52),(R Z6642 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u76 Z586 76),(R Z5363 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1743,Z5998,Z1743,Z1743⟩,⟨(R u121 Z2956 121),(R Z6832 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4915 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5438,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),Z6198,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,(R (R Z7130 u28 28) u99 99),Z3357,Z3357⟩,Z5013⟩,⟨⟨(R Z1124 u94 94),(R (R Z5567 u48 48) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6400,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3666,Z7561,Z3666,Z3666⟩,(R Z5117 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5126 u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2342,(R Z6410 u28 28),Z2342,Z2342⟩,⟨Z3690,(R Z7578 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z293,Z5245,Z293,Z293⟩,⟨(R u30 Z1455 30),(R Z5764 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u116 Z2644 116),Z6690,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4116⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5368 u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1757,Z6014,Z1757,Z1757⟩,⟨(R u121 Z2962 121),(R Z6844 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4922⟩,⟨⟨Z877,Z5459,Z877,Z877⟩,⟨(R u121 Z2117 121),Z6212,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3380,(R Z7155 u99 99),Z3380,Z3380⟩,(R Z5022 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5172 u48 48) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,Z5605,Z1200,Z1200⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),(R Z6466 u99 99),(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,⟨Z3763,Z7627,Z3763,Z3763⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5296 u48 48),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1557,(R Z5818 u48 48),Z1557,Z1557⟩,⟨(R (R Z2744 u54 54) u61 61),Z6737,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R Z650 u93 93),(R (R Z5386 u90 90) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6064 u28 28),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u121 Z3046 121),(R Z6891 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4944 u90 90)⟩,⟨⟨Z926,Z5500,Z926,Z926⟩,⟨Z2183,Z6264,Z2183,Z2183⟩,⟨Z3441,(R Z7294 u80 80),Z3441,Z3441⟩,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5197 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1250 57),(R Z5632 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6532,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3823,(R Z7800 u99 99),Z3823,Z3823⟩⟩,⟨⟨Z440,(R (R Z5320 u48 48) u90 90),Z440,Z440⟩,⟨(R u30 Z1608 30),(R (R Z5846 u48 48) u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2850 u39 39),(R Z6764 u80 80),(R Z2850 u39 39),(R Z2850 u39 39)⟩,(R Z4526 u48 48)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5402 u48 48) u90 90) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1920 u117 117),Z6122,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3198 126),(R Z6961 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4971 u93 93)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z5535 u48 48) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2222,(R (R Z6312 u28 28) u80 80),Z2222,Z2222⟩,⟨Z3509,(R (R Z7427 u80 80) u99 99),Z3509,Z3509⟩,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5228 u48 48) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,Z5717,Z1372,Z1372⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6592,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3863⟩,⟨⟨(R u76 Z523 76),(R Z5341 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1704 65),Z5976,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2940 57),Z6809,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4670 u48 48) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5423 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,Z6172,Z1975,Z1975⟩,⟨Z3326,(R Z7069 u80 80),Z3326,Z3326⟩,Z4989⟩,⟨⟨Z1079,(R (R Z5555 u93 93) u117 117),Z1079,Z1079⟩,⟨Z2274,(R Z6362 u28 28),Z2274,Z2274⟩,⟨Z3609,(R Z7523 u28 28),Z3609,Z3609⟩,(R (R Z5101 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5150 u48 48) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),(R Z5578 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2377 126),(R Z6422 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3707,(R Z7589 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z297,(R Z5270 u48 48),Z297,Z297⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5771 u48 48),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u116 Z2694 116),Z6714,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4154 u84 84)⟩,⟨⟨Z599,(R (R Z5372 u90 90) u127 127),Z599,Z599⟩,⟨(R Z1761 u100 100),Z6026,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6852,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4927⟩,⟨⟨Z887,(R Z5466 u48 48),Z887,Z887⟩,⟨(R u121 Z2128 121),Z6232,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7203,Z3386,Z3386⟩,Z5033⟩⟩,⟨⟨⟨Z35,(R (R Z5182 u84 84) u127 127),Z35,Z35⟩,⟨(R Z1207 u8 8),Z5611,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2429,Z6480,Z2429,Z2429⟩,⟨Z3780,(R (R Z7690 u28 28) u99 99),Z3780,Z3780⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5304,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1566,(R (R Z5822 u48 48) u127 127),Z1566,Z1566⟩,⟨(R u126 Z2813 126),(R Z6741 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4310 u90 90) u127 127)⟩,⟨⟨Z654,(R (R Z5390 u48 48) u90 90),Z654,Z654⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z6076 u99 99),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z3059 121),Z6918,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R Z942 u3 3),(R Z5510 u93 93),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2188,Z6278,Z2188,Z2188⟩,⟨Z3469,Z7308,Z3469,Z3469⟩,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5201 u48 48) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5636 u48 48),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z6542 u28 28) u99 99),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3829,Z7850,Z3829,Z3829⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5327 u90 90) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5871 u117 117) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6772 u99 99),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4594 u48 48)⟩,⟨⟨(R u71 Z748 71),(R (R Z5407 u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1924,(R Z6130 u28 28),Z1924,Z1924⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6994 u28 28) u99 99),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z1038,(R (R Z5541 u93 93) u127 127),Z1038,Z1038⟩,⟨Z2238,(R (R Z6322 u80 80) u99 99),Z2238,Z2238⟩,⟨Z3522,(R (R Z7461 u80 80) u99 99),Z3522,Z3522⟩,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨Z267,(R Z5232 u93 93),Z267,Z267⟩,⟨Z1389,Z5729,Z1389,Z1389⟩,⟨(R u116 Z2589 116),Z6614,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3880⟩,⟨⟨Z545,(R (R Z5345 u48 48) u90 90),Z545,Z545⟩,⟨(R u36 Z1714 36),Z5984,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u121 Z2949 121),Z6815,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5427 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2023 71),Z6180,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z7086,Z3335,Z3335⟩,Z5004⟩,⟨⟨(R u30 Z1093 30),(R Z5560 u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u76 Z2281 76),Z6372,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3620,Z7535,Z3620,Z3620⟩,(R (R (R Z5108 u48 48) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5158 u48 48) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2386 126),Z6440,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3713,(R Z7594 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z319 71),Z5277,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5791,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6723,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z4246⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5376 u90 90),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u36 Z1773 36),Z6040,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z3020 57),Z6862,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4935⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5482,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6242,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3413,Z7232,Z3413,Z3413⟩,(R Z5037 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5187 u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1228,(R Z5618 u48 48),Z1228,Z1228⟩,⟨Z2438,(R Z6496 u28 28),Z2438,Z2438⟩,⟨Z3786,(R (R Z7741 u28 28) u99 99),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5309 u117 117) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1578 u15 15),(R Z5831 u127 127),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2825,(R Z6749 u80 80),Z2825,Z2825⟩,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R u30 Z664 30),(R Z5394 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1879,Z6100,Z1879,Z1879⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6928,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4952 u93 93)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5514 u48 48) u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2198,(R Z6294 u80 80),Z2198,Z2198⟩,⟨Z3473,(R (R Z7355 u28 28) u99 99),Z3473,Z3473⟩,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5206 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z5644,Z1341,Z1341⟩,⟨(R u57 Z2515 57),(R Z6556 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3837⟩,⟨⟨Z484,(R (R Z5332 u90 90) u93 93),Z484,Z484⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5960,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u40 Z2888 40),(R Z6790 u80 80),(R u40 Z2888 40),(R u40 Z2888 40)⟩,Z4630⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R Z5413 u90 90) u117 117),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6138,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7009 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4980⟩,⟨⟨(R Z1047 u5 5),(R (R Z5547 u93 93) u117 117),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2242,(R Z6336 u80 80),Z2242,Z2242⟩,⟨Z3548,Z7492,Z3548,Z3548⟩,(R (R (R Z5081 u48 48) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),Z5237,(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u76 Z1426 76),(R Z5736 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2613,(R Z6632 u99 99),Z2613,Z2613⟩,Z3884⟩,⟨⟨(R u76 Z580 76),(R Z5349 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u36 Z1724 36),(R Z5992 u28 28),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2953 121),Z6828,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4911 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5435,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,Z6188,Z2083,Z2083⟩,⟨Z3352,(R Z7100 u99 99),Z3352,Z3352⟩,Z5010⟩,⟨⟨Z1114,(R Z5564 u93 93),Z1114,Z1114⟩,⟨Z2295,Z6386,Z2295,Z2295⟩,⟨Z3656,(R Z7549 u99 99),Z3656,Z3656⟩,(R (R Z5112 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5164 u84 84) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1191,Z5598,Z1191,Z1191⟩,⟨(R u126 Z2393 126),(R Z6456 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3738,(R Z7612 u99 99),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z326 71),(R Z5285 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5801 u48 48) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2735,Z6732,Z2735,Z2735⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z632,(R (R Z5381 u90 90) u127 127),Z632,Z632⟩,⟨(R u36 Z1820 36),Z6052,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u57 Z3031 57),(R Z6868 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4939 u90 90)⟩,⟨⟨Z917,(R Z5492 u48 48),Z917,Z917⟩,⟨Z2167,Z6252,Z2167,Z2167⟩,⟨Z3424,(R Z7265 u99 99),Z3424,Z3424⟩,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5192 u84 84) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5626,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2451 u127 127),Z6512,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3805,(R Z7763 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5313 u90 90) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5836 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2836,(R Z6754 u28 28),Z2836,Z2836⟩,(R Z4414 u93 93)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5398 u48 48) u90 90),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1895 u5 5) u39 39),Z6114,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u116 Z3117 116),(R (R Z6936 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4966 u93 93)⟩,⟨⟨Z973,(R Z5518 u93 93),Z973,Z973⟩,⟨Z2210,(R Z6302 u80 80),Z2210,Z2210⟩,⟨Z3500,(R Z7399 u80 80),Z3500,Z3500⟩,(R (R Z5066 u48 48) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5221 u127 127),Z141,Z141⟩,⟨Z1361,(R Z5652 u127 127),Z1361,Z1361⟩,⟨(R u121 Z2542 121),(R Z6576 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1692 65),Z5968,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2911 116),(R Z6799 u99 99),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4650 u48 48)⟩,⟨⟨Z811,(R Z5418 u93 93),Z811,Z811⟩,⟨Z1968,Z6154,Z1968,Z1968⟩,⟨Z3320,Z7055,Z3320,Z3320⟩,Z4985⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5551 u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u36 Z2256 36),Z6352,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3572,Z7504,Z3572,Z3572⟩,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨Z289,Z5241,Z289,Z289⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5746 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2635 u52 52),(R Z6644 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4082⟩,⟨⟨(R u76 Z587 76),(R Z5364 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1744,Z6000,Z1744,Z1744⟩,⟨(R u121 Z2958 121),Z6835,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5439 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2097 57),Z6200,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3372,(R Z7138 u99 99),Z3372,Z3372⟩,Z5016⟩,⟨⟨(R Z1126 u94 94),(R (R (R Z5568 u48 48) u93 93) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6402,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3670,Z7563,Z3670,Z3670⟩,(R Z5118 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5140 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),(R Z5575 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2344,(R Z6412 u28 28),Z2344,Z2344⟩,⟨Z3691,(R Z7581 u99 99),Z3691,Z3691⟩⟩,⟨⟨Z294,(R Z5246 u127 127),Z294,Z294⟩,⟨Z1458,Z5766,Z1458,Z1458⟩,⟨(R u116 Z2646 116),Z6700,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5369 u90 90) u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1758,Z6016,Z1758,Z1758⟩,⟨(R u121 Z2963 121),(R Z6845 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4923 u93 93)⟩,⟨⟨Z879,(R Z5460 u117 117),Z879,Z879⟩,⟨(R u121 Z2119 121),Z6218,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,(R Z7157 u99 99),Z3382,Z3382⟩,Z5027⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5174 u48 48) u84 84) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u8 8),(R Z5607 u127 127),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R (R (R Z2425 u15 15) u39 39) u48 48),(R Z6468 u99 99),(R (R (R Z2425 u15 15) u39 39) u48 48),(R (R (R Z2425 u15 15) u39 39) u48 48)⟩,⟨Z3775,Z7654,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5297 u48 48) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1558,(R (R Z5819 u48 48) u117 117),Z1558,Z1558⟩,⟨(R Z2745 u61 61),(R Z6738 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R Z651 u93 93),(R Z5387 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6068,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u121 Z3047 121),(R Z6894 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4945 u48 48) u90 90)⟩,⟨⟨(R Z938 u3 3),(R Z5502 u127 127),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2185,(R Z6266 u99 99),Z2185,Z2185⟩,⟨Z3443,(R (R Z7297 u28 28) u80 80),Z3443,Z3443⟩,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5198 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1251 57),(R Z5633 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6534 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3824,(R Z7802 u99 99),Z3824,Z3824⟩⟩,⟨⟨Z459,(R Z5321 u90 90),Z459,Z459⟩,⟨Z1614,(R (R Z5847 u48 48) u117 117),Z1614,Z1614⟩,⟨Z2857,Z6766,Z2857,Z2857⟩,Z4548⟩,⟨⟨(R u71 Z742 71),(R (R Z5404 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1921 u117 117),Z6124,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3204 126),(R Z6964 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4972 u48 48) u93 93)⟩,⟨⟨Z1023,(R Z5537 u93 93),Z1023,Z1023⟩,⟨Z2234,(R Z6314 u80 80),Z2234,Z2234⟩,⟨Z3512,(R Z7430 u80 80),Z3512,Z3512⟩,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5229 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1373,Z5723,Z1373,Z1373⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6600,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R u76 Z525 76),(R Z5342 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1706 u99 99),Z5978,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2945 57),Z6810,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4674⟩,⟨⟨(R u1 Z825 1),(R (R Z5424 u48 48) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1976 u104 104),(R Z6174 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3327,(R (R Z7072 u28 28) u80 80),Z3327,Z3327⟩,(R Z4990 u127 127)⟩,⟨⟨(R u30 Z1081 30),(R Z5557 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u76 Z2275 76),(R Z6364 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3610,(R (R Z7524 u28 28) u99 99),Z3610,Z3610⟩,(R (R Z5102 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5155 u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1145 7),(R Z5579 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2380 126),(R Z6424 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3708,(R (R Z7590 u28 28) u99 99),Z3708,Z3708⟩⟩,⟨⟨Z298,Z5272,Z298,Z298⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5772 u48 48),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u116 Z2697 116),Z6715,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z4162 u48 48) u84 84)⟩,⟨⟨Z606,(R Z5373 u90 90),Z606,Z606⟩,⟨(R Z1762 u100 100),Z6028,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6856 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4929⟩,⟨⟨Z897,Z5471,Z897,Z897⟩,⟨Z2136,(R Z6234 u80 80),Z2136,Z2136⟩,⟨Z3388,Z7206,Z3388,Z3388⟩,Z5034⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5183 u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1222,(R Z5613 u117 117),Z1222,Z1222⟩,⟨Z2431,Z6484,Z2431,Z2431⟩,⟨Z3782,(R Z7698 u99 99),Z3782,Z3782⟩⟩,⟨⟨Z387,Z5305,Z387,Z387⟩,⟨Z1568,Z5823,Z1568,Z1568⟩,⟨(R u126 Z2815 126),Z6744,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4334⟩,⟨⟨(R u30 Z655 30),(R Z5391 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1871,Z6080,Z1871,Z1871⟩,⟨(R u121 Z3060 121),Z6919,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4949 u90 90)⟩,⟨⟨(R Z943 u3 3),(R Z5511 u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,⟨Z3470,Z7311,Z3470,Z3470⟩,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5202 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1293 30),(R (R Z5637 u48 48) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2507,(R (R Z6544 u28 28) u99 99),Z2507,Z2507⟩,Z3830⟩,⟨⟨Z473,(R (R Z5329 u90 90) u93 93),Z473,Z473⟩,⟨(R (R Z1654 u94 94) u128 128),Z5954,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6780 u80 80),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4602⟩,⟨⟨(R u71 Z749 71),(R (R Z5408 u90 90) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1925 40),(R Z6132 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3231,(R Z6995 u28 28),Z3231,Z3231⟩,(R Z4976 u93 93)⟩,⟨⟨Z1041,(R Z5543 u93 93),Z1041,Z1041⟩,⟨(R Z2239 u99 99),(R (R Z6324 u80 80) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3545,(R Z7485 u80 80),Z3545,Z3545⟩,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5233 u93 93),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1390,Z5730,Z1390,Z1390⟩,⟨(R u116 Z2598 116),Z6620,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3881⟩,⟨⟨(R u76 Z574 76),(R Z5346 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u36 Z1715 36),Z5986,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2950 121),Z6818,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5429 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6182,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3337,(R Z7088 u99 99),Z3337,Z3337⟩,(R Z5005 u48 48)⟩,⟨⟨Z1103,(R Z5561 u93 93),Z1103,Z1103⟩,⟨(R u76 Z2284 76),(R Z6374 u99 99),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3644,(R Z7539 u99 99),Z3644,Z3644⟩,(R (R Z5109 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5159 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1182,Z1182⟩,⟨(R u126 Z2388 126),Z6446,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3716,(R Z7598 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z320 71),(R Z5278 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5794,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6724 u99 99),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z4248⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5378 u90 90) u117 117),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1779,(R Z6044 u80 80),Z1779,Z1779⟩,⟨(R u57 Z3021 57),(R Z6863 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4936 u127 127)⟩,⟨⟨(R Z913 u84 84),Z5483,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2160 u58 58),Z6244,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3415,(R Z7241 u99 99),Z3415,Z3415⟩,(R Z5039 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5188 u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5619,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2448 u127 127),Z6500,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3787,(R Z7742 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z401 1),Z5310,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1579 u15 15),(R Z5832 u117 117),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2826,Z6750,Z2826,Z2826⟩,(R Z4404 u93 93)⟩,⟨⟨Z683,(R Z5395 u90 90),Z683,Z683⟩,⟨Z1888,Z6104,Z1888,Z1888⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6931,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4953⟩,⟨⟨(R Z967 u84 84),(R Z5515 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2202,(R Z6296 u80 80),Z2202,Z2202⟩,⟨Z3488,Z7366,Z3488,Z3488⟩,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5207 u90 90) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1353,(R Z5647 u117 117),Z1353,Z1353⟩,⟨(R u57 Z2518 57),(R Z6560 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3840⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5333 u48 48) u90 90) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6794,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4632⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1955,(R Z6142 u99 99),Z1955,Z1955⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7018 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4981⟩,⟨⟨(R Z1049 u5 5),(R Z5548 u93 93),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u36 Z2244 36),(R Z6340 u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3550,(R Z7494 u99 99),Z3550,Z3550⟩,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z273 u8 8),Z5238,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1427,Z5741,Z1427,Z1427⟩,⟨Z2625,(R Z6638 u99 99),Z2625,Z2625⟩,Z3886⟩,⟨⟨(R u76 Z581 76),(R Z5350 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u36 Z1726 36),Z5994,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2954 121),(R Z6829 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4913 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5436 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2086 57),Z6192,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z7114,Z3353,Z3353⟩,(R Z5011 u127 127)⟩,⟨⟨Z1115,(R (R Z5565 u93 93) u127 127),Z1115,Z1115⟩,⟨Z2306,Z6390,Z2306,Z2306⟩,⟨Z3658,(R Z7551 u99 99),Z3658,Z3658⟩,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5166 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,Z5599,Z1193,Z1193⟩,⟨(R u126 Z2394 126),Z6460,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3754,(R Z7614 u99 99),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z327 71),(R Z5288 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5812 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6733 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4286 u48 48) u90 90)⟩,⟨⟨(R Z646 u93 93),(R Z5382 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u36 Z1822 36),Z6056,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z3032 57),Z6878,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4941 u90 90)⟩,⟨⟨Z919,(R (R Z5493 u48 48) u127 127),Z919,Z919⟩,⟨Z2173,(R Z6256 u28 28),Z2173,Z2173⟩,⟨Z3425,(R Z7274 u99 99),Z3425,Z3425⟩,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5193 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1239 57),(R Z5628 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2452 u127 127),Z6518,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3806,(R Z7769 u99 99),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z418 65),(R Z5314 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5837 u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2840,Z6756,Z2840,Z2840⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5399 u48 48) u90 90) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1898,Z6116,Z1898,Z1898⟩,⟨(R Z3120 u128 128),(R (R Z6939 u80 80) u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4968 u93 93)⟩,⟨⟨Z976,(R Z5519 u93 93),Z976,Z976⟩,⟨Z2212,(R Z6304 u80 80),Z2212,Z2212⟩,⟨Z3501,(R (R Z7404 u80 80) u99 99),Z3501,Z3501⟩,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5222 u93 93),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R Z1363 u28 28),(R Z5710 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),Z6580,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3860⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5337 u90 90) u93 93),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1694 65),(R Z5970 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2917 116),Z6802,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4654 u48 48)⟩,⟨⟨(R u1 Z814 1),(R Z5420 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨Z3321,(R Z7058 u28 28),Z3321,Z3321⟩,Z4986⟩,⟨⟨Z1076,(R (R Z5552 u48 48) u93 93),Z1076,Z1076⟩,⟨Z2269,Z6356,Z2269,Z2269⟩,⟨Z3574,Z7508,Z3574,Z3574⟩,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨Z290,Z5242,Z290,Z290⟩,⟨(R u30 Z1448 30),(R Z5748 u117 117),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R Z2637 u52 52),(R Z6652 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4086⟩,⟨⟨(R u76 Z588 76),(R Z5365 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1746,(R Z6002 u99 99),Z1746,Z1746⟩,⟨(R u121 Z2959 121),(R Z6840 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4919 u84 84)⟩,⟨⟨Z859,Z5440,Z859,Z859⟩,⟨(R u57 Z2099 57),Z6204,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3373,Z7141,Z3373,Z3373⟩,Z5018⟩,⟨⟨(R Z1127 u94 94),(R (R Z5569 u48 48) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6404,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3672,(R Z7571 u99 99),Z3672,Z3672⟩,(R Z5121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5146 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨Z3692,Z7584,Z3692,Z3692⟩⟩,⟨⟨Z295,Z5258,Z295,Z295⟩,⟨Z1461,(R Z5768 u48 48),Z1461,Z1461⟩,⟨(R Z2665 u99 99),Z6708,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5370 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1759 u100 100),Z6018,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2964 121),Z6848,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4924⟩,⟨⟨Z882,Z5462,Z882,Z882⟩,⟨(R u121 Z2121 121),Z6220,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3384,Z7169,Z3384,Z3384⟩,(R Z5029 u48 48)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5176 u48 48) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1205 u8 8),Z5608,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u48 48),Z6472,(R (R (R Z2426 u15 15) u39 39) u48 48),(R (R (R Z2426 u15 15) u39 39) u48 48)⟩,⟨Z3776,(R Z7667 u99 99),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z363 71),Z5301,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1560,(R Z5820 u48 48),Z1560,Z1560⟩,⟨(R u126 Z2809 126),Z6739,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4306 u90 90)⟩,⟨⟨Z652,(R Z5388 u90 90),Z652,Z652⟩,⟨(R u36 Z1833 36),Z6070,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z3048 121),Z6897,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4946 u90 90)⟩,⟨⟨(R Z940 u3 3),(R (R Z5505 u117 117) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2186,(R Z6268 u99 99),Z2186,Z2186⟩,⟨Z3445,(R (R Z7300 u80 80) u99 99),Z3445,Z3445⟩,(R Z5055 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5199 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),(R (R Z5634 u48 48) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6536 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3826,Z7804,Z3826,Z3826⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5323 u90 90) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u30 Z1620 30),(R (R Z5848 u48 48) u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6769 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4562 u48 48)⟩,⟨⟨(R u71 Z745 71),(R Z5405 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1922 u117 117),Z6126,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3205 126),(R Z6985 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4973 u93 93)⟩,⟨⟨Z1027,(R (R Z5538 u93 93) u117 117),Z1027,Z1027⟩,⟨(R Z2236 u99 99),(R Z6316 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3519,(R (R Z7437 u80 80) u99 99),Z3519,Z3519⟩,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5230 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1375,(R Z5725 u48 48),Z1375,Z1375⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6602 u99 99),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3868⟩,⟨⟨(R u76 Z526 76),(R Z5343 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,⟨(R u57 Z2946 57),(R Z6811 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4716 u117 117)⟩,⟨⟨(R u1 Z827 1),(R Z5425 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2018 71),(R Z6176 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,(R Z7078 u80 80),Z3328,Z3328⟩,Z5002⟩,⟨⟨Z1082,(R (R Z5558 u93 93) u127 127),Z1082,Z1082⟩,⟨(R u76 Z2278 76),Z6368,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3611,(R Z7527 u28 28),Z3611,Z3611⟩,(R (R Z5104 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5156 u84 84) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1146 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2382 126),Z6428,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3710,(R Z7591 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u39 39),Z5275,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u39 39),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u39 39)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5773 u48 48) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u116 Z2703 116),(R Z6716 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4184 u84 84)⟩,⟨⟨Z609,(R Z5374 u90 90),Z609,Z609⟩,⟨Z1763,Z6032,Z1763,Z1763⟩,⟨Z3018,Z6859,Z3018,Z3018⟩,(R Z4930 u48 48)⟩,⟨⟨Z909,Z5473,Z909,Z909⟩,⟨Z2151,(R Z6236 u80 80),Z2151,Z2151⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5184 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1223,Z5614,Z1223,Z1223⟩,⟨Z2432,Z6490,Z2432,Z2432⟩,⟨Z3783,(R Z7705 u99 99),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z389 1),(R Z5306 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1574 u15 15),(R Z5828 u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u126 Z2816 126),Z6745,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4342 u48 48)⟩,⟨⟨Z657,(R Z5392 u90 90),Z657,Z657⟩,⟨Z1876,Z6086,Z1876,Z1876⟩,⟨Z3071,(R Z6922 u28 28),Z3071,Z3071⟩,(R Z4950 u90 90)⟩,⟨⟨Z958,(R Z5512 u93 93),Z958,Z958⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,⟨Z3471,Z7316,Z3471,Z3471⟩,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5204 u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1305 30),(R Z5642 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2509 57),(R Z6548 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833⟩,⟨⟨(R u76 Z477 76),(R (R Z5330 u90 90) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5956,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6785 u80 80),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4610⟩,⟨⟨(R u71 Z751 71),(R Z5410 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1928 40),Z6134,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6997 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4977 u93 93)⟩,⟨⟨(R Z1044 u5 5),(R (R Z5544 u48 48) u93 93),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z2240 u99 99),(R Z6328 u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3546,Z7489,Z3546,Z3546⟩,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5234 u93 93) u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1391,(R Z5731 u127 127),Z1391,Z1391⟩,⟨(R u116 Z2602 116),Z6628,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3882⟩,⟨⟨(R u76 Z575 76),(R Z5347 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1720,Z5988,Z1720,Z1720⟩,⟨(R u121 Z2951 121),(R Z6822 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4908 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5430 u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6184,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z3341,Z7091,Z3341,Z3341⟩,Z5007⟩,⟨⟨Z1105,(R (R Z5562 u93 93) u117 117),Z1105,Z1105⟩,⟨(R u76 Z2287 76),(R Z6376 u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3645,(R Z7546 u99 99),Z3645,Z3645⟩,(R (R Z5110 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5161 u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,(R (R Z5585 u93 93) u127 127),Z1187,Z1187⟩,⟨(R u126 Z2390 126),Z6448,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3718,Z7601,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z322 71),Z5283,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5796 u48 48),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6725,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4250 u127 127)⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z5379 u90 90),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6046,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u57 Z3022 57),(R Z6865 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4937 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5487 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6246,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3417,(R (R Z7250 u28 28) u99 99),Z3417,Z3417⟩,(R Z5040 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5622,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2449,(R Z6506 u99 99),Z2449,Z2449⟩,⟨Z3789,(R (R Z7748 u28 28) u99 99),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z404 1),(R Z5311 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1585,(R Z5833 u117 117),Z1585,Z1585⟩,⟨Z2827,Z6751,Z2827,Z2827⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z687,(R (R Z5396 u90 90) u127 127),Z687,Z687⟩,⟨(R (R Z1893 u5 5) u39 39),Z6108,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6932 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4955⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5516 u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2207,(R Z6298 u80 80),Z2207,Z2207⟩,⟨Z3489,(R Z7370 u99 99),Z3489,Z3489⟩,(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5208 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1355,(R (R Z5649 u117 117) u127 127),Z1355,Z1355⟩,⟨(R u121 Z2535 121),(R Z6568 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨Z493,(R (R Z5334 u90 90) u93 93),Z493,Z493⟩,⟨(R u1 Z1666 1),Z5964,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2905 116),Z6797,(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4644⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),(R (R Z5416 u90 90) u127 127),(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨Z1956,(R Z6144 u99 99),Z1956,Z1956⟩,⟨Z3318,Z7033,Z3318,Z3318⟩,Z4983⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5549 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2245,(R Z6348 u80 80),Z2245,Z2245⟩,⟨Z3564,Z7497,Z3564,Z3564⟩,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨Z287,Z5239,Z287,Z287⟩,⟨(R u76 Z1430 76),(R Z5742 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2632,(R Z6640 u99 99),Z2632,Z2632⟩,(R Z4060 u90 90)⟩,⟨⟨(R u76 Z582 76),(R (R Z5351 u90 90) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1729,Z5996,Z1729,Z1729⟩,⟨(R u121 Z2955 121),Z6831,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4914 u48 48) u84 84)⟩,⟨⟨(R u65 Z853 65),Z5437,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),(R Z6196 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,(R Z7121 u99 99),Z3355,Z3355⟩,Z5012⟩,⟨⟨Z1118,(R (R Z5566 u48 48) u93 93),Z1118,Z1118⟩,⟨Z2310,Z6392,Z2310,Z2310⟩,⟨Z3663,Z7553,Z3663,Z3663⟩,(R Z5116 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5170 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1195,(R Z5601 u48 48),Z1195,Z1195⟩,⟨Z2401,Z6462,Z2401,Z2401⟩,⟨Z3756,(R Z7615 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z329 71),(R Z5291 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1553,(R (R Z5813 u117 117) u127 127),Z1553,Z1553⟩,⟨(R (R Z2741 u54 54) u61 61),Z6734,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4288 u48 48) u90 90)⟩,⟨⟨Z647,(R (R Z5383 u48 48) u90 90),Z647,Z647⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6060,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u57 Z3033 57),Z6887,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4942 u90 90)⟩,⟨⟨Z922,(R Z5498 u127 127),Z922,Z922⟩,⟨Z2177,Z6258,Z2177,Z2177⟩,⟨Z3427,(R Z7277 u99 99),Z3427,Z3427⟩,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5194 u90 90) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1242 57),Z5629,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2453 u127 127),Z6520,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3808,(R Z7797 u99 99),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z424 65),(R Z5316 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5841 u48 48),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2848 u39 39),(R Z6757 u99 99),(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4440⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5400 u48 48) u90 90),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1902,Z6118,Z1902,Z1902⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6942 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4969 u93 93)⟩,⟨⟨Z982,(R (R Z5520 u93 93) u127 127),Z982,Z982⟩,⟨Z2213,(R Z6308 u80 80),Z2213,Z2213⟩,⟨Z3503,(R (R Z7413 u28 28) u80 80),Z3503,Z3503⟩,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5224 u93 93),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1364 u28 28),Z5714,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),Z6586,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3861⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5338 u90 90) u93 93),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u65 Z1695 65),(R Z5972 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6807,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4662 u48 48)⟩,⟨⟨(R u1 Z817 1),(R Z5421 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1971 u104 104),Z6166,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3322,Z7064,Z3322,Z3322⟩,(R Z4987 u117 117)⟩,⟨⟨Z1077,(R Z5553 u93 93),Z1077,Z1077⟩,⟨Z2271,Z6358,Z2271,Z2271⟩,⟨Z3579,(R Z7515 u99 99),Z3579,Z3579⟩,(R Z5091 u84 84)⟩⟩,⟨⟨⟨Z291,(R Z5243 u117 117),Z291,Z291⟩,⟨(R u30 Z1449 30),(R Z5752 u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2638 u52 52),Z6664,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4094 u48 48)⟩,⟨⟨(R u76 Z592 76),(R (R Z5366 u48 48) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1755,(R Z6004 u99 99),Z1755,Z1755⟩,⟨(R u121 Z2960 121),(R (R Z6841 u28 28) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z864,Z5441,Z864,Z864⟩,⟨(R u121 Z2112 121),(R Z6206 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3375,(R Z7145 u99 99),Z3375,Z3375⟩,Z5019⟩,⟨⟨(R Z1128 u94 94),(R (R Z5570 u48 48) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6406,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3677,Z7572,Z3677,Z3677⟩,(R (R Z5123 u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27475 ok27475)
