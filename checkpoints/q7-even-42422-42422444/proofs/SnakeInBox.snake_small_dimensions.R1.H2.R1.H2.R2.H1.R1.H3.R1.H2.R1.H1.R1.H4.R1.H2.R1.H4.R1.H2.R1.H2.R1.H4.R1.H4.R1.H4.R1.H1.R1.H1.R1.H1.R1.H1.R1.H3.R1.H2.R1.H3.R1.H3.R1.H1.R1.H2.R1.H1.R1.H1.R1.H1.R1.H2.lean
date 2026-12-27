import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s22983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227816532) (lf 155653) (lf 155653)) (node (lf 30239992635415) (lf 6124985639985762959368) (lf 30239992635415) (lf 30239992635415)) (lf 53332690018337) (lf 3391829)) (node (node (lf 95118293049477) (lf 1008916274136957000) (lf 95118293049477) (lf 95118293049477)) (node (lf 175926222913568) (lf 7010429357724455305228) (lf 175926222913568) (lf 175926222913568)) (lf 61030076801099) (lf 10470088732)) (node (node (lf 14564139145) (lf 666607519493423112) (lf 14564139145) (lf 14564139145)) (node (lf 13490512069) (lf 891795194289324054) (lf 13490512069) (lf 13490512069)) (lf 7986667575) (lf 1026943869403299936)) (node (node (lf 1324087979945549858) (lf 134703328296992) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 121510330671253) (lf 828759099599880230) (lf 121510330671253) (lf 121510330671253)) (lf 3211535) (lf 1117015860944044072))) (node (node (node (lf 1335435) (lf 15435874394) (lf 1335435) (lf 1335435)) (node (lf 105015642841239) (lf 8191029983444245594120) (lf 105015642841239) (lf 105015642841239)) (lf 15504023779) (lf 3514795)) (node (node (lf 9731940489) (lf 1008922871206723668) (lf 9731940489) (lf 9731940489)) (node (lf 15235326147) (lf 747674506507845644) (lf 15235326147) (lf 15235326147)) (lf 1957999) (lf 1116987274916986924)) (node (node (lf 18143888187405) (lf 1103503963624030216) (lf 18143888187405) (lf 18143888187405)) (node (lf 614469) (lf 882790193923620890) (lf 614469) (lf 614469)) (lf 1040507) (lf 10469720092)) (node (node (lf 1400875) (lf 1103478676869480486) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 8191246172719034187814) (lf 1777753) (lf 1777753)) (lf 3195163) (lf 900814490588217388))) (node (node (node (lf 10000343173) (lf 16643981418) (lf 10000343173) (lf 10000343173)) (node (lf 12819194011) (lf 7010510420318724866056) (lf 12819194011) (lf 12819194011)) (lf 9003074083391570215076) (lf 3309935)) (node (node (lf 12013756563) (lf 1144039658134208598) (lf 12013756563) (lf 12013756563)) (node (lf 125908377215173) (lf 909828289194442764) (lf 125908377215173) (lf 125908377215173)) (lf 974899) (lf 900819990092513334)) (node (node (lf 14966579351) (lf 1103503963892465676) (lf 14966579351) (lf 14966579351)) (node (lf 13893198023) (lf 108863999754272) (lf 13893198023) (lf 13893198023)) (lf 14093884496544365527102) (lf 1116978477548781596)) (node (node (lf 97318390243469) (lf 134702926594110) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368585) (lf 999906881764573252) (lf 14564368585) (lf 14564368585)) (lf 3195179) (lf 9372062976718496792620))) (node (node (node (lf 145140366778372) (lf 954868681233039424) (lf 145140366778372) (lf 145140366778372)) (node (lf 1432213955031851062) (lf 7969849198544423469064) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 16577781927) (lf 3187075)) (node (node (lf 152837888065559) (lf 8486529217773582450784) (lf 152837888065559) (lf 152837888065559)) (node (lf 1035937878814244998) (lf 747678904554356756) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 991349) (lf 1144024265575612488)) (node (node (lf 11476983971) (lf 134702523662358) (lf 11476983971) (lf 11476983971)) (node (lf 5839151123) (lf 828759099465662500) (lf 5839151123) (lf 5839151123)) (lf 3350935) (lf 1008916274136809512)) (node (node (lf 167130062790696) (lf 1103503968992739416) (lf 167130062790696) (lf 167130062790696)) (node (lf 1826911) (lf 8781650085962545086532) (lf 1826911) (lf 1826911)) (lf 3547567) (lf 123158187999296)))) (node (node (node (node (lf 548883) (lf 14227947604) (lf 548883) (lf 548883)) (node (lf 11437260579116744491030) (lf 7305577260705321746440) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 123710025212121) (lf 3359063)) (node (node (lf 774704907479523466) (lf 8486511190180933402696) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106115624304824) (lf 7969660049559096819724) (lf 106115624304824) (lf 106115624304824)) (lf 109412288167125515646877738) (lf 1116978478555529244)) (node (node (lf 118759605059720) (lf 134699301470216) (lf 118759605059720) (lf 118759605059720)) (node (lf 13490512009) (lf 7305658333195195957270) (lf 13490512009) (lf 13490512009)) (lf 17114783975) (lf 1117019160485757030)) (node (node (lf 100066766635142) (lf 134705073340448) (lf 100066766635142) (lf 100066766635142)) (node (lf 9003002017000365523092) (lf 882806693175001126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223) (lf 105564659515436))) (node (node (node (lf 1597603) (lf 125359358771296) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925142) (lf 792708304429383688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15504007331) (lf 3457381)) (node (node (lf 1204243) (lf 9150593983432754987092) (lf 1204243) (lf 1204243)) (node (lf 14161633475) (lf 972854491231813644) (lf 14161633475) (lf 14161633475)) (lf 1648386740300103758) (lf 14228185172)) (node (node (lf 121506572230797) (lf 1103464381473275916) (lf 121506572230797) (lf 121506572230797)) (node (lf 1495254454881517580) (lf 7305793443383040573466) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 2007277) (lf 139648446742556)) (node (node (lf 11611234467) (lf 1103489671985922086) (lf 11611234467) (lf 11611234467)) (node (lf 53332287348809) (lf 7305793455477668479024) (lf 53332287348809) (lf 53332287348809)) (lf 3211553) (lf 94564040491052))) (node (node (node (lf 11074117765) (lf 1116992771199778870) (lf 11074117765) (lf 11074117765)) (node (lf 104466222497946) (lf 8191102041038283653128) (lf 104466222497946) (lf 104466222497946)) (lf 61029808136231) (lf 3391859)) (node (node (lf 46731190509587) (lf 1026943867054456922) (lf 46731190509587) (lf 46731190509587)) (node (lf 1026930679425286276) (lf 7969876222341210996748) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 111830139851395718072385586) (lf 900825487650652224)) (node (node (lf 158333969637404) (lf 1103475377126588436) (lf 158333969637404) (lf 158333969637404)) (node (lf 16040714439) (lf 999903577189629984) (lf 16040714439) (lf 16040714439)) (lf 140203773386943) (lf 13422362664)) (node (node (lf 130303739076749) (lf 134704671424600) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711885001) (lf 972888582535184458) (lf 16711885001) (lf 16711885001)) (lf 3457325) (lf 12214517814))) (node (node (node (lf 13490004101) (lf 105560230543424) (lf 13490004101) (lf 13490004101)) (node (lf 17114341567) (lf 7453376393276635529224) (lf 17114341567) (lf 17114341567)) (lf 131407143297191) (lf 3416479)) (node (node (lf 12282224791) (lf 9150621011627589025888) (lf 12282224791) (lf 12282224791)) (node (lf 4899528773) (lf 972858889278324756) (lf 4899528773) (lf 4899528773)) (lf 2007269) (lf 1035944471588290644)) (node (node (lf 15235113123) (lf 1103503964563554326) (lf 15235113123) (lf 15235113123)) (node (lf 1744981) (lf 882806693040783396) (lf 1744981) (lf 1744981)) (lf 3383707) (lf 1008922871206674472)) (node (node (lf 105564995944592) (lf 5534653800828964536328) (lf 105564995944592) (lf 105564995944592)) (lf 69825364451415) (lf 3260743) (lf 136352327729216)))) (node (node (node (node (lf 1138821) (lf 15033172054) (lf 1138821) (lf 1138821)) (node (lf 101717107957927) (lf 5682272789415183171592) (lf 101717107957927) (lf 101717107957927)) (lf 15101313240) (lf 3391835)) (node (node (lf 1187975) (lf 9150611991234194735176) (lf 1187975) (lf 1187975)) (node (lf 1597507) (lf 7969669056758351577100) (lf 1597507) (lf 1597507)) (lf 893035) (lf 9060401192)) (node (node (lf 155037179535378) (lf 1103475376321282056) (lf 155037179535378) (lf 155037179535378)) (node (lf 14564270217) (lf 7969786155846221561878) (lf 14564270217) (lf 14564270217)) (lf 2039929) (lf 1008892084880736284)) (node (node (lf 1035927981061849222) (lf 101166076616740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 999900283486847014) (lf 48934106488855) (lf 48934106488855)) (lf 3277077) (lf 11543461932))) (node (node (node (lf 1409359877) (lf 139653010145376) (lf 1409359877) (lf 1409359877)) (node (lf 12953526455) (lf 972852292208558088) (lf 12953526455) (lf 12953526455)) (lf 13134604257418382426148) (lf 3408231)) (node (node (lf 3422740499) (lf 9372062998708729348180) (lf 3422740499) (lf 3422740499)) (node (lf 4899512387) (lf 828753600296828940) (lf 4899512387) (lf 4899512387)) (lf 140203773452495) (lf 1138778)) (node (node (lf 990878240020267148) (lf 1103473177566429196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 778319) (lf 891802890870751264) (lf 778319) (lf 778319)) (lf 1941693) (lf 1026906483659063324)) (node (node (lf 26941055131661) (lf 1103503965637296166) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 7969903263730184568880) (lf 66526963769429) (lf 66526963769429)) (lf 3195173) (lf 1116987273641672748))) (node (node (node (lf 13221798021) (lf 1026920777712959542) (lf 13221798021) (lf 13221798021)) (node (lf 1548461) (lf 828759097586614280) (lf 1548461) (lf 1548461)) (lf 13208400242012120989734) (lf 3252619)) (node (node (lf 10537312389) (lf 1144037459110920282) (lf 10537312389) (lf 10537312389)) (node (lf 47834058006599) (lf 7969669061156398088212) (lf 47834058006599) (lf 47834058006599)) (lf 2007219) (lf 1116998269764829248)) (node (node (lf 2617548835) (lf 1103490770289606676) (lf 2617548835) (lf 2617548835)) (node (lf 6510207049) (lf 972886377069330464) (lf 6510207049) (lf 6510207049)) (lf 140203706269886) (lf 15033172008)) (node (node (lf 8707709976289488486540) (lf 1103490773510832196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12765696389844703002698) (lf 7969876249829001691198) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522871) (lf 126456051843126))) (node (node (node (lf 1269899) (lf 1116998268758081600) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 5534689831825006821388) (lf 17114325175) (lf 17114325175)) (lf 2040039) (lf 3539325)) (node (node (lf 12416376981) (lf 9372063005305799114848) (lf 12416376981) (lf 12416376981)) (node (lf 4899528713) (lf 828753600833699860) (lf 4899528713) (lf 4899528713)) (lf 8121147495) (lf 125353386082390)) (node (node (lf 125905692565667) (lf 1103473178505953306) (lf 125905692565667) (lf 125905692565667)) (node (lf 102762974708232082422267924) (lf 7305793448880598712356) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3260681) (lf 123151745466408)) (node (node (lf 1499315) (lf 6272523563778688778248) (lf 1499315) (lf 1499315)) (lf 139653010940110) (lf 3457357) (lf 13422510152)))) (node (node (node (node (lf 1204359) (lf 16643981398) (lf 1204359) (lf 1204359)) (node (lf 135802505339063) (lf 6493929528659879837704) (lf 135802505339063) (lf 135802505339063)) (lf 7181475939) (lf 3277151)) (node (node (lf 1302663) (lf 9372062992111659581512) (lf 1302663) (lf 1302663)) (node (lf 97322144410151951708749891) (lf 7231817308207136849932) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 892973) (lf 9329000488)) (node (node (lf 1286173) (lf 1103489669972656136) (lf 1286173) (lf 1286173)) (node (lf 58829174300739) (lf 8191327228716233981974) (lf 58829174300739) (lf 58829174300739)) (lf 206716307144792) (lf 100066027552796)) (node (node (lf 26940786647049) (lf 1103492970386636836) (lf 26940786647049) (lf 26940786647049)) (node (lf 65426780905495) (lf 7969876236634862157862) (lf 65426780905495) (lf 65426780905495)) (lf 3277079) (lf 11543593004))) (node (node (node (lf 2483134469) (lf 139653278580836) (lf 2483134469) (lf 2483134469)) (node (lf 136352328261814) (lf 7231862342004387381256) (lf 136352328261814) (lf 136352328261814)) (lf 15369789605) (lf 3391851)) (node (node (lf 14161191059) (lf 1117015860944044118) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 7305703363693911605260) (lf 55531042054213) (lf 55531042054213)) (lf 1941681) (lf 1138794)) (node (node (lf 10671579287) (lf 1103490769752735756) (lf 10671579287) (lf 10671579287)) (node (lf 7449731147) (lf 891803990382395424) (lf 7449731147) (lf 7449731147)) (lf 69826438225983) (lf 9371954881531346681884)) (node (node (lf 97318390292645) (lf 134702523875376) (lf 97318390292645) (lf 97318390292645)) (node (lf 12691900407449987498056) (lf 999903583229689918) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3309863) (lf 1026915280154820652))) (node (node (node (lf 1368199) (lf 8265042170506912530496) (lf 1368199) (lf 1368199)) (node (lf 12684992669) (lf 891813890416492552) (lf 12684992669) (lf 12684992669)) (lf 16577847527) (lf 3449251)) (node (node (lf 47832446984211) (lf 1117019159478976602) (lf 47832446984211) (lf 47832446984211)) (node (lf 12027736546106405347394) (lf 7231817312605183361044) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1859795) (lf 1026930675263766600)) (node (node (lf 11208532131) (lf 134700240994326) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 7305658340891777351716) (lf 5839167571) (lf 5839167571)) (lf 3195139) (lf 16643981352)) (node (node (lf 35737416605737) (lf 1103500669249847366) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101305045) (lf 7969885260326791331908) (lf 15101305045) (lf 15101305045)) (lf 3350935) (lf 109964048269376))) (node (node (node (lf 3020136461) (lf 9150539933640156676168) (lf 3020136461) (lf 3020136461)) (node (lf 1581121) (lf 6124985642184786214924) (lf 1581121) (lf 1581121)) (lf 1876169) (lf 3441023)) (node (node (lf 14564139159) (lf 9372063007504822370404) (lf 14564139159) (lf 14564139159)) (node (lf 48933166948361) (lf 7305793440084505690132) (lf 48933166948361) (lf 48933166948361)) (lf 8523800663) (lf 136348770959446)) (node (node (lf 1026915284114751620) (lf 1103500666297057306) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510330785989) (lf 8191246171619522560036) (lf 121510330785989) (lf 121510330785989)) (lf 3195149) (lf 139646433148968)) (node (node (lf 1466515) (lf 5534689829625983565832) (lf 1466515) (lf 1466515)) (lf 1144037465621381278) (lf 3244369) (lf 13422641224))))) (node (node (node (node (node (lf 286725) (lf 123159530176596) (lf 286725) (lf 286725)) (node (lf 34638307581975) (lf 828743704423596040) (lf 34638307581975) (lf 34638307581975)) (lf 6510338081) (lf 3424597)) (node (node (lf 6346382602072256233604) (lf 1026930672914874440) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106115691421881) (lf 7231790286609372577804) (lf 106115691421881) (lf 106115691421881)) (lf 61030076604459) (lf 954848891969896476)) (node (node (lf 101165137297544) (lf 1103463281693196296) (lf 101165137297544) (lf 101165137297544)) (node (lf 110514274869385) (lf 972859988789952534) (lf 110514274869385) (lf 110514274869385)) (lf 17114800375) (lf 1035951068658057312)) (node (node (lf 1324114368224616482) (lf 134703462531104) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 9003002018649834406084) (lf 7305703377987562766374) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244303) (lf 136347495776296))) (node (node (node (lf 1597579) (lf 868442) (lf 1597579) (lf 1597579)) (node (lf 100617327796375) (lf 693629111553441800) (lf 100617327796375) (lf 100617327796375)) (lf 15369789635) (lf 3375461)) (node (node (lf 11879456909) (lf 116555346821204) (lf 11879456909) (lf 11879456909)) (node (lf 13624729795) (lf 101164465258508) (lf 13624729795) (lf 13624729795)) (lf 69826438324327) (lf 12214919222)) (node (node (lf 86322065875085) (lf 1103512759717183496) (lf 86322065875085) (lf 86322065875085)) (node (lf 614413) (lf 891797393312579610) (lf 614413) (lf 614413)) (lf 1007723) (lf 125354795368476)) (node (node (lf 163830185680930) (lf 101166210785318) (lf 163830185680930) (lf 163830185680930)) (node (lf 53332287348821) (lf 8781541983078813581350) (lf 53332287348821) (lf 53332287348821)) (lf 3244315) (lf 954857684774584364))) (node (node (node (lf 11074084997) (lf 17046683754) (lf 11074084997) (lf 11074084997)) (node (lf 12013887643) (lf 7231871349203642138632) (lf 12013887643) (lf 12013887643)) (lf 1892455) (lf 3342703)) (node (node (lf 14161240211) (lf 1144040757645852758) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182341) (lf 972878683977744396) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 100064618528822)) (node (node (lf 14966841503) (lf 1103464382010146836) (lf 14966841503) (lf 14966841503)) (node (lf 14966972619) (lf 118759604551712) (lf 14966972619) (lf 14966972619)) (lf 140204310388959) (lf 1144000075715657756)) (node (node (lf 103915728511117) (lf 134703329247300) (lf 103915728511117) (lf 103915728511117)) (node (lf 16711885013) (lf 909835988728627270) (lf 16711885013) (lf 16711885013)) (lf 3244331) (lf 105565330604086))) (node (node (node (lf 1188989886728839172) (lf 9150539929242110165056) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 174830805049398) (lf 7305793433487435923464) (lf 174830805049398) (lf 174830805049398)) (lf 15503777959) (lf 3219847)) (node (node (lf 1252047979033059346) (lf 1026943867457142880) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1035941177416278150) (lf 101165002129428) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 958565) (lf 116557292945492)) (node (node (lf 12013854883) (lf 1103489670912180246) (lf 12013854883) (lf 12013854883)) (node (lf 14295916739) (lf 7231916400593078714404) (lf 14295916739) (lf 14295916739)) (lf 3449251) (lf 1026930672914726952)) (node (node (lf 12953460909) (lf 1103512765085892696) (lf 12953460909) (lf 12953460909)) (node (lf 53332690034775) (lf 8191264204709729747014) (lf 53332690034775) (lf 53332690034775)) (lf 3457347) (lf 125357211287616)))) (node (node (node (node (lf 548899) (lf 136353669906516) (lf 548899) (lf 548899)) (node (lf 11437512784544503578662) (lf 7969660047360073564168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123709958095064) (lf 3490135)) (node (node (lf 774704907278172292) (lf 1008916274808094792) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115624304816) (lf 8191020978444014092300) (lf 106115624304816) (lf 106115624304816)) (lf 109412288176132714901618730) (lf 1105960)) (node (node (lf 118759605043336) (lf 1103472077786349576) (lf 118759605043336) (lf 118759605043336)) (node (lf 14564270277) (lf 7969741119849947774998) (lf 14564270277) (lf 14564270277)) (lf 17114783927) (lf 1144040758250029158)) (node (node (lf 126455045701766) (lf 1103473179177041956) (lf 126455045701766) (lf 126455045701766)) (node (lf 9003002018649834291348) (lf 891813892429758502) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178773) (lf 109962706092076))) (node (node (node (lf 7158066364012550996100) (lf 126458870415456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076626847213796245654) (lf 101164196823048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1035953273856082082) (lf 3506533)) (node (node (lf 1543675923) (lf 9150611997831264501844) (lf 1543675923) (lf 1543675923)) (node (lf 15235375299) (lf 7231862344203410636812) (lf 15235375299) (lf 15235375299)) (lf 1648386740300070990) (lf 1106006)) (node (node (lf 103914386137229) (lf 1103466580496564236) (lf 103914386137229) (lf 103914386137229)) (node (lf 1695823) (lf 747687700647411744) (lf 1695823) (lf 1695823)) (lf 2007261) (lf 8264961085922410414108)) (node (node (lf 94569476931722) (lf 1103490771497566246) (lf 94569476931722) (lf 94569476931722)) (node (lf 66526963769431) (lf 7969876242132420296752) (lf 66526963769431) (lf 66526963769431)) (lf 3244321) (lf 1026915279752052780))) (node (node (node (lf 13221601413) (lf 1116992771199811638) (lf 13221601413) (lf 13221601413)) (node (lf 103366039781530) (lf 8781397851398063046664) (lf 103366039781530) (lf 103366039781530)) (lf 13208400242012121219142) (lf 3424627)) (node (node (lf 1243008891726479364) (lf 1035951066443415642) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8412670170696942895236) (lf 7969885229540465754124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023669) (lf 105562176667712)) (node (node (lf 158336117121052) (lf 1103478675661520916) (lf 158336117121052) (lf 158336117121052)) (node (lf 16040845519) (lf 891820483057057824) (lf 16040845519) (lf 16040845519)) (lf 140204243271902) (lf 14227767336)) (node (node (lf 6936768500368374268044) (lf 134705074077790) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1117015867454554312) (lf 1071967774337515594) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178801) (lf 12214550582))) (node (node (node (lf 13490069641) (lf 1008911876761583680) (lf 13490069641) (lf 13490069641)) (node (lf 140200686117047) (lf 7969885227341442498568) (lf 140200686117047) (lf 140200686117047)) (lf 9076870067985174806694) (lf 3441021)) (node (node (lf 100615985488019) (lf 9371981940512506298464) (lf 100615985488019) (lf 100615985488019)) (node (lf 48933166964805) (lf 7231862348601457147924) (lf 48933166964805) (lf 48933166964805)) (lf 2007253) (lf 1117009264881107028)) (node (node (lf 1351717) (lf 1103512760656707606) (lf 1351717) (lf 1351717)) (node (lf 48933972254741) (lf 891813892295540772) (lf 48933972254741) (lf 48933972254741)) (lf 3178761) (lf 1026937269984591912)) (node (node (lf 1466419) (lf 5682227753418909384712) (lf 1466419) (lf 1466419)) (lf 12913288357932669026382) (lf 3293511) (lf 139650862661696)))) (node (node (node (node (lf 1204357) (lf 15301640278) (lf 1204357) (lf 1204357)) (node (lf 101717107957911) (lf 675614713043927048) (lf 101717107957911) (lf 101717107957911)) (lf 15101296856) (lf 3440987)) (node (node (lf 1302673) (lf 9150620998433449492552) (lf 1302673) (lf 1302673)) (node (lf 4765294659) (lf 6051225687487578062860) (lf 4765294659) (lf 4765294659)) (lf 7315742765) (lf 123154362794024)) (node (node (lf 10671595675) (lf 1103478674856214536) (lf 10671595675) (lf 10671595675)) (node (lf 972888033719779464) (lf 7305793441184017317910) (lf 972888033719779464) (lf 972888033719779464)) (lf 1693419988264583256) (lf 1116978477548240924)) (node (node (lf 26940786663461) (lf 1103486373316771876) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834326425623) (lf 1071957877524906022) (lf 47834326425623) (lf 47834326425623)) (lf 3162391) (lf 123156845821996))) (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (node (lf 136902151184567) (lf 6272631650169745866760) (lf 136902151184567) (lf 136902151184567)) (lf 107598678076771388835266596) (lf 3424615)) (node (node (lf 10134659219) (lf 125351037190230) (lf 10134659219) (lf 10134659219)) (node (lf 6778560579) (lf 7305658327697637818380) (lf 6778560579) (lf 6778560579)) (lf 139654017630414) (lf 15033491552)) (node (node (lf 990895282651873428) (lf 134702523580428) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 909391) (lf 792724797103849504) (lf 909391) (lf 909391)) (lf 1810621) (lf 85769021243420)) (node (node (lf 24741897609229) (lf 1103512761730449446) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865737) (lf 8191327243009885143088) (lf 66526426865737) (lf 66526426865737)) (lf 3162407) (lf 1144008871808548908))) (node (node (node (lf 7231862348606289805445) (lf 9371981917422762115126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1548445) (lf 7231916385199915925512) (lf 1548445) (lf 1548445)) (lf 16040911075) (lf 3375481)) (node (node (lf 14295474325) (lf 125351439925338) (lf 14295474325) (lf 14295474325)) (node (lf 56630687899719) (lf 6051225691885624573972) (lf 56630687899719) (lf 56630687899719)) (lf 2023651) (lf 1144019867529101376)) (node (node (lf 2885984291) (lf 1103492969312894996) (lf 2885984291) (lf 2885984291)) (node (lf 794697) (lf 999907975236206624) (lf 794697) (lf 794697)) (lf 1148553160883421374) (lf 15301640232)) (node (node (lf 8707709974640019669132) (lf 1103492972534120516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12765696389844703002650) (lf 7969885257028256448574) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244351) (lf 12214681654))) (node (node (node (lf 1400971) (lf 954873077937373256) (lf 1400971) (lf 1400971)) (node (lf 17114325151) (lf 5682263784414951669772) (lf 17114325151) (lf 17114325151)) (lf 1892553) (lf 3359103)) (node (node (lf 14563860629) (lf 9371981942711529554020) (lf 14563860629) (lf 14563860629)) (node (lf 48933166964745) (lf 7305658332095684329492) (lf 48933166964745) (lf 48933166964745)) (lf 8121147479) (lf 126452897726550)) (node (node (lf 125905692565637) (lf 1103475377529241626) (lf 125905692565637) (lf 125905692565637)) (node (lf 12544308434414017740820) (lf 7969876235535350530084) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293449) (lf 125351037157416)) (node (node (lf 12282388643) (lf 6493884492663606050824) (lf 12282388643) (lf 12282388643)) (lf 123160269275294) (lf 3490125) (lf 123158724870216)))) (node (node (node (node (lf 1335431) (lf 17046683734) (lf 1335431) (lf 1335431)) (node (lf 101717107859607) (lf 7231799291609604079624) (lf 101717107859607) (lf 101717107859607)) (lf 7181492323) (lf 3318163)) (node (node (lf 1695879) (lf 116554273046612) (lf 1695879) (lf 1695879)) (node (lf 13356277955) (lf 7305604284502109274124) (lf 13356277955) (lf 13356277955)) (lf 1941733) (lf 136348770959400)) (node (node (lf 18143888236565) (lf 1103490769484300296) (lf 18143888236565) (lf 18143888236565)) (node (lf 13826089098) (lf 738675003700281370) (lf 13826089098) (lf 13826089098)) (lf 16712130745) (lf 105563585773596)) (node (node (lf 1333091880732508196) (lf 1103500666968145956) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 103367511432038939215151174) (lf 8191237165519779430438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463) (lf 136350985551916))) (node (node (node (lf 2483200005) (lf 15435907174) (lf 2483200005) (lf 2483200005)) (node (lf 12819341483) (lf 7305649318299359805448) (lf 12819341483) (lf 12819341483)) (lf 15906676933) (lf 3441003)) (node (node (lf 10403111059) (lf 1144037459110920278) (lf 10403111059) (lf 10403111059)) (node (lf 6778691653) (lf 7969786150348663422988) (lf 6778691653) (lf 6778691653)) (lf 15973843120) (lf 16644104312)) (node (node (lf 12819095707) (lf 891789700288266252) (lf 12819095707) (lf 12819095707)) (node (lf 6375989319) (lf 972868784883023904) (lf 6375989319) (lf 6375989319)) (lf 14093884496544902529118) (lf 8486529180390187106332)) (node (node (lf 97318390292621) (lf 1103490772168654896) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709622493385) (lf 891820490707484740) (lf 123709622493385) (lf 123709622493385)) (lf 3457321) (lf 9150611975841031946284))) (node (node (node (lf 1630343) (lf 9150485886046581620800) (lf 1630343) (lf 1630343)) (node (lf 1564735) (lf 972878683709308936) (lf 1564735) (lf 1564735)) (lf 16040911047) (lf 3473785)) (node (node (lf 152835740327954) (lf 136347495776346) (lf 152835740327954) (lf 152835740327954)) (node (lf 12027736550504854519879) (lf 7305604288900155785236) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1859763) (lf 1035937874518523976)) (node (node (lf 11476967587) (lf 1103472078725873686) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 7969741127546529169444) (lf 6107603027) (lf 6107603027)) (lf 3227907) (lf 17046683688)) (node (node (lf 1369129474381414440) (lf 1103503967784779846) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101304989) (lf 8191246189211708604484) (lf 15101304989) (lf 15101304989)) (lf 3408193) (lf 116561118134336))) (node (node (node (lf 1206988891270258692) (lf 109957203279944) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35738356162593) (lf 6272559594774731063308) (lf 35738356162593) (lf 35738356162593)) (lf 16711983305) (lf 3473791)) (node (node (lf 12416360585) (lf 1144040757645885542) (lf 12416360585) (lf 12416360585)) (node (lf 5973286921) (lf 7969876226739257507860) (lf 5973286921) (lf 5973286921)) (lf 8523800631) (lf 139647037456470)) (node (node (lf 125355399856260) (lf 134701180551200) (lf 125355399856260) (lf 125355399856260)) (node (lf 117112149942421) (lf 8781541981979301953572) (lf 117112149942421) (lf 117112149942421)) (lf 3244301) (lf 123151745499176)) (node (node (lf 1499191) (lf 5682263782215928414216) (lf 1499191) (lf 1499191)) (lf 139652943691934) (lf 3260753) (lf 136352864600136))))) (node (node (node (node (node (lf 548869) (lf 125358553464916) (lf 548869) (lf 548869)) (node (lf 65425170161703) (lf 7010429355525432049672) (lf 65425170161703) (lf 65425170161703)) (lf 6510288929) (lf 3473749)) (node (node (lf 702640716170477700) (lf 109958277054536) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 106115691389105) (lf 7305577262904345001996) (lf 106115691389105) (lf 106115691389105)) (lf 109412288176133265261609034) (lf 85770967367708)) (node (node (lf 118757323341960) (lf 1103464381204840456) (lf 118757323341960) (lf 118757323341960)) (node (lf 14564270279) (lf 999881586956828694) (lf 14564270279) (lf 14564270279)) (lf 16712130791) (lf 1117015861950873696)) (node (node (lf 1324114369164140578) (lf 134703730999328) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 9003002018649834406036) (lf 7969786164642314584102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260687) (lf 139646433312808))) (node (node (node (lf 1335443) (lf 16643981402) (lf 1335443) (lf 1335443)) (node (lf 7010591510958326464662) (lf 738665108095631368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369789603) (lf 3391845)) (node (node (lf 11879456905) (lf 1117009263874228308) (lf 11879456905) (lf 11879456905)) (node (lf 14161600707) (lf 882782497342226444) (lf 14161600707) (lf 14161600707)) (lf 69826438291535) (lf 12886007872)) (node (node (lf 121506572230805) (lf 666609718516678668) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730061) (lf 972862187813208090) (lf 5033730061) (lf 5033730061)) (lf 1007707) (lf 10469851164)) (node (node (lf 1342130966025822242) (lf 134702523793446) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 48934106603593) (lf 8191327237512327004198) (lf 48934106603593) (lf 48934106603593)) (lf 3277083) (lf 954857685043019820))) (node (node (node (lf 13221568645) (lf 139654620758136) (lf 13221568645) (lf 13221568645)) (node (lf 104466222563498) (lf 7305658325498614562824) (lf 104466222563498) (lf 104466222563498)) (lf 61029808365639) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 136347495776342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026937276696404162) (lf 7305766414088694906892) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 811059) (lf 1008906381149601846)) (node (node (lf 999903581552459926) (lf 1103472078591655956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16040714443) (lf 891817184522125344) (lf 16040714443) (lf 16040714443)) (lf 140204310388927) (lf 12214255656)) (node (node (lf 130304007577741) (lf 134703463465030) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101272265) (lf 972886383511928902) (lf 15101272265) (lf 15101272265)) (lf 3309867) (lf 109963377180726))) (node (node (node (lf 1188989886728839172) (lf 105559156768832) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12953575607) (lf 7969876220142187741192) (lf 12953575607) (lf 12953575607)) (lf 131407143526599) (lf 3375485)) (node (node (lf 10671546515) (lf 9150612004428334268512) (lf 10671546515) (lf 10671546515)) (node (lf 1035941177349128326) (lf 882786895388737556) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 958549) (lf 1008922873824018516)) (node (node (lf 15235080355) (lf 1103490770423824406) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 7305703376888051138596) (lf 14295916691) (lf 14295916691)) (lf 3514795) (lf 1117002666804314152)) (node (node (lf 11879686289) (lf 1103512765488545886) (lf 11879686289) (lf 11879686289)) (node (lf 69825498701915) (lf 8191327255104513048646) (lf 69825498701915) (lf 69825498701915)) (lf 3162439) (lf 126456722931776)))) (node (node (node (node (lf 1161964990027153412) (lf 139652204838996) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11437512780695877238806) (lf 8191020976244990836744) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 123709958095064) (lf 3277145)) (node (node (lf 2211918) (lf 9150593976835685220424) (lf 2211918) (lf 2211918)) (node (lf 106115624272048) (lf 8781316788803793485836) (lf 106115624272048) (lf 106115624272048)) (lf 1941613) (lf 109960223064104)) (node (node (lf 1269787) (lf 1103473177297993736) (lf 1269787) (lf 1269787)) (node (lf 119310502109321) (lf 8191102048734865047574) (lf 119310502109321) (lf 119310502109321)) (lf 16577781943) (lf 1144050653854679160)) (node (node (lf 1035927981061849222) (lf 1103478676735262756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232775721031) (lf 909828290939273254) (lf 52232775721031) (lf 52232775721031)) (lf 3195157) (lf 116559775957036))) (node (node (node (lf 1089541) (lf 15033253984) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651826838) (lf 882780298318970888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 3539301)) (node (node (lf 1812111379) (lf 9150621005030519259220) (lf 1812111379) (lf 1812111379)) (node (lf 8338874188302428700867) (lf 7305649320498383061004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17114718439) (lf 1138774)) (node (node (lf 121506572181645) (lf 134699569905676) (lf 121506572181645) (lf 121506572181645)) (node (lf 647243) (lf 792723697592205344) (lf 647243) (lf 647243)) (lf 2007229) (lf 7379562406379015110684)) (node (node (lf 1417261) (lf 1103492970520854566) (lf 1417261) (lf 1417261)) (node (lf 66526426882121) (lf 7453376415266868084784) (lf 66526426882121) (lf 66526426882121)) (lf 3277089) (lf 1116987273641639980))) (node (node (node (lf 11074183301) (lf 8412724203990356328502) (lf 11074183301) (lf 11074183301)) (node (lf 104465551409306) (lf 6494019600652427411464) (lf 104465551409306) (lf 104465551409306)) (lf 13208400242012121219110) (lf 3473779)) (node (node (lf 10182981046450943836164) (lf 123152416637018) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1026937276495052932) (lf 8191327223218675843084) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007267) (lf 1035933476472012864)) (node (node (lf 158336117375009) (lf 134702523645972) (lf 158336117375009) (lf 158336117375009)) (node (lf 1071978770998051014) (lf 972885277557686304) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 140204243271870) (lf 704552)) (node (node (lf 8707709976289488486564) (lf 134706147819630) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909840411) (lf 999917876880851032) (lf 52232909840411) (lf 52232909840411)) (lf 3309873) (lf 123157516910646))) (node (node (node (lf 900799099506311300) (lf 9150593972437638709312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 140200686117023) (lf 8191246156226359771144) (lf 140200686117023) (lf 140200686117023)) (lf 1892581) (lf 3473789)) (node (node (lf 819742003734659206) (lf 1117015860944126048) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 40136939708425) (lf 7305649324896429572116) (lf 40136939708425) (lf 40136939708425)) (lf 2023543) (lf 9060434006)) (node (node (lf 55528357437477) (lf 134700509429786) (lf 55528357437477) (lf 55528357437477)) (node (lf 12544308436063486623812) (lf 972878685588357156) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3211529) (lf 1117009263874179112)) (node (node (lf 3691405347) (lf 630578716770140168) (lf 3691405347) (lf 3691405347)) (lf 140202833862863) (lf 3342663) (lf 116561655005256)))) (node (node (node (node (lf 1335429) (lf 15435874390) (lf 1335429) (lf 1335429)) (node (lf 105015777091751) (lf 6051207670890045292552) (lf 105015777091751) (lf 105015777091751)) (lf 1859683) (lf 3473755)) (node (node (lf 1695889) (lf 1117002666804592712) (lf 1695889) (lf 1695889)) (node (lf 5033730115) (lf 6125012663782550487052) (lf 5033730115) (lf 5033730115)) (lf 893029) (lf 126452897726504)) (node (node (lf 10537361555) (lf 134702523547656) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 7969885235038023893014) (lf 1663051) (lf 1663051)) (lf 206716307161204) (lf 94568469331996)) (node (node (lf 22542605918217) (lf 1103489671851704356) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232641372183) (lf 7969849215037097885734) (lf 52232641372183) (lf 52232641372183)) (lf 3211543) (lf 125355869110316))) (node (node (node (lf 4630585349) (lf 15301689444) (lf 4630585349) (lf 4630585349)) (node (lf 16711622839) (lf 6493992579054663139336) (lf 16711622839) (lf 16711622839)) (lf 13134604257418382180388) (lf 3457383)) (node (node (lf 10403094675) (lf 136347495645270) (lf 10403094675) (lf 10403094675)) (node (lf 5704851525) (lf 7969741114352389636108) (lf 5704851525) (lf 5704851525)) (lf 16040960177) (lf 15436144742)) (node (node (lf 990895282651873420) (lf 1103489670241091596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5302214727) (lf 101166210138144) (lf 5302214727) (lf 5302214727)) (lf 134156258083004) (lf 1116978477548650524)) (node (node (lf 26941055082509) (lf 1103490771766001706) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769417) (lf 882809992917844030) (lf 66526963769417) (lf 66526963769417)) (lf 3227943) (lf 8412724198492798189612))) (node (node (node (lf 1122439) (lf 9372062982216054931510) (lf 1122439) (lf 1122439)) (node (lf 12953559213) (lf 7305703361494888349704) (lf 12953559213) (lf 12953559213)) (lf 15504007367) (lf 3408249)) (node (node (lf 954848892909928580) (lf 1117018059967332442) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 56630687883331) (lf 6125012668180596998164) (lf 56630687883331) (lf 56630687883331)) (lf 2023635) (lf 109960223178824)) (node (node (lf 3422855203) (lf 1103500665894404116) (lf 3422855203) (lf 3422855203)) (node (lf 184724396556360) (lf 999917870841004064) (lf 184724396556360) (lf 184724396556360)) (lf 3162371) (lf 15435874344)) (node (node (lf 8707709976289488437388) (lf 1103500669115629636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12765696389844702937114) (lf 8191327250706466537534) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277119) (lf 136351656640566))) (node (node (node (lf 1663115) (lf 8265096218100487585864) (lf 1663115) (lf 1663115)) (node (lf 140200551833759) (lf 666609712812425228) (lf 140200551833759) (lf 140200551833759)) (lf 16711999689) (lf 3383707)) (node (node (lf 12416376969) (lf 1117018059967381604) (lf 12416376969) (lf 12416376969)) (node (lf 5973286981) (lf 7969741118750436147220) (lf 5973286981) (lf 5973286981)) (lf 8121147447) (lf 126453166162006)) (node (node (lf 94569074278532) (lf 134702523695130) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311307530437) (lf 7453376408669798318116) (lf 119311307530437) (lf 119311307530437)) (lf 3326217) (lf 7114244136)) (node (node (lf 12282388627) (lf 7231754255613330292744) (lf 12282388627) (lf 12282388627)) (lf 139653010940062) (lf 3178833) (lf 125357748158536)))) (node (node (node (node (lf 1597575) (lf 15033172058) (lf 1597575) (lf 1597575)) (node (lf 135802102669479) (lf 7305586267904576503816) (lf 135802102669479) (lf 135802102669479)) (lf 6913024035) (lf 3440993)) (node (node (lf 1695903) (lf 1008922871206690900) (lf 1695903) (lf 1695903)) (node (lf 13624713411) (lf 7969687071156861091852) (lf 13624713411) (lf 13624713411)) (lf 1941677) (lf 139647037456424)) (node (node (lf 18143888236557) (lf 1103492968507588616) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624688778) (lf 747682203089240090) (lf 13624688778) (lf 13624688778)) (lf 16711884985) (lf 109961632350236)) (node (node (lf 1333091880732508168) (lf 1103503965503078436) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 103367511432038939215151126) (lf 7453376409769309945894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231) (lf 139649520484396))) (node (node (node (lf 4630683653) (lf 136354877866086) (lf 4630683653) (lf 4630683653)) (node (lf 12819259563) (lf 7969732104954111623176) (lf 12819259563) (lf 12819259563)) (lf 15906676901) (lf 3457387)) (node (node (lf 12013723795) (lf 125351439925334) (lf 12013723795) (lf 12013723795)) (node (lf 117111478853827) (lf 882806691430170636) (lf 117111478853827) (lf 117111478853827)) (lf 974947) (lf 16644137080)) (node (node (lf 14966579355) (lf 1103492968776024076) (lf 14966579355) (lf 14966579355)) (node (lf 7449731143) (lf 891806189405683744) (lf 7449731143) (lf 7449731143)) (lf 14093884496544902529086) (lf 9150611967044938924060)) (node (node (lf 95119232770189) (lf 1103500667773452336) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930389) (lf 909834889216999492) (lf 136904298930389) (lf 136904298930389)) (lf 3522857) (lf 9371972904725949218860))) (node (node (node (lf 1122313) (lf 954868680159297600) (lf 1122313) (lf 1122313)) (node (lf 69823350956087) (lf 7231979435594699227144) (lf 69823350956087) (lf 69823350956087)) (lf 16040911015) (lf 3506553)) (node (node (lf 152837887811602) (lf 139646433312858) (lf 152837887811602) (lf 152837887811602)) (node (lf 927851487757353094) (lf 7969687075554907602964) (lf 927851487757353094) (lf 927851487757353094)) (lf 1728691) (lf 1117002667811340360)) (node (node (lf 12013838499) (lf 1103473178237517846) (lf 12013838499) (lf 12013838499)) (node (lf 6107619411) (lf 8191102056431446442020) (lf 6107619411) (lf 6107619411)) (lf 3285391) (lf 1116998268757737512)) (node (node (lf 167129056116776) (lf 1103500669518282826) (lf 167129056116776) (lf 167129056116776)) (node (lf 14832803997) (lf 8781541999571487998020) (lf 14832803997) (lf 14832803997)) (lf 3440961) (lf 12885606464))) (node (node (node (lf 95117487743109) (lf 1008916274136924232) (lf 95117487743109) (lf 95117487743109)) (node (lf 175926223028272) (lf 6493920523659648335884) (lf 175926223028272) (lf 175926223028272)) (lf 2040009) (lf 3506559)) (node (node (lf 14563844233) (lf 1144050653250650218) (lf 14563844233) (lf 14563844233)) (node (lf 12101460469257547055112) (lf 7969885233938512265236) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 7986798679) (lf 136348502523994)) (node (node (lf 125355869642884) (lf 134701583253536) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510599237829) (lf 8191327236412815376420) (lf 121510599237829) (lf 121510599237829)) (lf 3260685) (lf 136347495645224)) (node (node (lf 34638307680295) (lf 666607513789169672) (lf 34638307680295) (lf 34638307680295)) (lf 1843297) (lf 3342673) (lf 139651399532616))))) (node (node (node (node (node (lf 286739) (lf 126458065109076) (lf 286739) (lf 286739)) (node (lf 65424633159703) (lf 7231790284410349322248) (lf 65424633159703) (lf 65424633159703)) (lf 1585320401457315872) (lf 3490133)) (node (node (lf 774698310208405636) (lf 1117002666804461640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106115557171377) (lf 7453151215494289850380) (lf 106115557171377) (lf 106115557171377)) (lf 109412288176133265261609002) (lf 1008892087498440732)) (node (node (lf 118759605059732) (lf 1103466580228128776) (lf 118759605059732) (lf 118759605059732)) (node (lf 119310502125705) (lf 828753600967917590) (lf 119310502125705) (lf 119310502125705)) (lf 16712130743) (lf 1144037459715145824)) (node (node (lf 127005875298467) (lf 134704670638112) (lf 127005875298467) (lf 127005875298467)) (node (lf 9002984002601856041108) (lf 855785095410728998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455) (lf 100067101294636))) (node (node (node (lf 1597587) (lf 17046683738) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925158) (lf 747672307484590088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007363) (lf 3424613)) (node (node (lf 96766755176584) (lf 8412724220483030745172) (lf 96766755176584) (lf 96766755176584)) (node (lf 15235342531) (lf 891789696731185164) (lf 15235342531) (lf 15235342531)) (lf 1648378493627318350) (lf 13422878792)) (node (node (lf 103914386186381) (lf 1103463281961631756) (lf 103914386186381) (lf 103914386186381)) (node (lf 565261) (lf 828753601236353050) (lf 565261) (lf 565261)) (lf 208915397509228) (lf 136349911810076)) (node (node (lf 163834346430498) (lf 101166210834470) (lf 163834346430498) (lf 163834346430498)) (node (lf 66526426882133) (lf 972878686393663536) (lf 66526426882133) (lf 66526426882133)) (lf 3178785) (lf 954857686116761644))) (node (node (node (lf 10000375941) (lf 8486457137089800208438) (lf 10000375941) (lf 10000375941)) (node (lf 104466222563482) (lf 7969741112153366380552) (lf 104466222563482) (lf 104466222563482)) (lf 56631493189671) (lf 3359091)) (node (node (lf 1220629) (lf 1144050653250650198) (lf 1220629) (lf 1220629)) (node (lf 954873085387358340) (lf 7305793435686459179020) (lf 954873085387358340) (lf 954873085387358340)) (lf 679987) (lf 1144014369970962486)) (node (node (lf 53330676293661) (lf 1103473178103300116) (lf 53330676293661) (lf 53330676293661)) (node (lf 14966972615) (lf 972881979022753824) (lf 14966972615) (lf 14966972615)) (lf 140204310257855) (lf 12885426216)) (node (node (lf 103915460010125) (lf 134703731900490) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950553) (lf 999907981276201030) (lf 16711950553) (lf 16711950553)) (lf 3326251) (lf 116560447045686))) (node (node (node (lf 145140367032329) (lf 105560230510656) (lf 145140367032329) (lf 145140367032329)) (node (lf 12953575583) (lf 8191237149027105013768) (lf 12953575583) (lf 12953575583)) (lf 135805726941383) (lf 3391869)) (node (node (lf 12282159251) (lf 9371972933313251541088) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 891794094777696276) (lf 1646665) (lf 1646665)) (lf 2040053) (lf 1026937272333533268)) (node (node (lf 12013887651) (lf 1103500666028621846) (lf 12013887651) (lf 12013887651)) (node (lf 116562394103954) (lf 7969786163542802956324) (lf 116562394103954) (lf 116562394103954)) (lf 3547567) (lf 116554004594728)) (node (node (lf 12953460881) (lf 5460866824533992112136) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701911) (lf 8191327257303536304202) (lf 69825498701911) (lf 69825498701911)) (lf 3227975) (lf 12885770304)))) (node (node (node (node (lf 1106053) (lf 737366) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503480342) (lf 8781316786604770230280) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101313244) (lf 3359067)) (node (node (lf 1187979) (lf 1026930673317609544) (lf 1187979) (lf 1187979)) (node (lf 106115490054320) (lf 7305586270103599759372) (lf 106115490054320) (lf 106115490054320)) (lf 7315742821) (lf 116557292929064)) (node (node (lf 155033018785810) (lf 747672313188892680) (lf 155033018785810) (lf 155033018785810)) (node (lf 13490495625) (lf 7305703369191469744150) (lf 13490495625) (lf 13490495625)) (lf 1144050661371723958) (lf 10469310492)) (node (node (lf 126456052375686) (lf 134702523777060) (lf 126456052375686) (lf 126456052375686)) (node (lf 52232775720983) (lf 972878685722574886) (lf 52232775720983) (lf 52232775720983)) (lf 3227925) (lf 11543429164))) (node (node (node (lf 872488965) (lf 136354475212896) (lf 872488965) (lf 872488965)) (node (lf 9076653868811560468630) (lf 891787497707929608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13134604257418382426180) (lf 3359079)) (node (node (lf 1812127763) (lf 1117009263874359380) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 7453223273088327909388) (lf 1613893) (lf 1613893)) (lf 17114718415) (lf 1106010)) (node (node (lf 846763051944411276) (lf 1103472078054785036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 647239) (lf 882795691481792544) (lf 647239) (lf 647239)) (lf 1941725) (lf 9150539909450900865052)) (node (node (lf 26941055131685) (lf 1103500667102363686) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332425) (lf 7969885249331675054128) (lf 53332287332425) (lf 53332287332425)) (lf 3326241) (lf 1026915279752085548))) (node (node (node (lf 13221666949) (lf 9150593966940080570422) (lf 13221666949) (lf 13221666949)) (node (lf 1581245) (lf 7305676339897124077576) (lf 1581245) (lf 1581245)) (lf 13208400238163494748198) (lf 3506547)) (node (node (lf 10537312403) (lf 1117015860944044122) (lf 10537312403) (lf 10537312403)) (node (lf 1026937276696404100) (lf 6051207677487115059220) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2007251) (lf 105562176831552)) (node (node (lf 1335331) (lf 1103489670777962516) (lf 1335331) (lf 1335331)) (node (lf 647241) (lf 999906875724562464) (lf 647241) (lf 647241)) (lf 140204243140798) (lf 737320)) (node (node (lf 8707655931444491223180) (lf 1103500668712976446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 50033349713947) (lf 7305793463174249873470) (lf 50033349713947) (lf 50033349713947)) (lf 3359031) (lf 125356540198966))) (node (node (node (lf 1155211) (lf 1035933474525855808) (lf 1155211) (lf 1155211)) (node (lf 12819292319) (lf 8191327221019652587528) (lf 12819292319) (lf 12819292319)) (lf 16711999717) (lf 3506557)) (node (node (lf 10134659209) (lf 1144037459111002208) (lf 10134659209) (lf 10134659209)) (node (lf 5973286983) (lf 7969732111551181389844) (lf 5973286983) (lf 5973286983)) (lf 8523817079) (lf 123154362794070)) (node (node (lf 88255274378863047984037892) (lf 1103472078994309146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12544308436063486623764) (lf 7305766427282834440228) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227913) (lf 1144030862041055272)) (node (node (lf 3691405331) (lf 6051162634893771505672) (lf 3691405331) (lf 3691405331)) (lf 140202833862815) (lf 3490121) (lf 13422477384)))) (node (node (node (node (lf 1597573) (lf 868438) (lf 1597573) (lf 1597573)) (node (lf 105015777091735) (lf 6124994647185017716744) (lf 105015777091735) (lf 105015777091735)) (lf 6913040483) (lf 3490139)) (node (node (lf 1302667) (lf 1144024264971468872) (lf 1302667) (lf 1302667)) (node (lf 5033746499) (lf 828747003226963980) (lf 5033746499) (lf 5033746499)) (lf 7315693613) (lf 126453166161960)) (node (node (lf 711654513434574986) (lf 1103486371437723656) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7181393995) (lf 8191246163922941165590) (lf 7181393995) (lf 7181393995)) (lf 1693419988264583256) (lf 774704903854850076)) (node (node (lf 26940786663433) (lf 1103490771363348516) (lf 26940786663433) (lf 26940786663433)) (node (lf 65427317907479) (lf 7305793449980110340134) (lf 65427317907479) (lf 65427317907479)) (lf 3227927) (lf 126455380754476))) (node (node (node (lf 1409392645) (lf 136354743648356) (lf 1409392645) (lf 1409392645)) (node (lf 16711688377) (lf 828752500516749320) (lf 16711688377) (lf 16711688377)) (lf 15369789637) (lf 3359083)) (node (node (lf 12013707411) (lf 1026943867054456918) (lf 12013707411) (lf 12013707411)) (node (lf 6778593349) (lf 7305676342096147333132) (lf 6778593349) (lf 6778593349)) (lf 1958065) (lf 1106026)) (node (node (lf 990895282651824268) (lf 891789699885613068) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6375989323) (lf 882796790993436704) (lf 6375989323) (lf 6375989323)) (lf 2089087) (lf 8486511165991677591580)) (node (node (lf 11068532859376786243596) (lf 1103500667370799146) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12691792317210438565960) (lf 972881985465417790) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260711) (lf 1008900881645305900))) (node (node (node (lf 1237127) (lf 7822320312737077985344) (lf 1237127) (lf 1237127)) (node (lf 12953559197) (lf 882806691161735176) (lf 12953559197) (lf 12953559197)) (lf 15504007335) (lf 3424633)) (node (node (lf 1237015) (lf 1144039658134208602) (lf 1237015) (lf 1237015)) (node (lf 12027664488512367419458) (lf 828747003763834900) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 2023603) (lf 1008916276754251848)) (node (node (lf 2886000675) (lf 1103512760522489876) (lf 2886000675) (lf 2886000675)) (node (lf 1728595) (lf 828753601907441700) (lf 1728595) (lf 1728595)) (lf 3187075) (lf 868392)) (node (node (lf 1450033) (lf 1103512763743715396) (lf 1450033) (lf 1450033)) (node (lf 12765696388194831515674) (lf 7453376426261984362564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309887) (lf 139650191573046))) (node (node (node (lf 1155085) (lf 8412670170690432434248) (lf 1155085) (lf 1155085)) (node (lf 1144019871287656606) (lf 6051198665889813790732) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 2040037) (lf 3408255)) (node (node (lf 14563860617) (lf 1144039658134257764) (lf 14563860617) (lf 14563860617)) (node (lf 4899512329) (lf 7969786154746709934100) (lf 4899512329) (lf 4899512329)) (lf 8523800679) (lf 136348502523990)) (node (node (lf 125355869642914) (lf 1103489671180615706) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311307530389) (lf 7969885242734605287460) (lf 119311307530389) (lf 119311307530389)) (lf 3178765) (lf 136347495612456)) (node (node (lf 1466531) (lf 7305541231908302716936) (lf 1466531) (lf 1466531)) (lf 1144037465621381278) (lf 3211601) (lf 126457259802696)))) (node (node (node (node (lf 1204363) (lf 15301640282) (lf 1204363) (lf 1204363)) (node (lf 135802102669463) (lf 7969669054559328321544) (lf 135802102669463) (lf 135802102669463)) (lf 7181459523) (lf 3490145)) (node (node (lf 927828394321723526) (lf 1117009263874195540) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 14161584323) (lf 738667307118886924) (lf 14161584323) (lf 14161584323)) (lf 15906676909) (lf 1008900883591462956)) (node (node (lf 15944730714125) (lf 1103500665089097736) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263322349706) (lf 101165404782618) (lf 113263322349706) (lf 113263322349706)) (lf 1121531563521802424) (lf 10469687324)) (node (node (lf 1333091880732491784) (lf 1103512761596231716) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 103367511432038939215052822) (lf 7969885243834116915238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162395) (lf 7822239236948668891180))) (node (node (node (lf 9463472261) (lf 139653412798566) (lf 9463472261) (lf 9463472261)) (node (lf 12819259547) (lf 828753600028393480) (lf 12819259547) (lf 12819259547)) (lf 15369543845) (lf 3285391)) (node (node (lf 14161207443) (lf 1117018059967332438) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182403) (lf 891813890684928012) (lf 125908377182403) (lf 125908377182403)) (lf 974931) (lf 17046757502)) (node (node (lf 12819095703) (lf 1103500665357533196) (lf 12819095703) (lf 12819095703)) (node (lf 7449862223) (lf 891809487940616224) (lf 7449862223) (lf 7449862223)) (lf 14093884496544902398014) (lf 9371972895929856196636)) (node (node (lf 103915728511141) (lf 1103503966308384816) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101272277) (lf 972885284000301124) (lf 15101272277) (lf 15101272277)) (lf 3162411) (lf 1116987273641803820))) (node (node (node (lf 145138219294724) (lf 8265096213702441074752) (lf 145138219294724) (lf 145138219294724)) (node (lf 174826644299830) (lf 7305766411889671651336) (lf 174826644299830) (lf 174826644299830)) (lf 16577781959) (lf 3539321)) (node (node (lf 1252047979033059346) (lf 1144050653250650202) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 8486430125394151096454) (lf 738671705165398036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1108019663920054450) (lf 1117002668079775816)) (node (node (lf 15235063971) (lf 1103475377260806166) (lf 15235063971) (lf 15235063971)) (node (lf 5839151171) (lf 7231889378995314442276) (lf 5839151171) (lf 5839151171)) (lf 3318163) (lf 954873077803057192)) (node (node (lf 167130062790700) (lf 1103512764146368586) (lf 167130062790700) (lf 167130062790700)) (node (lf 123160135106716) (lf 8191327254005001420868) (lf 123160135106716) (lf 123160135106716)) (lf 3522881) (lf 12885639232))) (node (node (node (lf 95118293082253) (lf 1035937872303800392) (lf 95118293082253) (lf 95118293082253)) (node (lf 175926223028256) (lf 828743704692031500) (lf 175926223028256) (lf 175926223028256)) (lf 136354878750920) (lf 3539327)) (node (node (lf 14564139157) (lf 1103458883646619656) (lf 14564139157) (lf 14564139157)) (node (lf 119310502125765) (lf 747680004065984534) (lf 119310502125765) (lf 119310502125765)) (lf 7986798647) (lf 139647037456474)) (node (node (lf 56628540153895) (lf 16443179040) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307415701) (lf 828755801064947750) (lf 119311307415701) (lf 119311307415701)) (lf 3162383) (lf 1026943867054456872)) (node (node (lf 34638307680279) (lf 6051198663690790535176) (lf 34638307680279) (lf 34638307680279)) (lf 6510338137) (lf 3375445) (lf 14227783764))))))
set_option maxRecDepth 524288 in
private def p22983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d418e418d80b206320c5c0590315063e02c818e835701cc0d5438589d60e1216fc05b05bd03b602b80ec810701bc041408980de0222220c4e908810e2e275838a870f13ac1c3438389d60e0a1c4c4eb071101b602a806c8a3f139c28f40c380e2030a08bc071022d0b8602d82e085c7016c1714c0985463022600c0431801064602c81909a3316ac0a44d1788460ab2660ccc100bd172632285c8826309540e6412f826214cc09741db84f6076a641c203197931fe21f82c885cb016c17245d38b2e174a2ebc61b0bad1ea61f387a88b3f19842cf457f84f631fa046c08d080a320c2bf4d158156036a689c0270599344623e82389a1f0564678c05919e134360ac817a9a17039c0624d09812602541fd4d078b82069a5fbc055008601b21e7c3cf17ed0236196808c9a0b05f40c24d03878a104a680c01b002a33fe184806c99fb0d745fd4cfb869a027a2c8c63f0b2133e62b586610afe0cbc0464cf7835a077267ac19718d533ce0cb85b899c70cd46714cf188ba062a677c2030ab933b610180da99d717942b54ce38abe338a674c073013d339e0f2809e9927023464980dc863f01d418f472d84f61cb22dcc2030b7133961a583fa99bb337418f4587811a161c30d8641095531ee0468195006631ea671c32d052e338617882d88b07160c0464cdf82ae061266ec01d013d0c6e03a83450635160e2c1856f00c5336e002806099b311b40bd45898b1202321fac40307e9335e2b785f899ab00cc0cc805e99a7055c6684c7b98f615fa0f0c27b03c133460be81828c9319a432484c8999f0ff41aa4ccd832a00cc02f4ccb83c60a2a64bc1970b7131d6054855c8b0b161404645618ac201ea2eac40306a916e62ea861b0b720604003800318e917562b9859b192d172e31f85d483c302342bf86610b960782664c1ad03d1171630d85c4998f056c0e845ed8bb217b22b0c5610119331602481bd02b605d22c0c58101190fd6046835507ea15fa661c0a303d1330665281488b4b05642d24cbf80f601842b7857a997b02bc06d4cbb86ba0f8c1e94c6780b2319a656c4e1195932e60a480db196f165c2d54cb583c605d2659c0a3038207a2658c515195f149c32a86690ccd16ee32285ba8acb15943034cad89de1452308c6690c21195e32c86569957161c0464ca984620a22642c60b0c4219f2300c6690c0114fe27c83e70a7d19ce33a867318a517060468c850b8116fe33085be994f055c22481848b6b19442da4ca58b5615be328856e9943065c6504ca380ea0c6a043c06f010d3286018805e8af3198c2bc4c6b98d607725fbc4c90a4e2fdc3234c9f8afe02322b4c5690a7d3246270856918a516ce33185c08ac315fc33085768abf17b404685610b11155e2d985b90aae157c2b585eb192132762c1808c9923324403145e78ca2179a64dc15703053266057855c992f017c00080da992b324c046455d8aba02322cbc6510b2d324e2cb86510b0515762ae858483bf02342c381df0b9b157c2e64c91800a0b622c9c6610b25323e01f847300d932360198c8b80be31a60468c690ad5038e1ca80e28b4b016410a81888b3318fc2d2455d8aba166406d408580de0212638cc710b65322633085b2990f08c414745a18cc616822f2c6610bc9321633185809907155c640c5a7029531fe0a4808d18d2169a63ec09303d131ee2ab8c798ad6017a63bc1810b6f166431f85b698eb036c02f8c738b2631c6330856a8b1b198c2c64c0780ea301a637c55f0b7131b633b86398cd218e20bec5b9011a157c2c3417782ee00540be4c6b811a172c634c6610afd319e0ac818898cb01640ac818a98c713bc29e8bed97da144a630c05b05360b8262fc017005205d262ec4f718b714f42b4c6730ad21996332852697df13bc5f745d1895a15322b3c5670ba131660b1816509bd2c2e0bf8b0a98af140c1e184e7046e147a2b2c5650cb93156278851298a713bc620461d8c3a158e2b186570a25314632b85630bba09f2627c4fd05a60e6a626c5071897139c11a851e8467141c27382330a3d31260af802a988f056c0248178988b13ec29f45cf8cea173a621c0d302653106290853e987f05fc105464b8c961322301c6590c0530f6281854c98770a1425d852f0a3a104a2ffc5ff0c1f19d43074c398c1e19d43294c37873617fc304c6750c1130d6123824903ee06aa619cc2f09bd30c60f3809e985f0094013842a985b05a40d54c2b84ae14d2614c4fb04ba082a613c4e5074a0d641b64c258026009c1634c2382ba056c1254c218496307e039815b035530761348246983701d41a082a3063d3066128824a982f024c04a83f2982b0d1c0a083f285bb016c16e4c13800a000419782ef07220b5c06e8c118bd2303e31f859888ab115422f84de981b05041f8850b01d910d627184351817149c31386590cd5057e0ae815f09bd302602d834105b9301e1a1831e980b0d2c04f40b981720d9a601c4e70a06147a600c055014a01b25ffc055061e01b21fac6610be90fc61fa809d07e12ff6293827d0cce19a42ed4bfb8a4a0c5c24883d117f3149c3078bf78cea19925fac4e10a2a10c45f9c6550c4b19a43124bf18a4a0c5c1eb4bef8a2a14f45f6c65317d719d433940c38186045a28bc4e109ea145a1b2c36306ca00aa0c8c16103212fa629283e306ba0f42289c4e10a25) (ReplayFast.packedGroup 6 0x390e02c805704e207c41174e41832e06545b04e3f82fe1b6a71ec00f003605ea71dc47702f5089602c805704d608926f3c52d1bcd38e62b885e905e2336c16b45578aae060a71bc1ab03e238d612882469c670a4c17582d69c6305440c14e2f86920b7a716c46318c938ae14e831e9c53142c2a64e27879a0442712c091011e0a74027802a9c4702840364e218906387e6f984a69c3b193431e84849c3718f430a4db3849e36ca70cc05700aa0412567caed15de0e445674e1780b2062c010809e9c2b1954312842e9c27093c29a4e11895a14242a54e09892a3822707c2b91c1b10642174e0b87b6103a704c2b7085d381e2428c6d0a75350e298852f026a350c0994e0587ca0f42689c0131a2506de24b816d03b206da13fc25d04fd380e1e1851e9c030c845c44dff8c120e722e8c5090ba137f60bf85e29bf70f1c28f4d7989e635e2264c4c91bf3181c1b64ae385760db256bcae315ae047453f4df780de0044039802102f6074a6fac06f00e607440e5849f1bbd379612a806f00e6078c6f24df38c3632aa6f8cadf023a29da6f7c31707a137b61ad836e9bd70c5c2444de9802200840ba445388a6137a6f3cd6103a5379624e81d09bc71934314842e9bc3074c6efc011004205ea6bbcd77090d37761f28bfa9bb70f941e94d9b9b360db2554c11f15511dae0b0818a8ebf1dac15b875e98bb148424984a318b9059e0b3816909bd37660578c92969f37641ff8405169d37665ef84031699375e05181bb010d375627b853c9ba70bdc5df4dd186920b8a339c6730ca5373e5f985149b9b106421946d985760ad436c4d5d86460c8454144c1995e145a107cd5d05ad082610484c1041d372e05580af14e537260d88dc782ae068a6e2c0511b8710fc0bd4dc180a200aa213c4271b7f143426f4dbd812a062c00a806c9b7704e405d80ec9b430d046d04c95992a03826dcc4871b6f096c0d082449b6b12f429d4db384ca07c41224db184b60a226d7c17f170d36b620b84309b570d641d1836e9b5318bc3114da786b20e8c29f836f0c0619e26d2c3d90a69368e1ec83829b430a8c16f4d9f8c4e18ea6cec49b0a690b3e12c849d0a690b161628017059d366e30386669b331804312842f09860db2160c2c10715365e15a860306d936563268d938c7a12226c8c6130cae14526c7c3a10815363612d82469b170f941ea4d898c0e361e32e85129b0b13bc2894d838caa144a6c0c2510a6935fe1df840a9afb0e846bdc0d3070935e61d38d729aef18f43264d7583c612ea6b9ccaf0a2535c665d85638ac6184a6b7c419091135b61ad83d69ad7004c0ba4d6985360bfc16e45e3889a18d42f14d67809602126b2c04d02f533ae16c8ceb00c515de01b8d631a2a164c2bb4d63824201ea6b0c4e902f5357e01a82ed05b2357667580609ab70f142084d3180f634c40a54d59814a2ffe0228bfe9aaf055c650856b0b7e069a6aac31100d9354e025808697c712d429a446786620cbc5f1446588ca119c26f4d51838614d2641c3dd0a690a9e15382a509bd31de1018c771905353e14f82c69a9b12bc2a54d4b82a233346388180850f0a1c29a4d4985f601846a3c5750bfa0d526a2c4b90a69350e02380869903164c6404d3b84ee094c69d4d41801e021269fc047010934e605180491a7134f613b8d3b83e2092a69cc1c1010d30160a18c049a6f0a4c16b4d35816603b2699c401029534c62bc85a89a5f0d1c17242998532178a696c34705c534ae652814a9a530a6c693c34705b934962f883289a470c0416e41c988b60b920e3c1c9038e14d2690c5490965347e14d82dc9a3b0a6c1634cff80520b22670c4e70a6932de200838f029632dc06e4c9f8bc23202648c29b05c9323e00d817498c7012404241cf807e02120e5c1cf0a62072a622c54904ed3036605843297df10fc16546758c1e0f422cfc0af0aee167c08746718b1e032a337c02f00f615ec2b7805e8cdb0a6c165466b880a052a150c5270bbe09fa14fc2a1053e137a334cc73197908b602481c9010d089611284d7045915a629085688bab0cc42ea46638a423242330c52117dd196602a8c8e8ca3016c67f464f865e3382325c04d02e919162908c628c871484622464180ae3032245c523091512262918488890f148c24344858a4612121eac52507a90f4629283d08867138c219437189ca0dc21b9c4e506e50dbe272836e8a2b138428a453b8a4214ea1ebc52507ad0f4e29283d28a33138428c436d89ca0db229ec5210a7915062908540885f138c217443189c610c231fc6590c9518ce32c86328c4f196431346218cd2193a006c6510019163e328858e8bc3198464f45558cc215522efc5e10bbd16f62f085bc8c3f188430f46178c42185a305c6210c15181e31086068be718842f945ef8c4217ba14cc645053118f6322863c8c6b191431a45f18c8a17c2314c6450c51156e33a855a8c6f19d431b462f8cea18ba2ecc5d90c8517f62ec85fc8c37186c32046198c7e1862306c63f0c1916b631f85ac8ab3198c2ac45b18cc616c2293c6710a4d199e33785268c9f199c293464d8cda149a323c66b0a4d132632784c88bc71934264455b8c8e132214cc5e3053100362ad800c8ab3156400645558aaa003268dc3dd188532ee2928cba8a7f148429f4c2d80e630b2045c06f0115062602c8188863b)) (q (ReplayFast.packedGroup 6 0xefc1e386830d0a1a241ac84f30736182c6c341bf949e06fc14180c700b6070c0978a9b038f0d4c34341c38a6614b429881dd038e0d4c34986d9050e070a0dfc1dd00b60164093870115660d4c0df8901157106fe02c805b156614cc296853101220a1c34981e9032a06fc5564a4f850628b60638e4a8e030a0c09081dd00620d4c0488d310d0e27f40d682570dd307a434786d8824f0244007812704a2020a0e1c09103851b66721805b16b21b160ca8b648d1f003c64742fd81220a1c0f441dd80aa016c02b8a1d05060bf451780ab01ba165c2d583530296046409089f700aa016c02b8a1d015603742cd85cd0122003c04181ad0d1e0774527468f80aa016c02b8a1d015603742ca85b300b2371c52241dd8122003c04181ad00b2016c02a8a450d1e06ec51d8a5503260772347c091001e06f404145ef82ae15621cbc53704ed0bf602a805b05ce0bf41cb8a6b05ea298c209801d001e0f64163439785060bf41df8396838f003c00d81c702e90e5e02a805b00ae28740558059148a0b9c00e800f058e298c36c846d069e0ad4374868f02fe157217ec05500b6296402b8a1d145a29ac28e805500b60a0c02b8a1d145a28bc2f7840306620e5c0558059148a1c1417e82b70e0211b43628af983f615722f7c05b00aa026c04c83f314d90bf628985ef05f928b61c783a9075a0d4438249f980b601544faca2d05d228ba1b8c2e913e90a0e4fc828300b601541b88a59148f0ba452b437186e20a0c07f8a4695db015c02a82e914351b6617386d893ff14cc20749fd9a56017a4fcc2f705e20a0c1b8805b177603fc57c428386e20b9c00e800f058e0dfc576828300ae01541df82f113f227fc4fe4af381220a1c6a881e895db0a0c72a805b00aa2824198805915e60b9c00e800f059210fc63d8aec9cab395407f83709cb3094c08b4e5585ce007400782c706e20dfc7254d65803a003c1be82c694070b4c5cf4a0189e6144a384c2b50dcf15941b6437185060f8402d801b06e2104450186e714020bec5a882f708061c245ec4a0387c2104417782f1140510361f0840c86e3016c1b882f105f62bf21b8c05b00aa0dc45044a1f85ee2742501c05700aa28c450f89ff88060e5437746e780b6015c02a8a2f14d6101450e838f0ddd0a0e6b282f10506280c3738d6505f6016c17382f713fe2f626a5c1951a95390e0eb819716b135963738a0305060b9c02d80551aca29ac17a89ff14c5359602a82e705de0ba44ff8a64941f19cc65649ff882600740078381058d1b9e1418a03141e27fc07f83bf05d2015452b82e714151b6636c82b70dcd27fe50789ff050534162858e42941f280c14182e700b603fc1df8a0b0dad28361788b4a9417007400782c6940b34ac6664a0386a61aca34fc2590d3d27fe02d805501fe2962384cd650e1227fa500c05b00b239545cf49ff85f62dda141c35305ce016c02c8055003a003c1418af31412291c4ff82c9087e1c2457649ff8506016c02a8a0905f62bf452382e70de524060cb86928e130654349428385e20a0a379c01d001e10ee1df82c686e30bbc505428380aa01645008a0d00ae27e44818a0305ce016c00e800f020a0e8472c8409078e0efc523832f05d20b2c5f7843b086e27fc29a81510de6283c224837108d614242868283140a080c68246f380aa015c0828a47077e0b9c00e800f05960ba419783c7074227e437982d308da0dc2379c4a100aa0164500805713f2240437b89fb140a19842a486fa86e31c2437486f307260e646c483709cb30154506809b01320fca726c419091e10c22f7c5ef0cb938f634481470da1367620b842e9acb10fc6b24bef803a003c5f74d41887e38f2591c0911a812a6e54d8b23023e2a9a54dc12102362a6a511c4e91b39070e0e181e893f7080c64a49ed81aa040a141c099050609da4f5c9eb13fa279c08e89fa93d727ac4f6811f144527ae090811b13d50d461a88e3f8a3a357e71f83c305ce016c02a801d001e357c7268a589abf0b9c02a801d001e0bc41748d5e9caf0b9c28e805b00aa007400783c30dde11c423b870305960b4c675c6d714b1002e005800319d5394e12a81e3051d393617882f708ee0b2c5dd4e4b80ae01540814d5f9abe295a523c05b148e313617882f715f1291e02d8055140f28241748a068daf0bc417b8bba88770074007843b05951a560bd8691893e14d21a8c6d700b601546268e4b046a291c348847706a211f434a8a6a86a31a4c02d8059001e006c0bd8e4d08fa1a341a882f118f62e7a728c35906d9393602d8b7705e23932523c05b00b2003c00d8e3f148e0bc45cf8477032a05ec5bb4a4780b2015452384711ca138fe23e86a6989b1b5c02d805900aa003c00d8a6f174a2f941788e4d032a38ec5be46d79ca6313423e86d700b6015400e800f08ee38fc17782fb05ea0b245314d5f88ee0b2a5c1c2931abd1b5e23e86d696b3016c02c8055148a2bfe5ac819917051b5e72a805b00b21b5c2028b3900b2015c36a839115fd395602d805900aa0bbc17d8a449ca71a4c72683a90d213946351817f0d69393e12d822e8d2b11c434682d30d2938fe36084711c7d1b16362870302fe1a4a726c47d0d19288602d805700aa29bc510839114d9392e04d80990a3e140c1fc4e4984ba190c13e867f8bbe19fa723c3dd058d3916134824f0515) (q (ReplayFast.packedGroup 6 0x226e1f283e71135311620d8ab890e70eac1da887298730d6c7024c1d86b638142778d9097df140c6a645ff86b635b42ff836c964b1064592842e96b32d646a64bed84b6283a5b7c4e50ea6207c41c88330f9e0d6c20d84f7094637f2437cdd314b52186435886110e221a44378ab31ada30e462a4b65802e05ea5acc4cb0a692d1620c8d930c292cf61a284ba8aaf155c0844b259b3e1222339c6730a252c8e169844a8917106c251848a961f056c2204b0989e6206a57fc2b9184d2bce303865d18a92bb627084e510152b16310865519592ae62918d94956f00343534ab3875e0ec444a4aad900a2024554c4e315392a9e281854e941702d406a498994160ffc2028988953b148c24784191b292a3e2908a4f89de35ca50cccaf0a31285e41b848f108128561d883a31031284e6c28a118a2e1f5a505c987080627824fec239139127e61d783b10ff527a629085231085260e1d58d72927714a46f345bf891e16fa49bc48f1c1d1c0e01b8d628e0300bc65f466189c21982338c1630ce115ee028857a8de7123c6e646ef84ba190a374c1431889196605086588ca302943284457849e3072141c45705051b9601f8e228dc704f406146d98892002a362c3471ad10e2606983888d3f07c411346938ac62fa2347c16d092e36b2343c025002605ea338c2110319182e0ac818c8bdf137411545d798e601822abcd350215076e0d781da8017002c2ab43f78696050c2a483f68b87013406a45bf857637320eec1dd15522c922dbc50d05c1168e12581b91841164617d840506a916362db80e0839f02840e7457b837210fc0ad817885a313bc168443b84ee093c125441f88b638ba1cbc16103550dc657f81970d890d7e6408cbc85fb1c3c38a816d0e450b3e1ed82ce85db04fc13b428389a6133426c825f98b2062a041c04b0105071e24a842e838b13c420b8e150a29060e0c186e507561b8a0c1c3b1074e1bba093c449030500360e2800d05e2015412f8057120a049c1b8800d05ce0d7c6b283531a8a286402a805700b2285c173801d001e0b2421f8a1503261a4a093c25f001a049c15782ed15d9049e1b8805700aa097c00682f11426286c02a825f00ae293c14183531a82285417e8a19038e27a409380cd1422096408d8686838f0d4c1418121036a1a7c0e342fd8a6614b4298805700aa2bcc17e89e904b20484343407b824201ea1b8c2e7001a097c379835f85e22bb218cc35b06d90b465f6853a84bf071412f82e7003a003c21d800d04be0b9c00e800f06a61bbc169870308da0b22158c1750881097e006825f00aa27e41418091001e0d4c158814b023204840428370856302ac2d585a70b2e178416880dc853312ac142839684bf0bc400642018d560b4c35a41dd8242046c54e41c58506031c70c41c389aa137411741bf872a037203dc1b500f500360ee828300b601640df8b411672070c59f800d019a07140e08b31032a0244007808500b6260c57983db06a61a4a066c091001e021a006c05b00ae2c040558059167200c4173801d001e2a9c00682010af601ec0d6868f166233340a8856d0ab2163415880cd16960da41634201801a016c02b8b010156016459c803105ce15bc2c78ccd019a2cc41b48bef05ee2d2a006c05b00ae2c040558059167200c40488a9b04022d141018ced0b72166c0ca85d71662097c13c81e9035a06e40068b3c8403024402d828504822cf4664800d80b2016c59c815705ce007400781a30b8615bc0068ccd16620ac463f8b4a83870a0c02d8057037e2c04055805916720774650856b0b7e164c6768b45038608045538a9b0482372459e4201850607740df805b0386046402c8b39194215cc2e681970122003c67b80828387016c02b8b010156016459c8ca10ada163401882e7019a0da450582b5169506fe10081bf03ba0a0c01882e700b6016402b82f706a6052c2d5856f0b1e017c36c829919422c240e18b968533016c02b8ba9161e070e5f780ab06d203320dfca4f06a6077417d82f7038608040df828300620b9c02d801d001e0d7c0558299050a052c2d5858f0b2e033468a836903f60b1c11c8bd9078e395a14cc1bf0386077417b831905060b9c1af80ab040200c4063805b053209e420f836907ba033409b858b0b2232cc2c9857119da33345b7441f85ce0a0c0ee82f7037e070c18c835f0156016c00e800f096e0b1c5e78bdd04060ccc2ae431980b60b9c02c801d001e26ac18c8b9686bf016c02b801d001e259458983199c8e351214cc03100b632e40a48cc1040616ac0ca8bcf0b1e2dbc066836917dd070e1008283018e015c02a81c30209081e33885a28387071c1fe81c30662327a100c2830242046402d809100ae003c1008085151d080608c82830242016c0488059001e08040428ab284030a0c055811903ba0bdc30582fb024206fc018805b05ce2c8c49d8937158e24e45658d651a8a2ae46508197192e16e42b5856d040e080456285930482037455b8d570bde17841af8319083e0a62305c11900b6024400789fc837f0774141805b05ce02440078533037e104c30586e902320bdc38089fd810a2a6a374c1dd050606fc2998413081e0f840e183fd00621ba44fe49018b5a052a374c25704b20244374470180b60074007812708762b1a305c533037e103c1f084130506048412981c38742) (ReplayFast.packedGroup 6 0xd6c2728ddc910723241a9888291af23cc46b4d3b892202b45928d3b0c460aec7064d3b8c1e18dc74e4b2590521c8e1a987f4815b20c41a987fc80ef01dc05687179d461c5627482511b020f6c651831d013a0d1459e802705560a746ba8d3d03721102103c7171d2e1cc2056c0ad00ee2dbc18a8e0b0a461c8c38a40ad9a7601dc5b78251062a328c18e8491013a0d140138d75040e0f6c20583a1015a20dc412835b0f6502b60568d8e840f124469e81a1164902b61ad8d850caa1804308836f06da35b4056803d040e043a6c7c81f0e4210641ed8d8f1c4534ee03b84911a76399c47c4d3b8922148c27286210caa14641d0841091e7124429184e511e6199c0d086171a7a35b40868d3b0491235e73488d698bb124c333448b88360d6c29184e50c2218e43248d6d18ba122a5f0c10d0342092a373c4a309ee14ea03bc6e700ee0c54651831d068a0a7423684791b3220944178e8d0ff60f9415a8be09b33391c1d88c1d1b0a208432a84911d211b9e37380768e730d6c6cd46e7904e2114418835b076211b423c883f0ffa158e15a86e718a901de03b85630e71316632a8b4585763662321c3e9116d158e62c824f0a46139418a8e931d2a20dc412882f168a10641ad8c3907ca068430986171b6619f43ea864309f6096c2b1863e9d3f0d6c20c84ef0a46139461c83e50c26185430b863f0c7a19f40f58cc91b6e314a74ac4ef1d260c5474284191d2a30743c9875117eb05b45fa4e95903a0ec47114e85903e30744144c599d2620e4413884510620d6c1d887b385763a14302836c8e7301dc5b783150e721ecc1ad84910a46139474a8c591d2e1e4a74acddd10511ece40f8e970f211ce6651831d005206ac04e84910a46139403a83150f6619943078e951ada1ce408682531a7630d274ac8f91d2e1f023d9c8d71d2e1eca717ce950f39286659e8ca28be3096c2b1c1eb048901de2f88251062a158c41b8825105e0d6c50a80768ac709442b18829103a0d6c72180768ac70ec471783b109de158c40f47398a46286439c45f184a20c5441c8827108a20c41ad83b100ef123c15d836d0c0a18a42f8863d0b7e0ca4664816b00ee06840e94b6f9d3e2dbc751c2b106393a867378ca29d3f04641288ca3063a02741a2802705560a746ba8d3d16de1104732c1b916792dbe5b78315108614847324e7d892a1882732c4e5104620d41ad84950576191c332864d0c06183c2f883731ada047c1944c5d83423a7a554c10d049123ce5548c4511e52dbe5b7811900ea328c18e809d068a009c08b8e65049e35d461a82b118b9399608c84e5194639bc18e80271946027418a82511a7a06847328c4508ee11b441e4b6f96de39f274fc10d03d6092a5b7c24f0a46046460d8ca3063a02741a28029004e0aac6ba81ab022e12441588db3049606240f584d708d6399c5b74e7d9cd239f269ec1171a793a767368821187220aa73ec4e5063a3a741588e7c9d3b0464651809d063a009c248811704a20c7414e82ab1946027429184e5062a191c32b8e9d08da110423c8e9f04ee092450981a1076631143fb4e9f84a207c42d18b3c9d3b139473ec81f10720d6c5fd83e9102534f669e82489cef106427185111cfa191c3138e769cff39fc3cd4e9b8342332274cc01503113a5e2918e749d2b148c73a88389d27123c24987949c97145c7254b238836128c5914e918c7239b2747c3a7076621f26cdc4e51b353a3642284a310793a2e251882a9d13140c2a54e8789fe138c6584e71856239c2742c6291c193a0e2a584a109093a0627885149cff1e540e287969cfb148c248880715da39ca045c049011539ee2918e7989c232c273bce0908e61fb2391c7231ceb0aec24884e50cce191c54e85f30c4e0ca40d985be9ce7193431e8e6c9ce339bc18f42b18052005c1584e6f812a397a736c41b0946121262ec25b0922139462e82bb1cd5317641c88370f2a317423888329cd710642918de29cd31244733c2bb0832148c2728de29ccb2a746fe8471106d398e12781f104ca091a730c49509321ee272fc1e916790ac6155829d056139762208479058d1b0600686c08543051c1504e5b8576071a72bc82f1cab0d4c3fd4e4b98aa1f42723c52309ca20bc41884ef092235cc721c3a7102128661d88491143138be20c8e23857637260e38bf31b0928662728a189ac7128c6b141c585760712556caad1b9213946fe8aa91076387615d8495038938561388e0f8a16153a6fec835106631162488c449bcf0aec7284b258e460aec592442783e2109a6e9c2a9063d373629184910c41372641b8aa91081371e3aa875b0eae128c6ea4d3d822e34f26cac10d07a9364e40088050fb61f1c401880b101220341f2848f04ba198a6c8c4e91b01361e11c81029adf148c20c848f1acb302c2184d638a4610642478e1c9aaf051c5aa4d5189f20fa42b44869813a09da433c6550c22219a30ec61d080d219e4348be910cd351631d86271c19350627084e3106d34d600686e08dbb003436e46c9801a1b22676c4f3130533262478d6e998313ec12e853c997f0abc7064b45906e21145a2882e994309c46504cb999ce12ea650c50b0aa5325e303862a8ac7158c61c4c8f87620ecc4454c81827202ec08b4ac58a422b1263fc3a7102d2d165a28c3898e7130c55c4c5997f230e2515c51d1455)))) (q (q (ReplayFast.packedGroup 6 0xf940e283530fed112e3f9882b08962042430c2350d3d0aa603b88c9055201dc18a8ca3063a02744308e111a9a135c412882f107a2064248841b07c60d745f486150c7a12240d082b11a822fea158c02709d6126c1588c191b020f7408b486185520c54412882f108a12441f281c5107a11b46a08cfd103110a621484de8e67028c25d466387d20f9445c42a999460aa46a684ed09c22182154c31d053a0aa403b889711920e24651831d00520d1438b81ab1b661ccc248824f0556009c04e8c1b00ea0c5408b8c3511e6096c46e888b10ce20ac41083e50cc5237641c88671065225e03b88c9063a0a741548077112e23b41c48419091e094418e802719460274270831511b923b618e829d055201dc1c48ca3063a009c44b8251013a34f4248831d053a0aac65183450a460c544ff846d11d927fe0d084e1062a37f424e844111f706e425d4897863a0a7415480270052328c03b81ab112e0e261ee8388912f027404a889691ef0e5c12248f391de135c39848ef8356092a476c4e10cca183c40f882917d2204a461c4f109e6230a46ecd3d03422ae246bc4e11ae5233612d824891930f646bf48979a7a14c472f444b89f210642518e6d05a618ec319844a91171e742708d6f02da1d6a442cbf30a25220e1e0838490e3314c0868d8c8637126c158407780ee0c6c404486b84ba2ff2433c4a31cda31b46ea431b99460c6c5f7847100ee0c542488801101a201c3ff83e90389109e27381f10a0e137a18dc4270e660c6a2f8c5f103551cee400880d0f1a200c40384930e751cce24d8ca3063a0d146ba82b08637109c18d8077062a1cca3d1c35d0f452186248852319611cee1f281c48e67148c405880d100a124473b4717893a35d238acc510a29176e0f8824c8b47123c6e78e0c885f0d7444f442780ee202c2d18427085e2214402442f80ee38543e38e11100e123c2918e86884f168c03b8427100a126c38a8692884f106403b880d0b46202c5768801062a328c18e809d0552358c4038427085e0fa43ff4427884e14ac239840b0fda0e8415b8dc88b4701dc4058801062a200c2d18e11100e3a0432a861117d21ffa2d1c0771002200c40683e50b460c54248846d038a201a2d1c0771006200440683e5101613bc5768523062a20142478569153a364c333825b034207c430b8d95049910be40687db0f8e09dc12e8239177107167368c6d0dcd01de18a80771c220c6c21781c509d2126c34982511b02328c18e809d068a35345f78b3d004e0aac14e855109ae13b40eb84790882096c0dc85a3110604342ed8860838b01dc38b81c48bbb125c31041c580ee384418d842f1946353426b84cb09da0d142a8825b0bba398441a8841038a20ea2eecca3013a0c740138315093a360459e85dd0e66220a2eec1d70bb621c443588670a29176e13e85db0bba184432b851511da23145f488da885f01dc18d842f0e2e1cec442c4e909361a4c1288d8119460c741ed809d1a9a2cf401382ab053a135c08b85a308811cfe15c89371bf218aa39dc42f00ee328c18e8029004e1cec0d5873e910714cc1ed811704951d0e1ac88b48e7f12442918d4d09ae385470883150e7e14bc298840b04960e8408684e50cce188430b86551ada392c412473f9a9a135c04e873f04a60f6c5ac473f822e27fc125473b80ee328c708831d1a9a132c26b842f004e027418a849d1b020f6c08b8c190e6706845564693893639c2217c42f00ee1a4c38bcbef19451a4e03b8693063709a418d85508d27126c03b8e1519460c7459e802705560a7423c8441047230041e58692885f01dc7088ca3068a35345f7855109ae132c2768269085d1a4e70a809d0a7b03b4084442f863a005c0148ca30a46139418a8491085e06ac73f86670c2e39bc298824b021a35b474b881e885f124418a849d04a236041ef817b0a7a1064217863b199206840e98129049510be31382bb085d14f64148837103e204c1d886928917302c706407780ee14bc207848b0e1201dc245847109360c5429e4563903a0d4c3f8448b80ee126c18a8563091620d22b1c31500ee14c424e849b0e2e158a398c18908d51c5e29187170e6239d43cd47318a4639d43c98e9f0f211c5e74288368ac70c5471740778ac601dc5b78e0b0e49158e03b85630e1311f4416861386a61fe22b1c5630e2e2dbc03b85630c261c243988e0b0e811cc6277835b0e4a20d41ed840b0742144c32a860115c51c2670587328c27382c3a145f1884a2c3a2b1c077062a17c423684790ac6184c4668353110917c603b83150be2234c47b88f5183a238a309c35b0c2623b44458c8f0e1232b2309c35b1872307455986131b2e22522b1c8dd11fa23ec44b835b191e158a2f8c3150917122c4118841183a20b2245c8dd11fa23bc292835b0762081e24a82bb1b3501de03b8b6f00ea0c544418ea30be23a841278e0b19460c74248809d068a00a401384710356045c61a824b1876135c28f83a109161ecc1ad820689171cfc398848b0e7517c618a84710a7b11f469d448b86b6148c272841b094613dc736848b0c7619dc31f85f10a79220e03b84e716de139418a82511b02328c18e809d068a009c23b8d7508e2220c1ed8d3d03422a74622873a9107094418a8ca3063a02741a280271aea11c423e88d71cd2148c27284911106232473988e09193) (q (ReplayFast.packedGroup 6 0x138c5598824914f0f5c46f4851892e123c3df47b9848208ba3dac1671015130e46584c30f72108445387b511c6124c29184e11af222da3dcc8cb0986108440288510f72148c27087ab1b1635e2428c8cb0842130c402825311a6233447b88b910a123de1d884e11b161302466c8d30762138424988cd04e2142c2b1831b021a06846bc8d73097a12fc24388b2919b138424983b11199234627085230926233626087ce9197130c210855382ce20da243cc5d0cca185c31b83d30aa6121a45dc49709c630ec61047b39a8a2fba2a9c3e10942154a261c4c3100619d4271882d1022148c2478d788ceb059c41744c38842362c33a87b31172130a3f0c4c10fa5130e61c8c3b0762130a3e3c79b104a0f5c42047b38cea059c40c8a1510820d643d9467582ce202c3d388b90ce91e9e24b848f0f4d19d627187c68987138c6b9448b8cea188a0b3c1670916108441441678916059c41643d78a4627e2158c1f111ee1a7a0b3c48b04a6059c4668831103a2044271835d07d22fea0b3c48b04a6059c26181f10562096c1eb848f0a46138c3328beb0c6e288c3f08d5110211f8623888ca87af123c29184e311a222ec1ae8665062e183c1eb44c38916138c24781670fc220c440e87cd102209746a843d787ae2f8454e416782ce0434245848f0a46138c33284c310391c8e553872307e5059e5dc825309ce140c0b381eb1a761064291848b08fa32fa66ec07519b932fe271881d0f9a204440187f306ba14041d282b9099112e625c828e93ff0e8c6f3453f8cca183c310867709f214fc65d83cf04b604340f5824693f30c5c73a454187ca139431085410cee36d22a0c3e50c42199433b860f0c6e15044fc848704b627fa3d4c3e50f5121961f2886497df106424348d38a4a148c469473982fe1132391cc3d06962a9a2ffce1b0909122e245847d08421c8a245c5ff04a6122c4048bef0e71122e2108d8b197e0adc29184e3091532fe210847d0bfe362c29184e30c8e189c3f68cbf0e7117fe23e84210e46362c733861286330c5c15d83190bfe1814086863d1d36092a5acc35d16b10c5641a82bb0629362e2488e6082cf23bc125802502cd362615382e482cf00a41b381669adf138c6b744c38c1e18dc26145bf8a46139460585be9a4b349430a4c5d8a4631726b8c4f31ae135d61a18ca297e3183c1e944c3862e2fc41ea84c307c212142508e889adb09dc1234d63804a00a41b34d3b84e20ac244bc1d91c91108623b84208f8f20243e387ff0a46225a592c269164923f6290852311f9309e15a8c26995f148c3104c8f951e209a639c3e11d05108623c84209173094c647473b87c23652210c98308421cec72a898308421cec43988b8984313043e548b99ada30ec576835309821f123dbccaf0a2e1f1a39dc8730fe61f344178803103a0ad427a873a86530c5c19483ff036631cc1e8473b9b120c62210cd6d130621cc61d8aed03e2094c39d8563021a38541f087b7117220946578420917335b461d8bf91a751ede3f6835310051cee4c188730e761edc5768d6d187607c433386210c0e185c32a88b90842209245ccd6d04a60d6c6b1831506de043415780c711723084220852f026510863f882b518aa366c21088209adb124424c87989ac727e46b6831710851ede3f9881d0f6e0ad418a473b93062004404831708da1cea69dc35b07a5346e1ad8bf09963005401482c6991f158c08982711c2a38a4636c4af07e510861ab84e9084236fa4fcc35b1bb51ede24884990f6d228e2928523114522e626d842511dd0ed61da885e90af076413e43b5876a215a43ac50b047121ce43a89f910e631b2454cbf3048921d643a8e8f117121d644e88a9075a21d245cc88d074a22e2636c89f075221e2429c4ef09ea13c44294bef87ba034c1e18d1b026e354c0508bef021608d46dd4c5190860f944114c45904a0eac40748cd8a0609a455c8c3d06960fcc04b88cc9887328c1a183451d11112e1ee83a1089530ee2928523104530e627a8c3589e61f22616c81d17e220b260ec07100e609225a4c3ff080a2d225a3cb4708062f525f9c1f703f200aa5f7c13701420412592c24900e62c925f4c26905112ee61298d1a96df149429188da96b30f8c5fd48cd827a2332592c26918692c3e0f882710a1623dc1174ae3848a30b426f4ab984d2153a559c31710c11ce61ee8738955b1494332860f07ba32ec554c10d1885288e20d84a31b7237524ffc1a11551260e1ee88f384a6288a476c0d3026d21961f3886491bb04345f848cd828630d244bc4f51305218629186650c1e193431e83e51b16381408684c3097e12242b481a111990ac628381f104a60ac239cc3c30895158e0f88271048d0c6e0f8827104890c562928738856309141cb886085570a7418e41c580ee23240e282ab0e122102155c1c5055620d424a882d1046138418a82b085570aac0e2831d063639844168315106a138c41182b18a4a158a155c31d194601dc44b829d093a0aac220809d1a9a2cf426b81b90561225e65183450e2e0c7414e849d055611040138e6504a2127404e84eb190634f2445c3e50ad1158e332860f17d2205a225c0d307150ef624e8d80855305cc0b8802a838b01dc15481c507b20ef420541c58552328c238847d08ee2fbc18a8b25091e02b42b181c50895219e1ae83d0838b) (ReplayFast.packedGroup 6 0xa2c26d81e30146354c2204485828a126c2748e130252398c09683dd04ae13043728cc504960924133848503f203b2331c4830349154e3318553119d05164c181448e87198c45a83e7119d182e42c82b510bd051624d84e904a6130443981450f82126c27482530982182c2208423084a0f2c04086e50e86042c0968d808e871b9403782390ef6033c3a1477b8ef6041402b802a8c1705143e0849b09d2094c260846d0796182a3b2c51910a6194c5f585cf1b8e19843eb8c3f107d19863308a0f0f521ed2305c1bd04a61b9430587c70215182e0e081bd0dca048c3f08c190a3207c411c860b14b621bc5d38b8f032e1d923f0c65317d607040de82530246306412481f104b608e43058dc714b62e9c0cb8b8e8f8f08e408281f1042e09123e0c49b09d2094c26081668f7f0e546ec47bd81461e923dbcb5517aa09ec5d94743956e00aa18dc31b0e8622923dace8b10591ebe2248b828f5b0db432b47ab9d1a21023d4cc5107ca128c4104145893613a41298c8308da126c2748253098205140b3453d847207c41e5829f043e04120a2c49b09d210fc29e40e9822609bc07481448a7b012c12986e50a7a12ec6eb8535025a04a460c824903e20bb46c346f38472086471b83f1022633ea29ec04b058e00a4612825309821b9408c8535031604a4259809d06960f2c29e8e35053e35b410c88730de514f60f882390a791e9e01880608c43188451b8e4116ad089e3b082268f4b1c1c25d47a3877e104a3b0c1f30ec11e7e0a081088ef7039c0824707812a12ca310c7070c411d860fa802a8caf226c32b473b893612ea383c199032628fa37fc7070dfe0f8c37d45f38be621b2379cb8f16862f345b68a5b0806281233ac89906a623c2339ca5b0cde2b0a1dac3b510b6218c1d7886c876b0ed41d983b110b1195e44e83e9114118865c08e4114a117ce1a9885a8ac70f942a9c353110d10ce3b4877b0ee21d841ad83e9074a10ca29dc78102fe23a2264c515195a230a260c3db0a6912161e58104885f003c00e805500b60b34189442194360bc45894329812609da158c2b102ce0c661ed84128563059c1df82b0862b106424242b1862a0ac40f884c108410c5618a82b103e207ac21085230832138c15d83190f221e1c1ad84f509910c661eb88ba862b0ac40f88421091e148c27187b685630ac44048d8b062a208a158c32904a60c6421082b1091e148c2718a4f104d0ca61588421091e138c547880c856310841588329085e130641185250f32138c24b87e0885f0ac4129831911761e42194c8090562108426083290f490ac60b3825307b62c3c2858271085e0ac2260c4210f4e094c40088a309810ca6129879f062e145c32a86110c7233240d0824b06522372260c4e309823174323864d0c2e195c31e831718aa332442381a11c221cec1254421884214ea2a0c269051612d42a6453b8f8e202a261c3db08970f1c209443389f2150429d442f81f2104a210c16707b6104c1e3816686530d6c3d1431b86b610ba0b3c167084220a42108167106a0c6c0b3842108660ca418d81670842094c26184930f7a1eac3d787a909de0eac22544c386520c6c270852302ce1084129848111662acc460443383e21e54219881289031384676443387562342194c8b906361384291816708421f3c74984c10756204a18dc4210aa6059e194882d0636137421983dd1afa0c6c194816703e207ac3e684f5103a106429184e30a261954324835d1021059e0b38329105d10ce2408329063607c43c987cd09ea10ca194c31b09ba130c1ee8d7d06520c6c3cc849702ce21040f887d309c630ec26044c38652120426183b11011130e18d83291012120426181f10f32125c62c8a128a7f0ccc2c243298a7e188412983290f821e42194c53f0c420c6c0f881670de60ca43df453f898618842478523063607c427181670f6a2a3c29f431b863620b418d87930ac617cc277843388661d422f9c31b105a0c6c2718523091e17cc408881d06ba2ee40868bf9185917ce18d84c31061158e18d86748a8332141ce444b86ba144c1e9c6550ca618445f5887107a510ce20c848f17e90c6e310831b07561e3c40b831b0f5a1504194c419091e1494271844b055e317432385f30c2e189c19484328a83188418d81670f690c6e3d685250c42138c129831b0f32125c33386170a4a13043e988171976293c08685631085121e277867286371eb43108253114e1504243856306360434307878e890f123c2718253151e123c2718aad10350c6e1ee8419091e149427182530ac609c418d8b0f0a16043415880d3034203e41c28357090d1506247862109c62a3c2a048a78f5a1efc3104861821a183a3e0c3dd0f1e2aa430747bf89c61efc5ac87c88f7f123c29284e309811ed61d58a150ffd1ec66ff86528f5b1eb429b862109c6059c3c88c45092e323a3d6c7ad1172209a3d6c62102ce1e44379cc4511751886310816709c621045ac88188c43059c412460f875635c21eac6f3062e188c30783d48a8312042618253101a0ec44218319104d14fe270848f0c42195450844818f5a059c21084c311fa23e447288ab09ca23d43dd849304a623544308541090214fc45f47ad82ce20bc0b3885109c6130c47e82530f6a1f043df87b10832218429f87ac8f6b059c4208167098621443da8253114e))) (q (ReplayFast.packedGroup 6 0xf241f3870b00b2015c30e8638848f1acc36883510a061b4c1f386ca80ef01dc35986ab07c61aba03bc6b301b213b4289865317d61aac287850d0a1601dc36686d30dce1b3a03bc50b09da144c32e861f00ee135c35f8681090e096c129824710c21aba287c50f156d154e05583610739143e35984ed0a26197430f855300ee1aac32a860101b21354340850f04021aa2287c5110a1d154e06c86a48a1f015c02a8dab018e361a228c3dd1af5083602c8057174a080c58c420187ba034c44140d98d561acc06c850f0cea0f841d584ed0a26196c32986350b9e0804364850b0d46142435a84ed041a0824262825b0aa21284226420189da142435a850b0d460f841ca85530756144c32d863504d21544250845081b3143c33a86b30d560eac276805b00b21b2406c8b9f156e28041e086530d5218241ac839a81b31acc33a850f0d92142c35185090d6a1aac1d584e109da016402a85130ca6173c3048201073a03644878a490a86151c5258a41098f11140ff855a8403131c1c9820c81b313b433a86b30d560eac28785090d6a142c35182010d4e144c329860905aa0e7406c86e10d521b7429186b68dc31aac33a86b30756143c364809b013201641e083f317491b761d584e10caa194c3008e51006a01842b5855503da10742ad46c98a161a8c28486b50aa705fc345450f8cea1acc35583ab013602641fc86bf07ce143c02c805b1742015c58b8487178e080c11886a28a1f1acc35586bf07ce026c04c83f90cea0eac28880590d922e94168833d00b2015c586805514921aac55b8553061608c45cd850f08862e0a364c4ed0d921ad428686a30d3a0d641c986a900ae2c641e08ab68d931124168469d890e080c3d88a008ceb1acc35d86ab06a2140c1f386be82930524339cca500c119be1568a488caf1acc37f83e707ca1bb231ccb0b0d39187602d805907ce0e541c7870b0d3a05fc5cf460b8daa0f9c37045f38e1a0f9c37b45dd8d860f9c36345b7876218722a9c05b00b22e2c1ca8b908a7b016402b84c989b6134c1154433891e189431c8dad08470db40b581a103990f4e32a86011ca10f3e0c186eb07461c121dac469031501ee01b807a828b0f840a24315891e0c521b6c48f17dd0d5e28382351bf50c9629283ce855b0bdc01a8060841f38e41788c0f01ba0024000820e8553010c62442a589c61772132c2d31789086602782c6826b12bc04f412987da3532092c26d013d02e61278be880ef051c20340538142021a00ec1290f82096400e83dd11d9007623680770f8204a424d825900a6074400e826509d213041e58873026a090433a83f10be61d0c3db407787b61f04094849b04b2014c0ea817303a21dac00e81ad023219d41e5887307e21d0c5d98ba5159a02e453787a500d9014e3e080e907b6007433a805302520f2c43983f10aa61f82029c43f0f82126c2748d810f8201dc24d812904b2074c0d483db0ed6309400e86dd035a099408c84e9086e35641e5887300a614f41e9401d803a23ca074c49b1b2102e60cb866e815b10943d4401d803a0f6c09480ad00ee0f2c4398ac317920c945df40779aea01da056c7c1003a0f6c12c8129093604641e58873087e06b40e981d50ed63564029ca5b16da19cc0ca8b8e803b0f6c05687c104b2099411c81f1106216dc1ed8129093613a41b68053003a108c22083cb07e221cc26481c501d21954156860106ae135415280b903a20864063812506de091c32b8bec84330f6c1f884c90caa1804154876b0cba187c0e28219076a04bc12087b703e20f6c120822f01ae03d4305853904f610cc59d81971461182e3228a61172a2f4c19f87ae876b0ed4507827b080d0ed632b83e507ce0ad443d42a98f5a2f7a10ccbab15760c945d840b9896e0d34673405386da13bc3e08265047207c42db83db0252126c27480530796086421c84df06ce02e408a812e843307c412c821f0432091c0928115020a0154154405383e209640e981d50882014c3b581d709a6015c727871486db1f04132823903e216dc1ed82590252126c27483b50d92361437982a9084611041e583f1038a0ab41ab836d0c1621945f3832515990ab60f884df055a0864171834911f60912154c25903e220c415480528de70454067812e80a709640f8883103a611040d4876b09b2134c029802b022a033c685405383e2034402980f50f7204ba2dbcc2504ca1f0424d84e90b6e14f611c81f107b6096400b829f0432091c092853d00da07943d245b7858e0c7400a800f02e610dc1e9c3670f8204a424d825903aa07940e98265047207c441883db09d2137c25b85b70de50db632a860106da217c42e83e507a5211e2708ac48983094c260483180e201cc12547a989361ea240ec66109751dee0a182468ecb023c0f44661812a07a2132c49b09d2095c2608257093613a464182648ac700946b5426584ae04a424d816703c6394c0e8828b048204bc06380ff10e6099412d85630cea11b442985130caa18043b284c706de20322b1c12904b61dec330843f105e1c5c1fb85630fc32b341938bde8f8f22d418b88c48cc311b433047b5863a108c14e84408f5300540148e5c8ef7126c0948257066e059a242c0ab01b90cde0f181d4828b0cdc2334129828a095c274849b1c2604a4242877b098211b412d80ad0cc2395a3bdc49b048e) (q (ReplayFast.packedGroup 6 0xd0c1668999064226522d8c32b09d2139c27582cb132a0ace17b82b3055905be05484e9019e220c00c801f19ce009c009802509d6049c165816e856715d42fe8ccf079505be19584e909ce12dc23f82b302de15ac34e8ccd055a0bc44d4846313a105be27384e908fe110c2c9816f0b620d0423189ad064226a22d8c4cd09961cc40fd80da8567110c4b187a5055a118c2b5895d02df32240ca8e30824f033c019832b0152009c009802509d213ac0d682e7060a01842b5856d0b26322416684b708e6062c093896b12ca257422487a4824f049c4d589a9037e0c844d883431359049e2d88033032a05440b7812713a20acc2ac4127837e049c4eb89e506420d0c4ef48839106033c27486870152078c4cd8033110a07ec073896701b6303c2b880611137033c013801309d213ac17382cb05ee2752442c4e713f9220e1d0886f8a561c1620987a2819f004c00c801f004a14ac0f281e3019e01b425b865108e60c440c5870519ce0cac4378d0310eb25fc4e484050e722042437c0a90a56139c11c80f503f6340c3d1855d12cd1e8e3d1873989ce13ac39c83a30756202a39cc4e710de1ce2382c4cb09a2139c26780e510e208e407d8705045d21c64e689c912c227144d2839108922052382c13b0189166e4b289d90e0a1dea242c34905c9033e0f180130e2a039c48281fb09d21a1c48580a9004e139c27580cf05ce0b2c23f80db1232110c2cd82e918de246c231890d02a20612067c1e5019e121238ac4e704722452067c0cf004e004c27484eb059a021448c832711fd121627481e303ca004c0138019003e13ac24282cd12320c84193891d11fe0d0c38a8084890b240c484852b081e24842ea84030bf217ec2cb85ad0152004c0a5811b090a25d448a80bb00da258408381bf060e2712242c4e7047207ec0738d15120a1ce4080848512ce21be1d3882e90db249c191895290cb0c8c090898490c71dac63281d290c300a400b893a8cdb012c336485f89d213ac162485d926a274460d832313a5216e34e82ad1329157e649855f10b3002416b4853983204ec1224831814a1b3e022806c8bff0d641d3836e83bb077436743bb8776104a13fc27f0ddd0f4618b84910bfe0f423f0cdf115a5047e54f8b1b023e2b7a365c11f1541176e54d86ca83671f840d989ef035e27ca0d9c1b1036628d2038c07300e209c42ed402380460044164424980e601c412782488fc327c451981b5149910a628484288f83074c3dcc0a3010912163bd848512cd1ede15d880a8f630bc44cb47af89a214b441847ad85e227623d2c9651706258a3d1c4e709d61ffc50a88108f271d44414816d0f251dee3bd83a10a56139c50a841310211dee27587fe8e8313a4021817b02b605dc29685290dca30040e8473d8a5a14a418486510dca074239cc4eb10051cde18089188e6b105c6f1472b89d2139c27587410e7a1cd40e3872e8def123c735418383061bda336c4e909d619b238ac09f027a04ca388c4e70d791c3616289188e1714ac209470587220e3c4ed46ff89fe1ce237ec4eb04b2320a37dc01519fd1bc609e877a8dd700a4010801b002a094c45446e187b6045a245c52f0a660742029c03f00a5071e1ad84190576071c18b848a876724dc1d988848dbb013c1c146d99ca20d6461b46c786ba37ba35fc6d90d7e1b1a099c52d0a5604ca36cc1210d8d1b56090811b152919fe19e86d884ff19fc13f46d38da625b4090892a8da7047c08d892c8da31b4408f811b15491b4654c812116411b2e3658a848d931b2453c46cf95122b7408e8ae88d9b2b6408e8ae48d972b9c08e8ada8d932b5408e8ae08d8f2a8c08d8a968d7f047c58f46b582da20da353c7cf02da1e1a34ec03300c11a060548116805f00bc030467b8026009c164467587b21e8a338cb49168d19be395871102fe1cda32bc161031118e61a082a305c90a0e1418c650881187614e8c0682631274098440787c6101a2b2c5651401182e2998384886318d433d4423883218a431e8423086117ce12a8cca8bbb127470943d3874e0f4c6c243cd879a2c9a2ebc67105ca3624014821d03190d4619d8e32841b0cbc1c88e3281b30f0c601409b8d66026c04c83f901b208341a886bf0742280432983e7156e182432a860109e6016402a83c10d520d646d58e51073a0e6c2a9832f193a15742b7869d0cdd156e68a80310bad0d4606c820d001a1b541a886fa8a1f125446b435187421384547849508f21bc2106c0d90d66003435d83510792182a06cce190d7e031c04d809907f21acc02c80570032003c00d80d901aa046435583e714420d441e78ba516320034287820d19e6352c5d98b7d02ea06b40e087011599143e1f384871b4e1baa228c05700aa042206cc6ab0cae026c04c83f909f20d4435980590d761abc1d5835d174a1a7435180d901a61a0206cc6b30132006408c81171cc6355c352407781b201dc1d0805700aa146c08440d98d6601dc06c824787561aaa06cc07701b213543598451048e38f2228c0d900ee0e8402b8055021221d437b86b30136026402d80570be60fe4582839116a5091e37b83a108a20f3a03bc077048e0d4435d424781b201dc12386b30132143c37b85030a0e09dc2ee86fb04ba003430583c90a362eda287c50f00ee1acc1f186fc8a1f1acc1f385030a0e1414363800d0c16) (ReplayFast.packedGroup 6 0x26ac18486e4824f04044d240df81ca037c093817d0af303e448a417d81ca21bc48f412781be03dc38580f510e9037e0d681270b8e037c0be810112c215dc07e8101129905f6080893281bf171c0be8127018a078c0d686590cd2037c49c89650aee254206fc53f0bf217dc2cb857901be03861c880e08cd313ac07d804101aa04644998961138a10146098d308cb3132c268888506be03ec11545c782fa049c07284cb09a2078c0d68715120a246c47f822b0aee240c07f891f072203842e1c59d0bfa14fe197840505de0d520bec12701ca14ac27384eb035a05f429f890511fe15dc48180ff123e104c193873710e514fe093817d01f604040d6886f06bf24fc4b3857712a905f607284cb09a207940f181ad04561c5449989610aee2534020806d060604ce19389c2824f049c25b81bb01ca132c26881e304561c543728659062205f44384127824e06ec25b80e506be35640be813286bf14ac482835f066603fc64a8731123d05f601f873c826714ac27484cd0996139c235847f1a0604cc1af83110f4605f21afc90512060ccc0d2c0ab0ab905f64db89d9194e0cbc0be413381f603fc1894127896e039429589230dca0c4468187a313c5039606284e703c603942e18669047207ec0938215042e12dc6a581331366303c29f413389d6257468a8cbd128e25c4091816e824f19a409980f90b8603940198127096e25ac1998c9d0ade018415682e705e2258c3368964824f03941af81530cd204cc07f85c3035a171c25b89570666160464e85b30ade06941568483129e049c4a945c781ca0d7c0a984d10996078c2738669047204cc07c822f00b207ec2e1806f0066031427480ab1a2a165460785590ae20a4403082e708fe061c231802b00960ab417889d086bf134426581e309ce19a411c813301f208bc07f81fb0b8606ec072803309d2257c4a48d15181e15c403082e708fe118c17889b48267078c2738669047207ec2e181bb01ca017406284eb0f4a1ec4082816f0232048c099897312be26dc1af897c8267170c02e84e703c619a407282390f4a1ec408284eb018a05bc09181fb035a054c09989590b8e25b2099c4e703c619a407282390f4a1ec4099435f880a0d7a099c0e502a6170c02e84e703c619a408284eb018a05bc091823903f606b4099896712f2171e3878cbc826703940a981ad0e02068c2e385fd02651c062e1805d09ce078c334810509d603140b78119047207ec2958405029616ac2cb87008f6307ec078821b1a96251a3d2c1e309ce19a411c81fb01ca017429580c7020a086c3828d4b135d1ce61998d488e1f16542d981a28cd303942e184b7139a0ccc2f0856b0d3a0ab417382f1138619b44e245c381ca00cc0f185c300c215ac2c986691266139c11c870f03f6249c39c80f91a2a24a239cc52b0e0a24fa398c4130e711c3e273823903f614ac07f80f1127e24a4380c4130f4919a619383230cd2078c2e181ad0e020464072803300c20c9c2b58593018a14ac27384eb047207ec387873101aa03fc078804f082627544b187a58e720382398c323064e253c15589528e1f048443282ab130119a64e182ab138d170e27384e905ce11fc07282f10b860bc417b82e709d213ac19182c513a630244e845c3888624e42318931032a33346388e308b630cc41ff8d4882df011c06a4127809613a4275816e81cb039409382e70b6207044ca866d0f6116c6173885f05e22172093c0e5018a13ac0d681270b6219a44c089350e02046409085c3129d19a60dc886109d213ac02882cc8b6313ac4bd8995125e1c0408c8121128a0ace02780d4824f039427484eb03822654025812702df0a74166412781ca07044ca897b09d213ac4cc832d058a162419685fd0b220c2c4cd40e583c600d4072812703820bdc030857502de0c844cc416f838217f42ea8d751339049e0f180e5006a0c9c49782f70372218403085750bfa17544a08c07064224f2072c97b19660c9c49640df92861c0c49440cf89d214b40f2849d19ce33a40378de0818b13a427381e30d0e033c06280b3016a039411c80ff03f6037c4cd895b12de32f4607857109d213ac17d8d1310b5037e27484eb1a26033c0f184e701ca08e40fd80c5016a02cc09380df12ee258c65e8c0f0ae20bec34e40df83c6139c072823903f6031407f80b3019e02a4295812705f21a742b585750b2617f4209873901be2564099c4b712d60ccc2c8412783c6139c072823903f6031407f80b50166033c4bc889b12ce19a434e40e5818a02cc06784e90d0e263c0728019003e339c195805d004e004c27384eb0212049c16582b31385039606280b312c202d44ba84e90d0e263c067802501ca050c4e5816f13860ab4099856b02a2164c4d28cbd052b07ec0c4416f89d213ac6894133819e031405984e90d0e263c4b0803301520ab42b585930aaa06fc14a89c501cf306c4e340e592c2132c2688229138206244d2819502a231da062c0e709a2133c07280c509ce04f4441852b09d6103c1e5802501ce134426780e5018a04ec26581e309ce033c02e8103047208bc239818a81cf220c06784e90d0e00940b780e701f202ec0c4897f026625d44c7894d134a046c0ca870e82df02a42748687019e220c00c801f19ce009c00984eb02de25144ad80310b620b9c1828061132e15ac2c981bf133a))))) (q (q (q (ReplayFast.packedGroup 6 0x29e464e85b504060614003855c8baf15d42e1c5fd0ba916e604b8a85013a32742b782ad1506088e14d8d2281d7110c04b8a8501d6279c11183031506025c54285778c72033a111c097150a027417140eb8886025c542809d01d6324454140eb98d20ab204bc09714e205045458a7501d6279c17883f481d7025c53880eb01ee088a286c2e91a6d088e04b8a7114ea0504545840315121044177838d10f903ae04b8a7114ea050454580e185ce0fd204bc32f00be29e404b83951516050c09e8a811b9633ba04bc32f041e279c2be8a750b86017c53c80e1012e03aa106c1011511076e6b48a82827315ac03340eb84062a0204bc13f0276050c5388dcb037e2a2a02fc1db00be279c243813880bf025c0ed81411516083402f856f0662327204bc1db0132025c4938033006a29dc541815903160624286822301d61c122b9c4630315076e0ed85770bad076e53a8a7113ce083432b8a8d19e205640b08a7714f600cc02f856b0ae6164c2e685b91502076c3d245b9827616e46e580dc8caf279c19986570066218453b4657841a322a2ebc139124e041c108821d0bae0a9c39e45d7820e2a245388a75041a2a141c885d70272084410a813d0cd2058471b41398312195c0b18139028619a609e824c8273083432b818902c619a4542813914e229fc0808a89072229d42ebca8b080210443b84139827e04e4126420d841a29c40be85d6841b1c3c10685d68e1f063c231818f08ba2a140c480150126175c0368a8d067a0b9c188855f15110836106845d08c62a3454281fb10c50836049818b031e005401481fb00da0c445ff873d15122a0c54280e1182208322ebc9e70f6231940c78a770e1e175c53847b1888611742318a8d150a0cf42eb8a71027e05045408a8b0a72161a2afc3910abd175e4f385d703f6319c0c78a7708c611745428a8d067a1ec22ebc9e7013a249c4308a77033229f453f84b7151a218c54284630bad218e19e8c95072a2a2c09e8dcb0ab921864f381591c5a3194542844308ba2a3419e8b831b8a2a0a062c0c51505000e66885e1000631e2214ca71072a2a2c0a18443124e21842148ce3150d10a604a81631ba610a4684486194e20e4454483951516008400d809f06862a1c671885d8aee279a2dcc45d02b229dc0148021003612145428395151630142dc80a690a704fc07647a998ca063c3878a768f4b12dc53e45b98f4a02944f385b914f2214c54287a90315214e05289e70f630bc4634869c8f5300a404a82e48f4b0cb41978a870c722a122dcc1951a9632342dc81fb06620ccc53f8a8115162a34374c2850dd10fd619883f48e7b0c242318dbd05bd1cde02a80a5013d1cc62f0806980d2089c398472b865a0ccc5428a87151a116c31c422781f229fa034c0f500ae0cbc1968333150a2a1c5468075054618e4604872b0a1a11a403482268e630cac493810b043e084c1978333150a2a3422d8d888e570cac03a832f06620ccc5428a8b151a0a8c16e806b18091c3e0ca8a7f043629e2382c29f1b811c0e25b8a8c8e0317842fa85770a7e2a22369c2ef0af91afe1998a8c8cd3340404a830900520b7232cc2dd012a01b22fbc61b067a32aa243c21b14fd0d7e178835f0c9d0b6e74c806c8523085453f41c188920cf424389e714fe04045448a750a7e0bbc2fc85e705b20b6c1488297071a07022beca890aef040453f4487832e0bc433f445999a231ac0a78157035a29ec11d8241047a23ba229cc09150d0ed62dc8a7086bf0a5c543829315060cbc2c485fd06be1874545435f8baa29d2114c27b150107065438c07151506ee53f80f501f2279c1798a8882fb03d453f416588b2114a0a9c135097504ce17482f114c9039e35f8ad681cb2654193892e81bf094442940cf864e03161908a86807f00a40b287a9059900ee072803b121200ec01f810110de261a01fc97f0077039406284e709d607940f1803b03f608e438a803f008201b406a80fd05ce046444284050cd616bc2fe853f06aa271419680e6807f078c273803b03f608e44a681ad007e24cc07287150e0615f42d68121006e139c11c84eb1a6219ac1fe888507960c34099403f83c600ec0fd80e50e2a14ac0f286e5007e340c3d18d55110900ee07281ad076a00ec48280cf120615dc68a88ff0b2a06ec0e085b31222054c48540cf81ca00ec1da890501be0314296849d019e118c431818b02fa00a419582e4819f132c26883b503c6039401d871506be03fc1148905018a246c197817d01be039401d849d0a5a218c47f835f00b211cc2fb8143019e0d0c191891c82fb13ac0b781231932241a01dc35f01fa037c0be835f02020ed4296849d090e195c0c48961131e25340e9814f0156345401d86e50b2a0c1c1868559138a0a4c4e1448781be05f41af8101076a0e8402c852b0996134429681e5093a08a412d8d55007e074c09b8241062217dc1f08143019e0d0c138886d0da61cac24387288bef14ac27384eb0b8f103c1e5417d808605f21dac35f01ca03dc2bc435f8a56104c43a80e50a560d7c382891e86bf03ec1af886f12a90d7e07d84e703c6037c11c821b035a21bc4b3835f1a2a06ec0e08595136e266c2d9815382a6068a093c349024d05f62748d0c824f0ed4234802905c9037e07281ad01be243409389af134a03ec07a894712ba1dec2bb83911262) (q (ReplayFast.packedGroup 6 0xcac1a08349150e388454640c5811a279c062819514ee29f4031805b00be33a42bd834715062a2c53a82f707e9031653e806300b6025c02f816519d203141958a7702a233420b2ca7d00c6016c04b805f14f6326c6378165013e0cac655416594f601d434b8a8708b62a342418698818b29f4031805b00be33a42bd83410189018e0318a87150a025c0468ce313cd058664e85b519bd018e54284b7151a02344f3806315160cbc04b861d17062a0a032c2f100c9025e25b8a8d012e29e42248a85088605846d08a87064231845414161860215dc54140978886017c25b8a8d1c2e038c542808d13ce0cac0318a8b06862a1c04b8661035a17042dc4097831e1dac6d9408d811a2a340b08a850612025c20f416182fa29c42be8111865e0bbc2af408d94ea0ccc046870115090236184811114fe0c24229817d14e229d4046820c8223076c54540eb865605640b08a77035e29ea071c6690ae5033e0c780bf94fe07ec10d821d042211a453840bb832e15bc03340a9804e033c54280a90656068a054c0bf017602a453840bf817629c405f8a79022229fc0fd81651502033c5428391151203ac545805f193a16242b785d9034e038c0c68a7d0dd20a1432b8a8c831b065c0c640e3817e29e40718a7319a6090453d41a782fe0b4c033885c82cb02ec53880bf14f2080c08840eb817629c40678a85072a02a60548c9281c7033c54280bb14e2038c545833b0f7d038e0718a8d01d62a042a4801f0032017c0b28d09013d063608089e681d702fc53c80bb14e2080c075416581c62a3405d8a71019e2a141958345069616245438a8b0bda0a5c1ca868105ad03ae0b2811081c7033c54280bf14f2038c0e08a7c81c702ec53880bf14f203ac53f82031502033c542833d1956186c071844900be0a62075c0cf01d62a12071c0cf150a0cf405d8a7101522be205fc0e302ca009405f811082cb033c1978a8482af152468440e388ba038c0678a85151a03ae19e811081c7009414a40cf817629c4067816514f229fc1018a8101d6038c22181fb00be055c53e828504ee14dc22d85871519055e07580e30886055c4f38197017629c4067820308b22a020b2c46301c5055e184802700261962075c0e30666116c54640e3804e0b9405d8a7101520cac64980bb14e20cac1a38a8b0bc215ac013838f05c22a2417f830715060ab44f340cf819e02ec538832b18e9033e01382dd019e279c0ab8c0f0ae203aa067c1570b3a17f4181830714ea2a240678a7d0222038c35f40eb860203aa0abc0bb14e202a406d4111817631d453840bf83f6063205dc0bf017a009c49381a701762a1422a82e48177007c02f81a70da629e401380bb151a11240e08a7d0e6e279c67181568177007c0d3801900be027c0888a81017e02f44938165017629ec25980bd017e059401380250a8a137c0d5842b0476079424e843903a902ee01380bb017a02fc0d3892702ca11940888a8114e602a40d081bb0a922a2c2c285990b0106ee02f843b042e29fa0d3c1a7068607120d3c0bb14e60cac3698a790b0a16640d38a8d193a179c0548a871c4e2a2c1a38a8508920a5c0dd82d8834f02a40fe4111817629cc05481a70672166408881fd86960d142428a8a8223069c05f80bd124e059408841a3866a055e18f8a868223009c2d98111180e2a1a088c027034e16cc05d8a730da629e405e80bf08ca32ac2e283390b96166412d80a9004a24944938705096629ec29b854302ae098c0d184df1a0e044410281fd082a124c19245b3817629cc01383390b3202a45458581863e12167138a8688cb1194545833b090a2a12232c485150a301c19a8a868673069c05f80bd124e1614197832d150a2a1c2328638834f2a3419c86d314f2009c0d384490cc62a1219cca8d0886069e05d825b0da629e405e80250e0a29ec0ab83390346069c53f81ad090603d454389e70b02334c0ca856314ed1606013832b063d0ce62d98581067a0ce45428c1b150d1c1671a81aa8da7121c01281888d030bc436989e6872f38d41cb824c8cd300a4331c63905c22a1c1808d5c830f053c00a84430cc607ec0c38a790ca206144f38c890ad60ab46668a8314ee10fc18086fa8cc7009402f80ec8caf09dc29b84aa88d311a42e1856f04522a340938a85065e32722e1c927055a2a0c14f806105ce0bc4542846305c111a600280010066036c53b859d0b2e31942f684430c9e2a142348a8d04530ccc64e40cf819e14fc54240cf85ce033c2ea8a8a819f2a0c2028309019e279c54680350e71033e202834900b6075c184845b1922279c0538a83055a15c42d680cf00ea3014114814c8aef110c2bb40e38692017c39b80110ca102361c7833100be02346ec8c9302321a04539406385e20cf42c285e10b12303c2b585ed0cae170c2248a7918ca063c53b81fb0066018c3d48a71072a216407145c3867a16242f685e10ad60bc42e146578b1217b42f0856b05e2110c2e1ccdb0c9d16e63b5818b14f6053c33141af835e31aa0edcd27012f0a8c14d80c480bf025c4f3805f05ce024c53f810115121b3c17a8a82812f017c04b8a85013a0bec17b81db151103ae1568a8280bf017c04b872a80bf29d402f8a81027e04ec0a18a711b962a2c0758a89071e03742e1859c81d716e442e405f81d629d402f8a7102820fd4545405f80be) (ReplayFast.packedGroup 6 0xb601682f505f6298a016c02d17b102c626984db018900f6058882d040a210401e8817075613cc289865d0c3e101c41140cb82fa075201ec2051082205c279803d106a067461d850e807b02c441680cb0fce00f440481470e4a0f74069861307820b0201ec817019602c4416820510820da401e83e310450816058870883ff127437e41fd87ce06ba0e2c50105a6105c0bf844e819702c441680cb106a11e4309419d838a205a065c817033a210461d849501950676238883b046e11f405c87f913d20672065c0b1090220b201ec809102e0d6427980b1105a0ec43f385130b6e195432981470c0218242ff8e510736154c01e80cb065e17842c541db89e60ec428985b70caa194c30086090bfe39442a9803d0196163c68c41c5816220b41d583a9108211f43fc41c1882e38220ddc257195106be0a3827e83470d5c076419b882e1bfa0aac4e90d2102c60588411074202c40aa8e111076066c3fc83c7077e210440b880915e6309a0aac1a302aa21020d1c9e903361fe423b8471106a20ec0cec4e3082e12546058e0883370f14058840b07b2202423e884108e611e441d8e1d106906362758da482ab055440483d9016235fa0aac155056a0aec3fc84791069055642183d3102d02c60d788410162055463f880882ab02c41d08074816307040d78841034606ec0c686530c122fac32d85bb0caa12ec0eb84e107c21d5c0aa81c507de30ec4118843102e0d742778c5307360e7419e80b082ab1d5c0e081af1082068c0dd818d0ca618245f5865b0b76195425d81d709c20f8419583ed102e30ec411884309e60d74629839b073a02c60ed883b088a112416a8649033a066c05881ff006605542ac859501b5076e2218e1e838b1d5c0e081af1082068c0dd818d0cbe177c32986090caa189425d81d707c21adc35c8c3119ce1f9c3cc827d038a27a4421889703b611b4152883483b7210442184ef0eae0f8441d868f094a20d423c87f9193a165c40b8c4f05a60d8406d839e838b096c30481af108213841f085d10a9a38a461d8823102e20ec27687d306ba0e6c263839c838306bc42081a30376063432f85df09760f8435b86b905a2210c1f783ed1862339c3f387990eae215c12d85d11c5220ec3e98239031e05fc5c941bb835e21041f084a10382104c1d081bb0382104c1d081af10820f842568823102e20ec1ae818d0ca6182462783c50ff107060d7884107c20f644048823102e0e9c0c686550c021844728832110cd06ee1688842835f11f43fc81af08ee20d20d7c81708e220ec169841709fa3824311862f089e1d5c0bf83570fa5069e29784128347205c61d852f091a068c42084f31a061fe41d688d6834714bc225418d9402205a0c3c4e309ca21da0c2c4171cb50606618800482fb05dc0bd849d198d05e618682c48287050c2a48ce482cb0cbc107416388ba063a0b0c50907da12c42a54151854e0b7209cc7f505761fb2071c75f01c60ad43b140eb836a06c45af40e385761d7a067c2f90ce634ca05ac0b5022d031615382e0817f1d0c47840a9815202fc5148195166502fe0cc8193144d02a65968a25032e2caa04bc49d1a85024640f874f0f221a3c410408d89e6203a03ac3d90825019e72c824480c7093c144405f8a660a22016c13305ee29aa003c3a71bcd001612b828a800708e428e810480030004197872a8003001c0008a79052200b4538808d13ce06240c78463150a10a410740018002000c04a808d13ce1784645856b006a019c02f8063150500060168a710006025404689e70bc232742b585e7055a01d45418005000215740bf864f04462a1203ac003012a02344f382ad00c22a0c17d806385e22a246b48a84800f00b45388003012a02344f38a8100c629e4101800680c7018c04689e718ce29dc01980cf0312058c2308c9d0ade170a034c2030301018e0318a79011a02fc4f3406383f600b45388003012a02344f380078bc232742ae856b0b6a000400382ad00c2061454182f108863244542405f85f6019a016c063005a2a14054805f01da01a40fd807514f202442248702812302344f38d4b14ee2e0c541857b02c229ea03ac0a900be121c076402d844e00b4031c06314f900b604689e715120bec054805f01da000c04a8091011e249c085821f04261cc46c482a70ad6061c015802d00c1018e046800303ae029a001c07500c6025c53c808d13ce065c0018a83006a0bdc2c1400380ea0314542829b0006327205dc2e71811000e05d80c5150a0b842218002817702344f38063012e29e417380ba800701d4031809714f202344f38197000501d61988a8b00c6025c53c808d13ce065c07183b515020314542805b06660cb45468a8700ea3012071c0a900be01a407640c5812e29e4197808d13ce0bc403181970bc204e204bc063011a279c02f80c5150a0cbc04b844308ba2a3407180eb033229dc53f85f70b4a12ac54085391516338c543834319b903ae04689e700ca00b400280350066193c5418a770bd610fc0ac85cd19ee05e2071c08d13ce15ac2f2835e812f018c04689e700be319453b8199031603ac70b406394fa018c04b8a79018b118c071409794fa018c02d805f02a2025c19680c4812f29f43818a7d02a2018c02d805f012e03165438075013d025e53e8097018a388453d4151818a29ec53e8063012e))) (q (ReplayFast.packedGroup 6 0x290c1748a44889f0bdc1788b96888b294c1748a54885f10bc675444385f60bbc52c443b9a5a37447444439862e1df2217c6d7148d10a65158a3084df00f4137849109c232bc32a8c350a2909be137803c874f1b940ea405b874e016a213c41b09461bfa1d8c49d1bed0eae3728d5903a90a661d887ff0756200a137c49109ea39ea102c74702da1e220acc26f040900fe0ac803e8443088414c44238a4635da01fc015007d091e60e82468273135409c418d893a06321d8c3b11c85107e026812e827f050409f854e800b024c1368097000a04f425a8550881b1b2436a86cb16390e161c281cc824b049425940a9827a02a2203c4f309e220521e9c0a31a7d0eb60a0822e86a30f6c6154325864a0d421cec49100790e6e24c878a870b318c0e8437387c623aa1b7c76b18ca07321b6c52f1a050d9627584de86a31d9c1d58768849b073412681d085a31b741c2426b84d632a2158c52118b50a46206856884ff12542934257891e108a02cc3e504fd001e003825718ae0162140c2691572033409e85f3041d08160f88141027a0e5c11740c989c6378a02cc0070192081414387f500b21fcc38e87d909c630ec0a385270bbe0a043a481d90f15081612b8007078601d2064c257000e12740ff8251031a03243fa87d909c6094424e8c3b0e3a1fcc150864d04b630f425084b70846081212bc2570ff50a1e0ff816684af095c064c4950191095e61d80890fdd08ae311863706d9081e103832306422af2103cbbd064e2b020c3c225045504e626c84dd05a1033613480cd157102a6371811703f22b8a003c0070fd902262798e7880ef028c04440078152001c3fa81871876125432386270c0604e42388076827304e46ce419d86b2081a006c00d03390606006818082a700340a94247801a22a2092c00d024904d60068134844b00343b041db801a2fca0c1c00d19cd05260068c0482670034618409f801a027a015c00d0055046e0068364819b31b42a640c98922223a054c00708e20d5c05487f5058a125406483e1019a0d641ad887a819b0aec06683730c0a18a46ce87f6819b063c3e287f70fe21d240bf8d9d166e188c08d8bf081930f1c20840a9800e130c38e409b8c621bfa003c7fb0fea061c61d84950c8e180c00387ee81331ccc0444077911227fc43f405b8522360a02cc497091e1e8202bc00d025232e202ac255051d006e43c82bb1121003e72d8c971bcd0036006800f046e003c20f80771c7e147a007c68b001e2ada00cc6551b9a00f2007c39d00320034118800f0d6609e400d86bb0d521a8c35783b10a2e195432e86010c3e0ac4355860f07c6101c08d81da8037016c02a83c11c320e041894019873a1aec00c84510782003404d822506a2144c32a860100ae015408180c701321aa200cc2470d65003e007839d001a01dc04d84eb049e1504709400f873a1acc0668019001e003403b809b00360164118818305ce02a435586bb0d52146432986090cb618d432a860109e60d641b78dab07361a8c01a8293055a0324197856b0ade2e0c2aa841d04521bfa054c00d04f21a2434186850a3204cc32a86011b5600c40a44059801a016402a83e10a9e0a1420180a88033006c1ce8257001a003c07f807701360a1c294853100320a145f1854c850f016402a8287075a14d44858913079f064c48643ad849e0032143c00d00b6016402b8055050e0a1448b8903121a241448d838f840602ac197855c803314c400682690515003e066805700aa006400789ec84af033412b4183879e060a130c5d304c1095e02b80550032003c1d640cd873a026c214838f01fe0f4c0068257019a04da00dc00f0036109c0ba4429801a095c02c8055001e006c21485351ac2263c48a8195134910a600682570971109e0068255001e006c6b08694883f0f1c2284415859e021a1e9c00d077f09a42f940999bda02621ddc32f05ad0ed624f86fc801b0ed40068d0501350ed655b839d86c20e72006c00d156d0eb606a8104873b0f141c7c479085d0036688800c86df0e9c2b2838e84ef125439a400d801a1aa455b805700aa0f04084400d801a1aec13b86b3156e0f1422842778d560d641d88a010caa1804516836e82670d442db40998bfe1bb2006c05900ae0034099853d084d0036352809908fa0e7413b83ad08e2003412e8d34801b003402c86db1b5e1a321d6c47d0d810e7e282851e873b357c601438f874e39421b0c3d907750d7e12184de86a313cc27a86c2868b2d8428e8b66867b367c18a433b808201b208fc7e1023e048408d8a928673010c632815919b10cde1288244864b0e9c1d88770863f0ccc1aa4307808605ea17fc2350a0e380a126c04902f5019e033824c80d3080c2c6806880170bc400542f98c86239a172c26905b7093c12242d98eb605b43ce42d590a21eec24988f485a3054423542c189c61bda158c3b11bd90aa65b68ba703262e3a153c239020d072e03781ca854b009c00b80d4853302f442942958e86237a148c4951689033e01a80ce84fb10b415840b1899a02c2131c32f0a1908ee0de8c46844f029416d413183c604c210fc3c50e1508761c6835084271274109421b80aa0aa210bc4950b7d084e12a83368423123c3d9420f849e2c92106c17702f6056c245419d809a31220bec04b053a0b22099c4d50bdd00b601682ef0265) (q (ReplayFast.packedGroup 6 0x55c1c68b910646301c5c64157805e05362b880b58c1a0edc2028b3480f70dfc5c4803301a6014669f85de807301b451f400d9bbe0032019c5f7166a00cc5c48039147e0ab42b885ad00a200cc5c485cd007228fc15685750bfa15c42d68b3500f62ac40518b81182e0ff418f814d172609ec0ab407b966a024c05a40518b96052a01cc0330bd62e22019cb35006628fc05280a1008a2e045588039171e1b145c5832f00a201ec07e8af1025e00dc0d8856080f72cd40198a3f008a02845588039171e014418680a51702088c2e681f3044208fc5838b270b3e01ea0f9cb81166a2e1c146872c80a3046408e8121164e2bc41bf8a0a807300cc51f80a115622cd404980b5006628fc0508ab100a2017401c4051966a10140198a3f01422ac40528b811a62014402ec323053a2e3201cc0a11562088c26b84dd011e269401c803716ae2bc405b821a806701740f98033021102d609080b480671b145c5860f01460cbc0258c6900ba088c019815d1b8507ce02e85cd03e62bc408580310d8a180c03041f38446024c05e80ed03e62cd40798e25171e2e3419682a280a3088c04781b516ae01440ed41b18446136c26b84dd134a06c41af8b7e8447088c5c5832f08aa2e3c3048a3f05462cd20abc157170d0a8e2f0859084470a8c5c4809504450a8e22a8b8f0c1228fc2ff8ab1166a10142fb85cd0c020ab42ba85fd063e0c845c98b8d0546116c69740b5816a2bc2304c0a1156217dc2f586088c530e4430fc0ef160d184e1938b8888ab17dc22a860f95620c9c304cb890c0b0c8c30e8b8c8b970ff460b445588aa2e2c2e680a1014628fc3008b890c0a00cc030803115e20c2c2e5460588aa180e67c8b8a8c03028451f8b8b0b9a00d467c806088ab17dc04a89a5060a115469645ff8bde02541938e2b171117de5c88b350b9a0fd2019ca3f0c4200cc5ab45ef86462e322e6c09505ce17345c782f505de2e2468f8b8a8b9b173404a85ef1ad22e222f7c2f7147e17ae05085df864e2ac22ecc321171917362328b8b05d22e2405085cd1561174e07b8b068b9b02541918e2b171901ee0228323171a0a7403d82c706fe2bc203dc2c900f610fc5ab40b58232047405a8b268b970dfc2e145918bea16422e2c52110d5116622c800689ff13fc27b88548b8710fc162421d871a08721dcc50b04dd0bae0188d48843b0bac10e85e90c1a0ee21e8c35d07a117063ac86b50f3516fe0f883368b77138c3fa445f88be0bec1778a3a8b7311a4222827b096116de23c849b0b6e11046ac84ba8b6f300425d45b5912622642518894840b08143f145738ae61d222d9c8d9109605fc3be45a58df637122ccc45b1ba1165623b80068b1f358c0af458d805a146c062411b82360e1a2c5cacb16ee06d45d745898a0e147a2c3cd2d1ba2152a2c1c2e1178907d60fa8c328b030b8c6e8881c897f106c25f446180ca077417585da884b118417882f717b505c624f842502e211022bbc3e70aed0f461f183d087f731f433083fa807f126c141803f031515f620d83d08af7106c211457789f21b9c2188b22830f010c07b81868ae705b43c5456587ce13e46d885688abf1d3c0b687908abb3134503455585720eba13bc4e304ed154e1ac83a50e7d0ebe1d784f705a60f9c36c4541905e2854405453d96e20bc422945198a16146229cc2c1007914c60d486ea8a3309c434f41cb80e6072a280c0450595045608a824a897b0b741a38e0a801b0034203c02916c90e8e24b83a2811b09bc203839d01120232203c40709ea234a046c39d108e101c27a84e1118222f429186651cf218dc25e808c897f0fa429841b780f206da203c4bf092a09bc138803d0a4639e42e88406897f12544238518811b12fc28584e1011a0c5c6398bfa8017065c197800a84d71404137824f04d514c61ae83d08a4f247c4de81991335140628084f51072125428cc9e9161239e228bc25503c6321a289c025022d143e684841089eb11b427a450d89e613c437a422585860afc1ba850b09d2089421b84de8a030e7442344f5873a30ec2038e7889170dc42458a3a89db3184155834c89cb14cc0ea401d88f20072263c2b50db1029e25b80a689730c9c1908aae89170dc4522819314a9029e0538134845708ac7264057893a151c2a4805681bf037c08b420b8326082a1d1c16d0529026e20c8433013509de15d8276864b0c943c0877707461db2242c0ed0209111624284448037122c00d444d89c63032032c6d10d9a0002019c03300c906be20b844c83571b9c25184330ced05a61f281ae827704ec0b481aa896b138c39a41ab91de06ac05a413b849604ec05a44b193ea0bdc50641ab835604ea255c895062e221a09dc2450276092a252c3a50e5d12663cf8556892722bc45684a3116112363e081cc89170adc15a88aa852b138c6b240bf8e8602fc14a83e3118d121e21f847e823f047c4f5443988721e0a234c48705ee11a2243ca5d05e22f3a242c2f705e22ea2206c49b084a110208fc11f032a1032234c2e914bd110e221846888cb119451f442188420bdc1748a1c89072e7c1748b988903005c1704469978a0bc452d446585e22e2a230ca6705d229b216dc28503560b6a22fca3d05e22dda22cc2c5005911461788b6a889f113c228445588be05420dcc1b9183d114e51d82e914710cf619e8e4c88a3) (ReplayFast.packedGroup 6 0x19d42088e0b01fa04040748bff184a024c37080e70e4d03a603b84110202126c3da80d301c31b9410340d39ab601de23b84f500ee0f84412846d107a20641ae857d007901de03b846d07c211dc35e850d0a2a1954308803d0d5a1b1c358407781a6042427a8477093611b441e84791aea34b407083ed07de060c087841300ee11240048283031e089401f4077893613a45e184c100ee03a2087c46d08f234b441e83db07b201dc01f800908922f0c074c323157d038623684791a5a034c08484f5021e11dc41e83e10b6a038416983fb01d20f642048493074a2f12069c10f09ea11dc33a823908da20f423c83e1023209c42da80d309250466250846d021e13d423b8675047220f423c8e29092616d41f080d381a6038416983a5098d043e23b810909ea043c23687aa821f0fb41f781328213128439d40f3807a128c42240e181c22312058c7b5069a13b4058844081c3106c06988c70f8e12442518e0681a713dc27e88c680cb077417a8064819f1a9c3a240bb85b220e2059c5c1131d02be17e8793028e0812042c4a10455019e13881f100cd01ee0bf800880c311f403680130082214c083405d86023182028c74d02da1e3a019c4f109fd00c61a58d2080132cd40048af1006602bc0678403156202ec5c48d670232052c2d5859700622e2c02e807a8063033c55880bb171200cc6b3804b010e09640188085171a0a6c02882c907ba055202ecb8b00ba1194177806080bb02145c682970ade179c0048af1077601743d38a3e806302145c68e0101a62e2c17380cf156202bc201800915e200cc1818a3f016600c2069c2e7019e2ac40578085171a00cc14b80bb17120c2c5c7838d077617a42d680b30cd5017602e80ae80c303dc5c74031806234ac03040af810a2e3419680ae816704646b340af815e2e3c0048af1080a02cc1758a3e816702145c68e01061e033c06940af972202bc07080b3019e1194069c6e5156102ce5c880af1716002457880b3147e00c4030856b010a2e3419a85e0816702cc06940e18616034e5c480bb810a1762057c085171a1b147004085966a02145c48ca306820d0c5c58b9105d20fd204bc2e9065e06fc1ca859d0bda34da042c00915e2021404b8ab0810b02bc185804b006602146a9829d058e0ed40be40af815e35d45c840af971e0ffc05d8b35029616bc2fe80af0ba902ee0698ab1017604640e740d380122bc404bc0971669033e0048af1012f048404b40bb971e00245788a3f006216c205ac3d9058902be17780bb1715025e30985ef016a02ec04b8b8f166a10140578a3f0606302205ac097171e2e2c59a84050a7e24042fd40978c26025c059c033061a1b3a04bca3f064e2e2404b802f0aea0c8c2fe8b8d016618745c840b38baa2cd204bc465017617ba03dcb07015606fa02ec38d072a174c5c7405186460b1c0258ab0808f0bdc6a382ac806b368c152400980a22e2c01a8b8f008e00cc19782ef00ba17e42fa856f1a7e2ac40178a3f01de2c1c1c8800880bb01445c58035171e14fc59a405180a22ac4191814c80a300cc0238d3e806b00d40288b8906fe01445c480470066359c10c805d156100d61e2803480a30144023c9a5006a01ec5588033008e105203dc03502320ff41938b8900f628fc59a8097015f34ac017409787b6104c70586c508c901ee59a8035064e2e2407e8b8f02320ff4208807b17160bbc197861f02960e4400485a680f70c0c69440398532150201ac097171200d45c7803905ce2cd403d830301de2e2c5838391065e00242fa853e801317942c982d70012037203dc0af1722025c5c4807b01a61814558407b947e2cd40578b91012e2e2401a8b8f00720b9c08c8605156219ac2d685710d3a2d5c08480b3015e2e4404b8b8900f600cc4d2812b045a190421f823b02ee163c69c824c815f2cd40708038812f00d45c780b517222cd40578b0701de28fc04b80ce815f03cc59380af012e32da079c0510246177a05acb35055e00d401c80b5160e03bc60a8312816b02d402840d3806634fa05ac035171e046433585a90b420c9c5588123164e02bc0874035807200d41828b8a812f0464028403580720c2c0798b0701fa28fc19780331346269c5c48035055a0a4c5c1856b0ada15bc2c983271562025c59381231a7d025e0b28393073202bc65e855903da107411485e280a300cc0284039812e00cc01c8d3f0bbe2e2204bc0b500722e242ef80330256048c096809719c102d605a807b079502d65c7807b10e600e45c48033180602d419d8321171a0d0c3cf83f8816b2e442888b8f00722e240198b35080208742388b8b05c20b8c28f8017013a141c0368556807300cc02780b51716034c5c7815717220e3401c415781a601ec5c78873016a2e2c17787ef0c52162424c40d380f60f2c23b82c480731fbc1798038816b01ec0278d1c80f701ec0698109016a00cc19d40d380f62e3c06982fb01de28fa069c07b171e02d40ab8b8b182a2e441ff80d318122e345c8888119020f320abc07b171e0bbc05a8b35080a1fca05ac07b171e055c5c481b117160c4c31480b483630c840a6cc1b171902d603d815717120b9c5c78369016a2e2c1848a3f029a0ab205ac15717120b9c03d8b8f06d2098c05a85e882af0b9c03d8b8f06d200cc1bd82bd061e0c0451f8b8b02ae2ac41008d3e82af)))) (q (q (ReplayFast.packedGroup 6 0x22c03d803f090e13d441e806f033e06cc0298d53011e12ec60b818f094202240df854e836711b424d8581090e13d401f87fb107a1e6c08c881905a60ea42c5408f89ea1fec40c82d309161d62037c83d090e0084039806f011e1b7c34d86a10df2062c5ff82d306e206ca0cfc07b09d210dc1ba84df057e0b0c0ed408b80f6036401f84b70cc231f41f9854a81131fbc61d839b0112055441e407b81b21a4c24d850909a611e42c0850b0a0608e413784d5007e022c2848503107a142c2508543031e055403d800905a608845e3408b893611e42c0823904de16dc0cf843f0712022c0f6419f907a067c5e18bcb089202720cfc83d0f8e12ac21c82d316d629640ca809c82ab1fbc44a841b0429036601f80d909aa137410e411f823e176c4f581dd05e61d2206cc0d9086e0b0c15f84e9033e137c0aa824f04d2091a0cfc19f01b2126c274850b03b2083c7098dbb06fa04120ecc4370b6e35642a2828d05160404305419f8936036427483811c25036601f849b0be203620abc3631a2d036617284d70501016e3ca878d00b61e3a069c07b107902461e1805e800f10b406c817708e2157c048853702ae03643b28c7d0cc2001c0cf81d9013e029406941d98a3a027c052845e833f14dc00382e7087502460ab80d90a6e001c21684710fbe1e440bb855f01221d3c31681d90b7a067c17d834482af017c0ab826d187a12dc124415782ae079c72242498a3a0a320abc2690492055a11dc26d0be508ce28e842e81b314dc11980d9046e140c094849d000e0b9c21684e7078e0ef4128847107b20ec421d84590306038211bc3ef0a3a1042119c537000e08b61a9811881c31b9403040d99886036429b800705ce10b4162847108760384217422b8a3a0022003c827011a08ac003847d104908ae23c8595110d08961008306844723843bf817f1099088641e85b302560f8c03dc84900f61dda10ecab9019a093c378421b807e285a10cc4910576349468d40798e4e01e43cd4215910e22541e8888c841b138c13f4207878e017a02dc4f300b5054e24e81528403331c0ea41f384ba19c20f6c239040d071629e82f708a5051e3ae8713028e1e020dfc215088506e6298816682bb105c1d1415b929a14d206fc15d02b6037c61141b19a4e11d46974157826a30f2058cb7705d22dca031c43d02ad0146028881280bf08dc02f406183aa010c106405f80c611dc02f88130e9a08cc3e48c03103601843c780b10079018612a81e3093a00f4251809a80bf11f4030874900be0d4c084406180c2148423e847700c60e7c119805f02120f9c0d88177031e06e420b81c5075206fc0bf87870d4e125c14a41c587461e2a0dfcba516b634b4501857283731f3c3fa817f05a60ea45cf8d2d174906c61f3825503c6127401e857703561fd2030c063073e300c11980610fad05f657582f515dd018e1cf817d00c619d4403417d873e05f423b883282fb0e7c0be8c03107e12542718109049e15920bec39f1029018e1cf881502fa0e7c601883f00be04246d3825b00c5017e11984110932112c601823300bd05f61278289049e031c119817d021501860bf809c80bf017c287806082fb0a3c052806082db0524145416588b6349c7444157893a05da09cc4cf0271055603981da829b13cc1d9405787de015a0a5c30f075504ee26d813a8267226444a883d097e221a096c687022d04ae29d884e824710fc6b38212823b0df416241198212043e046882e82130064238882a81fb128c01e40ad84b616fa00cc019021e03f43e6803d083604244148e090c4618bc0568750821311dc00c40fd803211dc01e841b003220a407e88031cb618ac3038109021f11f43f9410990062bfc40840fd85fe0062073c4911bd5006641784e100323a02069c451146d02c63478da9084d02b60e28810813b063c0044077904a2064363803c803b11dc00e403f89ea00fa023c4a3084e10c4660403f88ee11b441e803f008e0b4c40c404788ee034c3fd403f80ee00fc0568e0b08da034c6d082e118c2005c3dc820708da034c01f8077015a0b84705849b008e0b8c0588029002e32d423b81b9013a009c20785330472328469e40ad8e76011e0698598807f01dc01f832b19460cb4233403f88ee11b427a883d01fa039c0698077007e12dc2088047095610e40848445015a10bc22780f901fe065c0bf8a1d034a2822056c46d1a1e02b40c54109887e32c40c5848a808f039c01f84b70936286423683fd175a29a4023812317ae2e7421f8197191a2dd201fc0fd08da01dc24d83fd081e12ec01f810f021204645ce804705562e5a08cc119087e0aac63d8b7482330ff408c8047169504661fe804707fa2f5c3da831d194634e4013809d158e1b8464f811d16510426087849b0976039c53487b5055634e40848a62821f126c25d80771c16039c0878323064227dc53180a31acd043e23b84f50872034c25580fd08da00fc0738077021e10945d0843f032a2de2087c0fd08da00fc069847709ea12ac21c8119107a0ff408741199746065417b8b7b087e2f72087c4770f8e32ac2c2861b0c32043c08c4123993a15bc66a8c6516e9046646d84a307d5043e1f483170951042619389f681fb01dc46440e990a6361a073c0d300ee126c37280e7087e30042088a190202081a073c47709ea034c3728077081e) (q (ReplayFast.packedGroup 6 0xc4402d89c508b634b4207405b80161c2c188809b09d213ac1748179138500ee17a809a8017002c01785290976050c295800b005e14a425d834b010e00ec268852d09ce0a2c68183f307e205040378715047226e44e0805b001102760178529097500ee01d808705ce00bc274852d09d614a425d84731a1e062c3b581cd002a00a404c890b132e0cbc64e856f059a216a04cc4e909ce034a01dc087005e0c0418284730a5212ec27484e709d602b40938639080e00ec04c870b064902664ea832113b9021e04380991236026c42f82e91231021e0438099805e14a4053408781360bdc04d84e909d60b1404c400b8016021c04e82e7014602cc4b489670616258c15685750bfa17544ac40b38146027417380b3061603e44e189cb12fe175c15640b38146027417380871392278419880f1131225541aa8cd70f4d028e0058087120a15e448f409d810e00bc29484bb0a56139c2758599013a171c48f409d813614ac27384eb0b8e1eb204cc9d105e22462007c45b08fd002e01785290976128404c816b0016023427384e9117e23143e3833c801700bc29484bb09d2026420380ad02ee06b4687808709ce13ac04e8921137e276c4d881970016023422380a3001e1db204ec395013902b61a481c8813b00bc4dd891b13560cc467a4099810e00bc29484bb09d214b42738099013a00ec22e876b024e0734069899d072a265a04ec0d709ce13ac04e80a3011a03643b640a389d21d4a04ec02f0a5212ec25084e9095a11cc22e809b0ea6139c275809d0eda154c3c1409d89961344275826f045e096c322876f029a1e1204cc02f0a5212ec27484e709d60264256847308ba026c01d87730eee1d9c3ba8779057213bc2d1409989ce02640468776813300bc27384e908fe021c29484bb0a5a00ec3b58127039a0264185809d133a265c4ca8331193a179c131409d89d2014204cc02f0a4d021e29583a108161e8a041c3ff0231016e6798960807700ec02d890b032e262a02dc199079d00ee0178913131a06544d0402f896e00bc27484e708fe016c27484cd0996139c01d8177010611ac04380d31215021e2748177005e139c05288310dca01b400b82dd01ca198413585c0810700bc01d84630106029411381e904d608c4059408389d2016c017809b09d6246c174870c80b700bc04384e909ce13ac01d817701060b14072805b0b81021e27481ad02ee027200dc08d0035020e01784e909ce12dc23f80a3005e026c27484cd099613ac17882f705f6021c50f846b0106012c1658cc30052271414281bb0311021e051802f09ce13ac294866d13aa021c04c83cb002e12f204ec1ad005e139c27584e9058a02342e0801b132900be017826b013a00bc118803b0165027604e8473031d027607b852b09d2340c0568305007605dc25b82e7013a245400489c5139a263c0ca867e813b00bc07b852b1a0602b401d82e7050a03e413584e902ee139c2e0809d1316264c101895a815b00ec25b87a3015903de017803b01fe14ac681830901ed03fe13580b281ef00bc14280f5062203ec3d180db92ce26bc4e789d9071e2552017c4e705ce13a401d84b702ee07a466180a5005e034e04685c0805f242c497899f005e15bc114409d89d2139c0bb85c10166242c07f80f9013902ce27484e702ee02ca056c4e902ee266c4d7891f13c60ccc63d409d92b6156c4a2409b813611c43fb803d01a61d2431880ad013a109c3e240d3813611dc3fa84e3187639f2056c09d09ee034c04d84770fea16ec20b80db007a123c21182b1034202b206dc0fd013b02743fe40d3813611dc61d87f50e9205743c5409d8b2a026e04687fa80f308ac5cf4005813a140c285826f0a1220f406d803901a6135c3ea86bd106e209401e800501ee01e412a871703c6128404d875880f30c5c03c8219021a115a07bc03d106e20642a9836d0ff5001626583511c1600142a383ed03010276281850b04de142441e823900f6027206dc03f0071034e28183b9101500e61dc80388117105c20d88f4807300e4281880b0a06206408c8509107a022c069883681b320f4069c417001d00e62818038814f166425d406f8a1601ba00cc46d08ee13d441e803f003211dc27a808b88f23952044c7bd1acd01ee3ac817f0fa9007638b807b087e084c1df801d08da127c3de812280f711e4729849f077e007412a8de5007e13a40b8807b020203ec372821302e614d408d83de80f711e4045849f03c60efc2368089007e37440f18279035a11142f983f700f61092047c6e50425022e1df847708da11e425087ef09ea04ca044cb3d096501ee0a281de80e308e4069406f84ea0eb47074067807e142c0388e1504e205647148c17026900c623c808b08ee01ec06c849b007e13a423685810d2601bc0ab808f0ac612ec63284a10be20224053815f006200b40298bf70126019c0f640319bd20ddc01880530202061c0f640318aba10bc07c82390842070c0fd81a50062051421240a79bd214dc0ba864b0092010c016855d085e03e411c80a7084207ec13a80ab01b611a42dc8260811f126c23680d90b021a4c037808b08ee00fc27a8441081a20f426c8389011e12ec07b84a102a903de0c5813b00a603dc08084c903d904ee0e28445089e12c40c98146811f13641c48383070e14cc09d406f81b2126c236858108ee) (ReplayFast.packedGroup 6 0x22029c2b70581006e01e85230036026c00c808d012e106415b80c880931f6c150809c8067106424785230899006e00c81a904a21274024801b037a05ec02680528037012403c8251093a075403f801b04a2006404680330079006e139801a809311cc3b580f9003235040468073034201e4128800f093a021c04882730976012409a816b00aa0212043c03d091e03cc2bd4085807a02342478d410a46096c13882390162002431080ff0542029a03cc251000e149401f808d031a00f4080841901ee0322019c0bf0065012601e849d0032023404284ba8067127423980f9035602da00ec49d0195006e12c8df502a5003e00e803300c2006c00780a3093a09540f1807902620744024817b0d0e037a03cc1e3093a12ec250801d011a0684108803c801f00cc03c8061003a078c24e82c50796003a03cc255003a127403c808e801f12ec007805680c3145c12a818d0066078c00e849d0be612ec23f84ad08b6021c1fb825501c2099c04d80bf084a0df41c0867b090900ce019803c80ab028403040338e2e078c23980331c8a1c1a019c4730be6078c02a8231003a02342508255093a03e421986311bca0494257803300f606ba088ce090135042601e80191a82036400380bf19f901de003803d00ee02dc30a861709f20c5c31e867d188236dc24441058032025a046c08d106d009e046802681170234045407b811a01ea038c08d00e10406046821a80ef023403b40ff811a04aa079c08d01e503e6046883c81ef02343db40f1811a0c6a05fc08d017d03be04682d481d7023447e40e5811a2dba06dc08d113d0366046881881af02343f440c7811a1f5205ec08d101502de0468844816702343cd40b1811a1c9a056c08d0eb1029e046875c813b02343974097811a285a03ec50b04e2383c0ac85d103e238d400c86e30166045a03cc6e518020892037c2e70a060b4c1d4858700f1014e0e88241025d00de1d2809a806b0d4c04d40278ba2153c2a6883d07c212842be4023856a026a000c3c7000211f423b80b4800311f4000401f856e026a000c001180608dc20884c300ae06c42cc8027006a068c08240018046300c000850307fa007c184809b0dca03ec2cc8587181230f40b0846f02ca027400b823f047a0c6403282fd02fa194417e80ad16c62aac59780eb006e34c200fc4130a660f6c208807d00de007c1f6800100a6069c60182370a06027c07d80a5016212ec2a480a680df0004037847705f901be011806f012d02c6230809680fb11f403e40ad85fa12e203ec413180608dc37083db0002014c011809b01f6118423b82fd00df02c417782f516e1008e000847702ed0006011800100de101c0d880ad1d1101be237847b0875008e0118001078e015c21f809705ce169202bc02d0626026a011c001078e140c021841307b2031471d401189060bbc17a8b96800300040f280010a060f1c601823708ee11c423e81290306008c2c3809b002201b401640018002035c2254001878e300c0e582370002027c1f6841080030f1c60181cb089608dc2978533039a0f6c02b80011902068c01280bd0e09000622583db07b2073c1e3847100fa0004082405780ae1042000c411180608dc0e7850302de0a941ab80b71a5e031c04d806f0001035e29784e4816b02d420940359d120fb421d816508c6347c09c8034818f11ec02f83131a26068c1598002800300042c640c58002163a059c00103e902ae000825e801b000400640a980020312053c0010151028e00082ce813b00040a8408780021772037c0011a9d01ae000829e80b7000426f4047802a005c215400780d6001c02d806e800f011c03787cb06ae01bc0038827010e0a1c400809d08e2208204ec52104ed011e3a7806f000e209c04e804700790276410847100dd025e23e809a810f021c01f881f010e01ac04b808d09c620941ab83c7000e1f2c23888271042148412e84fb04ee0a441ec8800812f0234043809708ee125440f4097892a025a04cc2b90135025e01f88d4812300041de408780de11dc40f8007010e1f2c413806b02321c840fe880e810f01bc23b881f000e209c08c82ff08e211f44008821101e155404d406b80d61f7a037c08d104901ae035826b104901ae02f83c708fa026c0488109101e200423b8471103e208400382b9075e209a02dc477103d00be2718495041a2ff406484350ace1314105400b85760f52000c09d0016016c00080f5020200bc184830f0b36021c037896713aa27840558096805f002c02d85290a5a026427481770086358407d802f040203d40508ddf0672000426584d1029208bc03540998002002c1888087011a026438880c70002016c005802f09d214b4273852913360c2418789d913aa17040ea80a101ea259c055809713c2052406d845d06dd026602d808700df002c080806e810f000410f87a28003002c017852d0a52021c1d38000810f1d04005400180161b94005805b01f6040404d808d0a5614b427384eb026e021c000809912f624bc4cd8121094a1dea000c02f128a252c0da8000810f139c3cd406b801601ac02d80f5020200bc29684e7054e1ebc0b6406f81f6255202dc05b00de002c18789c30622272418489c50a5614b4275852912fe1014401836b02b603bc088896080df01bc2cc89c480df026c42f82e91385016e005852b0e16))) (q (ReplayFast.packedGroup 6 0x3c005407780ee002a01ec03d10d101fe01e820480fb300c005407b807a0ca203cc03d1ad901ce11a800a80e3141c005406b8a0a002a033c03d0fb5019601e87e480c300f43a3405f807a1f8a02dc03d0fd5016601e87c2809f147c005404d8792002a025c3c70015012600d867500a500fe27b84f9102900f6005847d0016081c029401f801611c41714003801611f400585330a5e007c23b803f0a3e1354001803d05920e04203814b021500fe00584770092007c1ee851b009600f42d2803e8097002c23884dd0152002c1bc800707b200141f882ff07ba017c02587dd10361f240b4871e80970f8c0088b4f008e2f92024c3d90231007e00f800b0096001c1ec800507e20f7402f82ff0a5e11c423b858102ee012402c8b7900622df2024c3e50091012e005800707b200141f882ff08e211dc0c7822302ee1e4c17c8b5c803f001424a800b085a0f7402f82ff000e14941ec8059003e10d2020c471001500fe0058471000a14bc01e808900160bfc001803d08e214bc299848d0ed60f6400283f108ee0e0402f851b08fa052c02e82c900d608f4121811f00e100f600d8da300a5006e23e800a8007002c23e800b002e000c1c38041003611c4170400380160b44025804507b20f741c0803d0a3e017c17f803f00050126292807307c600cc460403f801600141f8805f05da36ec0338070807b002c28d810a8037013c02b400b801600fc02984790017016c00580b3011a138c04b8049003614840264033892a019200dc0d7003600f40308032803711b400d4065803e12d200dc019007a018400280f901de03ac01e8061003500f600280b70a4200f457681050cce02f430380d9023227fc1ac808d08f2019201ec03d01790136058864d0b92013203bc429006228ba039c81507d20dca038c0050e52046438d81f30e31016610287930176033c057805880df007452c406783ba00744f5403d801602cc01f808d007a0f5c0034065817a0414439802280b7016c046800b04fa0e8418c405b8016059a011c0231b35014e01a8118809b06dc0564049800a02da023c2e9013500e61a7809a80630bbc04d402d85e2026a013c2f70135007617d809a80270b4c04d40118752026a007c47700a500360c98e30801700f42918019011a350424784190c9a18f400581a101ce001a005c005001e3504291808d091e191c20c80d7016e002c128824503d607c406384fb04ba18fc0038005016e0944445835b0232063405e4005803a00440098005000211dc23e8287058a0034040807f087600b200ec01100020a1c00284770a060034379801d002e0344023812f02260d9c391823f00b500760088253000a11dc0098001050e11f4162800d013600740f2806d0876009a00dc08d082e034c14a4005802200041298287000a004c24e801900160234072854d007a025c25084b704ae2bb43264013802200040b340118026012404d801b00720044006800101f211fc11c8031000a063c0388587079621cc1324013809a012404d8013003600340008477031e04643e7883302fe01bc409404d8092026c15b85388093006c0088039001a11e423e80ef02ee03e404680d30472105c4c882948027004c04d847d015900e60088269041e02e472284b70a9a154426b813d0a260b6a00dc03900ce003423f8e1503e209c401c80670a16003400d851d0a320e5c37180aa80730044033847d006700f4024808c8037142c625847e8023003400884d70a16140c00580f9001e0cdc0c8801a8023024400083df0002004411d80cc8023000403e804d08fa026c006843b031e024400c8039096e07942a68273006601cc01381cf00da0f0c020801100ca0d4c33740738cf604741c086cf01da01ca01cc001093a01f4128804d08fa026c006843b01220064070803901261c8c013805300ee08f4126407786f201ac215836480731274128847d097612bc00c809101c2026c006843b0072027c09f8027023a0e04039c0030a3d013624e825100320034000800b08fe15342a784b7009a305c0d0838480ab2d0428e8b5080a711f437d404d8942003423e80f9007a35040458097084500ce08b80c3018200ca024c0d31add00e600c8251076100ce617805a805b026c0368027846600b200dc23900a9004e000822c801b11c4000810f08e600d2000c007000200f400680050026152c1f0803f011a071c05e40138002001c01e800d000a0c5c0788027007e023425084ad0a920c5407c863b0c4e07046ad809a801b000401e803f011a0d84029809a8017003c24e82510036002c01e8019007209cc13881ff001a07340e9848d039e0f4c00980e8801b07fc046816b0092137426b81f900660abc15b809b078200341c3404984a201ea01cc0790211002e01e80190a46025c0078251093a006c00581cd03ae01ca005c01b00f2096c007816b001609cc1388039007a006404b852300920944007808501da03140bd8239009a010c081400b80ee08fc0054077801e096c03c816b007a006407580970092006c60c80770102107a042c1f9022901260468aed042e012203bc01903ee05ea005c03d0032023420c809700f205ac00d82510496043405f8077000e02fc00580da80e72bb4039407b825a092a024c0491005006e00c8097001e00646a0801b03ae00f4291807384b62ff406b405580f6) (q (ReplayFast.packedGroup 5 0x6c000874b0ea61d6c290874d006e0672000c01b0092000400c8005100a20e42908813073a001a000c049000a000400d880d013214e2000c001009210b400180090a42006c020800b04ba330427d86790c66066c4038099005d002e3e8852100650026002805b0032002402080648013012402f806100ce03f40008059033618c43128184800f0d6401b80228007010407e883301fa1d54003849509c613ec07e85210012097433285c50ad22fac2e7833f193a37cc2cb84a7000635bc0c98c29041207bc06e400981fa0192003c0fd00821f42001c0070ddd000603980010006013402940038096000602080190036000c005800f00020044009800d001201f4067807f04ba01d407182c5176a2efc01e803105c62eea009c01b001e000c0008011001a002401f8019019e01fc028825d000e310444b86770f2a1e5c3128417022100065fb8de918be158c0218001005500465b6803100762dac6308b68801f006c0208011002a003c0528831006200ec009401580fa002c24e84bb08220d2c259401380da12045dd4009801201ac027400980fa20fc004818f001b01c4027400980fa1d6c004817f00fa013c03887d680170034009803100762eec005801e8027006402482c480230104001400d808201f400c801b009e01c40078ba7001a16640b18bc5065e000c0238bbf17fe0114000807b02f62d0c5db82a903c1003e00d8003014a20c40368bbf002e011c2c1400d8036006425d849d00c62db401a8792800f0fa40034003801a000c02e806f17890036006803b003a295a006cbbf004e296a005c03117760d1c0418bc0800700c40168a5a8003053c014802500420054049809500aa029405080050032010416f805700f6063c00980fb01ea000c280808103b6000400580110019000e02a801301f6000c007838a8027006402784d50026000c37d838280270094049805701da041c012809300aa00a400a802103b6000406a807700f606e2008c4050231000600084130a661b8403c400d801a2b445488b15010a2c42006c00d170a2bd455a8085173d0036101800d15fa00e40d2400d8406011c1978087195627ec0d285c318de004c567800d15ed002e008800b15d22c0c1c78b3a802300ec018801116962cfc5808b3900d2170c0c98b30802300dc0088802810f2bec5ec8bab169a2b24042c32f024215fa040c08117a6011c5e84081807600c45e7407781f601f202bc07100e6013a02ac019012a00a402082df00aa02d402b40558126010404a800507f200a416f805500ee100c08c407780ee0074016800a80ab0154536803114dd015600e802d17c9002e02a800a801f) (ReplayFast.packedGroup 0 0x2480050032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22983 : (runProg 6 (evenMask 217) (s22983,get4 s22983 0) p22983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h87 h90 h93 h102 h104 h107 h109 h116 h117 h120 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1355,Z6735,Z1355,Z1355⟩,Z2461,Z3708⟩,⟨⟨Z290,(R Z5680 u109 109),Z290,Z290⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6892,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2731,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u76 Z592 76),Z5957,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u116 Z1847 116),(R Z7195 u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z3034 57),Z4650⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z6318 u80 80),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z2180,(R Z7578 u28 28),Z2180,Z2180⟩,Z3384,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1379,Z6761,Z1379,Z1379⟩,(R u121 Z2535 121),Z3763⟩,⟨⟨(R u71 Z361 71),(R Z5761 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1695 65),(R Z6933 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2825,Z4248⟩,⟨⟨Z663,Z6018,Z663,Z663⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z7299 u80 80),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4944 u26 26) u90 90) u109 109)⟩,⟨⟨Z1023,Z6406,Z1023,Z1023⟩,⟨Z2242,Z7615,Z2242,Z2242⟩,Z3443,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1487 93),Z6809,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2611,Z3824⟩,⟨⟨(R u65 Z430 65),(R Z5806 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1752,(R Z6995 u28 28),Z1752,Z1752⟩,(R u57 Z2941 57),Z4322⟩,⟨⟨(R u71 Z749 71),Z6090,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2016 71),(R (R Z7446 u28 28) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3235 u64 64),(R Z5052 u117 117)⟩,⟨⟨Z1114,(R Z6534 u28 28),Z1114,Z1114⟩,⟨(R u76 Z2283 76),(R Z7745 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3519,Z5312⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5613 u117 117),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1578 u15 15) u23 23),Z6852,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,(R u116 Z2648 116),Z3866⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5838,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R Z1815 u107 107),(R Z7069 u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u62 (R u57 Z2966 57) 62),Z4510⟩,⟨⟨(R u65 Z849 65),(R Z6194 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2099 57),(R Z7512 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3328,(R Z5131 u84 84)⟩,⟨⟨(R (R (R Z1207 u8 8) u23 23) u56 56),Z6690,(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z1207 u8 8) u23 23) u56 56)⟩,⟨Z2401,Z7816,Z2401,Z2401⟩,Z3620,(R (R Z5345 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1362 u28 28),Z6741,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2481,Z3716⟩,⟨⟨(R Z297 u102 102),Z5688,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6897,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2744,Z4114⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5970 u80 80),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u116 Z1854 116),Z7220,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z3055 121),Z4702⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6338 u80 80),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2187,(R Z7589 u28 28),Z2187,Z2187⟩,Z3390,(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5397 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1390,(R Z6782 u80 80),Z1390,Z1390⟩,(R u121 Z2548 121),Z3780⟩,⟨⟨Z387,Z5772,Z387,Z387⟩,⟨(R u65 Z1703 65),(R Z6942 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2849 u23 23) u56 56),(R (R Z4274 u26 26) u90 90)⟩,⟨⟨Z687,Z6034,Z687,Z687⟩,⟨(R (R u38 Z1949 38) u46 46),Z7370,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,(R u126 Z3204 126),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u93 Z1054 93),Z6418,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2247,Z7705,Z2247,Z2247⟩,Z3470,(R (R Z5277 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5479 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6815,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2632,Z3835⟩,⟨⟨Z447,(R Z5817 u109 109),Z447,Z447⟩,⟨(R Z1761 u102 102),Z7012,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2948 57),Z4422⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z6122,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u71 Z2022 71),(R Z7458 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3257,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩,⟨⟨Z1121,(R Z6554 u28 28),Z1121,Z1121⟩,⟨(R u76 Z2288 76),(R Z7755 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3531,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5628 u109 109) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1583 93),Z6863,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2658,Z3875⟩,⟨⟨(R u76 Z525 76),Z5845,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u40 Z1819 40),(R Z7078 u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u126 (R u121 Z2996 121) 126),Z4570⟩,⟨⟨(R u65 Z856 65),Z6222,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2136,(R Z7523 u28 28),Z2136,Z2136⟩,Z3341,(R Z5150 u84 84)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),Z6714,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2413,Z3647,(R (R Z5350 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1369,Z6748,Z1369,Z1369⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3735⟩,⟨⟨(R u71 Z319 71),Z5696,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1659,Z6913,Z1659,Z1659⟩,(R u62 (R u38 Z2780 38) 62),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z5982,(R (R (R Z625 u5 5) u15 15) u29 29),(R (R (R Z625 u5 5) u15 15) u29 29)⟩,⟨(R u116 Z1864 116),Z7244,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3071,(R Z4914 u84 84)⟩,⟨⟨(R Z969 u87 87),(R Z6363 u28 28),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2198,(R Z7594 u28 28),Z2198,Z2198⟩,Z3417,(R (R (R Z5200 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5402 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z1426 76),(R Z6789 u80 80),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2582 u52 52),Z3786⟩,⟨⟨(R u1 Z401 1),Z5788,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u38 Z1713 38),(R Z6961 u28 28),(R u38 Z1713 38),(R u38 Z1713 38)⟩,Z2868,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩,⟨⟨(R Z700 u80 80),Z6050,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7404 u80 80),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u126 Z3208 126),(R Z5030 u109 109)⟩,⟨⟨Z1079,Z6438,Z1079,Z1079⟩,⟨Z2254,Z7719,Z2254,Z2254⟩,Z3489,(R Z5290 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5495 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6829 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R Z2638 u52 52),Z3854⟩,⟨⟨(R u76 Z477 76),(R Z5822 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1770,Z7049,Z1770,Z1770⟩,(R u121 Z2953 121),Z4462⟩,⟨⟨(R u1 Z814 1),Z6142,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z2035 40),(R Z7470 u80 80),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨Z1126,Z6602,Z1126,Z1126⟩,⟨(R Z2316 u46 46),Z7772,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3579,(R (R Z5322 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5648 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1592 93),Z6884,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 (R u116 Z2697 116) 120),Z3879⟩,⟨⟨(R u76 Z575 76),Z5852,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u40 Z1825 40),(R Z7097 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u57 Z3020 57),(R Z4598 u107 107)⟩,⟨⟨Z897,Z6242,Z897,Z897⟩,⟨Z2160,Z7539,Z2160,Z2160⟩,Z3355,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R u121 (R u93 Z1274 93) 121),Z6719,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2448 u107 107) u109 109),Z3675,(R (R (R Z5355 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1374,Z6753,Z1374,Z1374⟩,(R u57 Z2512 57),Z3754⟩,⟨⟨(R u71 Z327 71),Z5707,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1680,Z6924,Z1680,Z1680⟩,(R u62 (R u38 Z2792 38) 62),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z652,Z5998,Z652,Z652⟩,⟨Z1883,Z7287,Z1883,Z1883⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z982,Z6378,Z982,Z982⟩,⟨Z2209,Z7608,Z2209,Z2209⟩,Z3427,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5407 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6798,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u116 Z2590 116),Z3803⟩,⟨⟨(R u65 Z422 65),(R Z5800 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1726,Z6985,Z1726,Z1726⟩,(R u120 (R u116 Z2917 116) 120),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R u71 Z742 71),Z6074,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1993 7),(R Z7416 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3231,Z5041⟩,⟨⟨Z1103,(R Z6494 u28 28),Z1103,Z1103⟩,⟨(R Z2267 u12 12),(R Z7738 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3505,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u126 Z1546 126),(R Z6841 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2644 116),Z3861⟩,⟨⟨Z509,(R Z5830 u109 109),Z509,Z509⟩,⟨(R Z1788 u3 3),Z7060,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u121 Z2961 121),Z4490⟩,⟨⟨(R u65 Z840 65),(R Z6174 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),Z7494,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩,⟨⟨Z1193,Z6638,Z1193,Z1193⟩,⟨(R u126 Z2386 126),Z7799,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613,(R (R Z5340 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5670,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1606,Z6888,Z1606,Z1606⟩,(R u120 (R u116 Z2704 116) 120),Z3883⟩,⟨⟨(R u76 Z582 76),Z5862,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1833,Z7145,Z1833,Z1833⟩,(R u57 Z3030 57),(R Z4616 u107 107)⟩,⟨⟨(R Z913 u84 84),Z6278,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2167,Z7549,Z2167,Z2167⟩,Z3373,(R (R Z5164 u84 84) u107 107)⟩,⟨⟨(R u121 (R u93 Z1280 93) 121),Z6731,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R Z2452 u107 107),Z3691,(R (R (R Z5359 u26 26) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5375 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1358,(R Z6738 u28 28),Z1358,Z1358⟩,(R u40 Z2463 40),Z3710⟩,⟨⟨Z294,(R Z5681 u109 109),Z294,Z294⟩,⟨Z1633,Z6893,Z1633,Z1633⟩,Z2735,Z4082⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5958,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1848,(R Z7198 u80 80),Z1848,Z1848⟩,(R u121 Z3045 121),Z4654⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z6322 u80 80),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2183,Z7581,Z2183,Z2183⟩,Z3385,(R (R Z5188 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1381,(R Z6764 u80 80),Z1381,Z1381⟩,(R u121 Z2541 121),Z3775⟩,⟨⟨(R u71 Z363 71),(R (R Z5764 u109 109) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1698 65),(R (R Z6936 u28 28) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2836,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨Z683,Z6026,Z683,Z683⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z7300 u80 80),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1044 u5 5) u23 23) u29 29),(R Z6409 u28 28),(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R (R Z1044 u5 5) u23 23) u29 29)⟩,⟨Z2243,Z7617,Z2243,Z2243⟩,Z3445,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1490 93),Z6810,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2613,Z3825⟩,⟨⟨(R u65 Z431 65),(R Z5810 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1758,(R Z6997 u28 28),Z1758,Z1758⟩,(R u57 Z2945 57),(R Z4334 u107 107)⟩,⟨⟨(R u71 Z751 71),Z6102,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2018 71),(R (R Z7449 u28 28) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3254,(R Z5053 u117 117)⟩,⟨⟨Z1116,(R Z6538 u28 28),Z1116,Z1116⟩,⟨(R u76 Z2284 76),(R Z7748 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3521,(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z5615,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u29 29),Z6856,(R (R (R Z1579 u15 15) u23 23) u29 29),(R (R (R Z1579 u15 15) u23 23) u29 29)⟩,(R u116 Z2649 116),Z3868⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5839 u117 117),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1816 u107 107),(R (R Z7072 u28 28) u80 80),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4554 u107 107)⟩,⟨⟨(R u65 Z851 65),Z6202,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2117 121),Z7514,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3333,(R Z5132 u84 84)⟩,⟨⟨(R u120 Z1223 120),Z6698,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2402,Z7820,Z2402,Z2402⟩,Z3627,(R (R Z5346 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5380 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1363 u28 28),Z6744,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2501 u104 104) u128 128),Z3722⟩,⟨⟨(R Z298 u102 102),(R Z5689 u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6898,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2745,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5974,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u116 Z1858 116),Z7223,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z3057 121),Z4706⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6350,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2188,(R Z7590 u28 28),Z2188,Z2188⟩,Z3412,(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5398 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1391,(R (R Z6783 u28 28) u80 80),Z1391,Z1391⟩,(R Z2556 u117 117),Z3782⟩,⟨⟨(R u1 Z389 1),Z5777,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1704 65),Z6951,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2850 u23 23) u56 56),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨Z695,Z6038,Z695,Z695⟩,⟨Z1977,(R Z7398 u80 80),Z1977,Z1977⟩,(R u126 Z3205 126),Z4959⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z6422,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2248,Z7708,Z2248,Z2248⟩,Z3471,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5486 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6817,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R Z2634 u52 52),Z3837⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5818 u109 109),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1762,Z7018,Z1762,Z1762⟩,(R u121 Z2949 121),(R Z4434 u107 107)⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z6126,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R u71 Z2023 71),(R Z7461 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3258 u125 125) u128 128),(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨Z1123,(R Z6558 u28 28),Z1123,Z1123⟩,⟨(R Z2289 u107 107),(R Z7758 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3545,(R (R (R Z5319 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5634 u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1586,Z6865,Z1586,Z1586⟩,Z2665,Z3876⟩,⟨⟨Z531,Z5846,Z531,Z531⟩,⟨Z1820,Z7087,Z1820,Z1820⟩,(R u126 (R u121 Z2997 121) 126),Z4582⟩,⟨⟨Z864,Z6230,Z864,Z864⟩,⟨Z2151,(R Z7524 u28 28),Z2151,Z2151⟩,Z3351,(R Z5151 u84 84)⟩,⟨⟨Z1235,Z6715,Z1235,Z1235⟩,(R Z2425 u15 15),Z3649,(R (R Z5351 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1370,(R Z6749 u80 80),Z1370,Z1370⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3737⟩,⟨⟨(R u71 Z320 71),Z5700,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1663 1),Z6918,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2781 62),(R Z4162 u84 84)⟩,⟨⟨(R u93 Z628 93),Z5986,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1866 u104 104),Z7265,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z3092 u52 52) u64 64),(R Z4919 u84 84)⟩,⟨⟨Z971,Z6366,Z971,Z971⟩,⟨Z2204,(R Z7596 u28 28),Z2204,Z2204⟩,Z3422,(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5403 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1427,Z6794,Z1427,Z1427⟩,Z2585,Z3787⟩,⟨⟨(R u65 Z415 65),(R (R Z5790 u107 107) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u38 Z1718 38),Z6964,(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R (R Z2877 u87 87) u117 117),(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R Z701 u80 80),(R Z6062 u28 28),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z7412 u80 80),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u126 Z3209 126),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z1082,Z6446,Z1082,Z1082⟩,⟨Z2256,Z7727,Z2256,Z2256⟩,Z3498,(R Z5291 u109 109)⟩⟩,⟨⟨⟨Z87,Z5502,Z87,Z87⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6831,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u116 Z2640 116),Z3858⟩,⟨⟨(R u76 Z479 76),(R (R Z5824 u109 109) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1773,Z7054,Z1773,Z1773⟩,(R u121 Z2955 121),Z4466⟩,⟨⟨(R u1 Z817 1),Z6146,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z7471 u80 80),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,(R Z3263 u125 125),(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨Z1127,Z6606,Z1127,Z1127⟩,⟨(R Z2318 u46 46),Z7778,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3609,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5663 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1595 93),Z6885,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u120 (R u116 Z2698 116) 120),Z3880⟩,⟨⟨(R u76 Z576 76),Z5856,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1827,Z7100,Z1827,Z1827⟩,(R u57 Z3021 57),(R Z4602 u107 107)⟩,⟨⟨Z909,Z6246,Z909,Z909⟩,⟨(R Z2161 u46 46),Z7542,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3357,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R u121 Z1276 121),Z6720,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2449 u107 107) u109 109),Z3677,(R (R Z5356 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1375,Z6756,Z1375,Z1375⟩,(R u57 Z2518 57),Z3756⟩,⟨⟨(R u71 Z329 71),(R (R Z5753 u107 107) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1689 65),Z6925,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u120 Z2809 120) 126),(R Z4184 u84 84)⟩,⟨⟨Z653,Z6002,Z653,Z653⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z7293 u80 80),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,(R u116 Z3106 116),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6386,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2210,Z7609,Z2210,Z2210⟩,Z3428,(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1475 93),Z6799,(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R u116 Z2598 116),Z3805⟩,⟨⟨(R u65 Z424 65),(R Z5801 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u38 Z1729 38),Z6988,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R u71 Z745 71),Z6075,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1995 7),(R Z7419 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3232 u64 64),Z5042⟩,⟨⟨Z1105,Z6506,Z1105,Z1105⟩,⟨Z2279,(R Z7741 u28 28),Z2279,Z2279⟩,Z3512,Z5301⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5596,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1553,(R Z6844 u28 28),Z1553,Z1553⟩,(R u116 Z2645 116),Z3862⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z5833 u109 109) u117 117),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R Z1790 u3 3),Z7061,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u121 Z2962 121),Z4494⟩,⟨⟨(R u65 Z843 65),Z6178,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),Z7497,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z1203 u8 8) u23 23),Z6642,(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R u126 Z2390 126),Z7800,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3615,(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5672 u107 107) u109 109),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1614,Z6889,Z1614,Z1614⟩,(R u116 Z2706 116),Z3884⟩,⟨⟨(R u76 Z586 76),(R Z5865 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u40 Z1836 40),Z7148,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u57 Z3031 57),(R Z4618 u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6294 u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2171,Z7551,Z2171,Z2171⟩,Z3375,(R (R Z5165 u84 84) u109 109)⟩,⟨⟨Z1341,Z6732,Z1341,Z1341⟩,(R (R Z2453 u107 107) u109 109),Z3692,(R (R Z5361 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5376 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1359,Z6739,Z1359,Z1359⟩,(R u40 Z2472 40),Z3712⟩,⟨⟨(R Z295 u102 102),(R (R Z5683 u109 109) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1637,Z6894,Z1637,Z1637⟩,Z2740,(R Z4086 u107 107)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5962,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u116 Z1852 116),(R Z7199 u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z3046 121),Z4666⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z6326 u80 80),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2185,Z7584,Z2185,Z2185⟩,Z3386,(R (R Z5189 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1388,(R Z6779 u80 80),Z1388,Z1388⟩,(R u121 Z2542 121),Z3776⟩,⟨⟨(R u71 Z366 71),(R Z5766 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1700 65),(R Z6938 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2842,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z685,Z6029,Z685,Z685⟩,⟨(R u38 Z1931 38),(R Z7303 u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z6410 u28 28),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2244,Z7627,Z2244,Z2244⟩,Z3446,(R Z5269 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5417 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6811,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2625,Z3830⟩,⟨⟨Z436,(R (R Z5812 u107 107) u117 117),Z436,Z436⟩,⟨(R Z1759 u102 102),Z7002,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z2946 57),Z4342⟩,⟨⟨(R Z754 u80 80),Z6114,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u71 Z2019 71),(R Z7454 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3255,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨Z1118,(R Z6542 u28 28),Z1118,Z1118⟩,⟨(R u76 Z2286 76),(R Z7750 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3524,(R (R Z5315 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5617 u107 107) u109 109),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R u93 Z1580 93),Z6859,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2651,Z3873⟩,⟨⟨(R u76 Z520 76),Z5841,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1817 u107 107),(R Z7074 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 (R u57 Z2971 57) 62),Z4562⟩,⟨⟨(R u65 Z853 65),Z6206,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),Z7515,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337,(R Z5136 u84 84)⟩,⟨⟨(R u120 Z1224 120),Z6706,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2404,Z7827,Z2404,Z2404⟩,Z3642,(R (R Z5347 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5381 u26 26) u90 90),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1365 u28 28),Z6745,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2503 u80 80) u128 128),Z3729⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z5691,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6900,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2772,(R Z4142 u84 84)⟩,⟨⟨Z599,Z5978,Z599,Z599⟩,⟨Z1859,Z7224,Z1859,Z1859⟩,(R u121 Z3059 121),Z4730⟩,⟨⟨(R Z967 u84 84),Z6358,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2194,(R Z7591 u28 28),Z2194,Z2194⟩,Z3413,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5399 u26 26) u90 90) u117 117),Z35,Z35⟩,⟨Z1392,(R Z6785 u80 80),Z1392,Z1392⟩,Z2560,Z3783⟩,⟨⟨(R u1 Z392 1),Z5781,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1706,Z6952,Z1706,Z1706⟩,(R u120 Z2856 120),(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨Z696,(R Z6042 u80 80),Z696,Z696⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7400 u80 80),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u126 Z3206 126),Z4979⟩,⟨⟨Z1076,Z6426,Z1076,Z1076⟩,⟨Z2250,Z7712,Z2250,Z2250⟩,Z3472,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6818,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2635 u52 52),Z3839⟩,⟨⟨(R Z462 u12 12),(R (R Z5819 u109 109) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1763 u102 102),Z7031,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2951 121),Z4450⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z6130 u28 28),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R Z2024 u104 104),(R Z7464 u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3259 u125 125) u128 128),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩,⟨⟨Z1124,(R Z6566 u28 28),Z1124,Z1124⟩,⟨Z2310,(R Z7763 u28 28),Z2310,Z2310⟩,Z3550,(R (R Z5320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5636,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1589,Z6866,Z1589,Z1589⟩,(R u120 (R u116 Z2693 116) 120),Z3877⟩,⟨⟨(R Z545 u107 107),(R Z5848 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1822,Z7088,Z1822,Z1822⟩,Z3018,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨Z877,(R Z6234 u80 80),Z877,Z877⟩,⟨(R Z2157 u46 46),(R Z7527 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3352,(R Z5155 u84 84)⟩,⟨⟨(R u57 Z1250 57),(R Z6716 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2435,Z3651,(R (R Z5353 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1372,Z6750,Z1372,Z1372⟩,Z2507,Z3738⟩,⟨⟨(R u71 Z322 71),(R Z5703 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1666 1),Z6919,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u38 Z2789 38) 62),(R Z4170 u84 84)⟩,⟨⟨(R u93 Z631 93),(R Z5990 u28 28),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1871,Z7274,Z1871,Z1871⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z973,Z6370,Z973,Z973⟩,⟨Z2207,Z7601,Z2207,Z2207⟩,Z3424,(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z1430 76),Z6795,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2586 u52 52),Z3789⟩,⟨⟨(R u65 Z418 65),(R (R Z5794 u107 107) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u38 Z1723 38),Z6967,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u120 Z2908 120),(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R Z702 u80 80),Z6070,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u7 Z1990 7),(R (R Z7413 u28 28) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z5034 u109 109)⟩,⟨⟨Z1088,Z6466,Z1088,Z1088⟩,⟨Z2259,(R Z7733 u28 28),Z2259,Z2259⟩,Z3501,Z5292⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5508,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u126 Z1541 126),Z6832,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 Z2642 116),Z3859⟩,⟨⟨(R Z491 u90 90),(R Z5826 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1779,Z7055,Z1779,Z1779⟩,(R u121 Z2956 121),(R Z4478 u107 107)⟩,⟨⟨(R u1 Z819 1),Z6154,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u56 56),(R Z7483 u80 80),(R (R u40 (R Z2055 u8 8) 40) u56 56),(R (R u40 (R Z2055 u8 8) 40) u56 56)⟩,Z3317,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨Z1128,Z6614,Z1128,Z1128⟩,⟨(R Z2319 u46 46),Z7791,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3610,(R (R Z5325 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5665,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1598,(R Z6886 u80 80),Z1598,Z1598⟩,(R u116 Z2700 116),Z3881⟩,⟨⟨(R u76 Z580 76),(R Z5858 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u40 Z1829 40),Z7103,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u57 Z3022 57),(R Z4604 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6254 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2164,Z7546,Z2164,Z2164⟩,Z3359,(R (R (R Z5161 u84 84) u107 107) u117 117)⟩,⟨⟨(R u121 Z1277 121),Z6723,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2450 u107 107) u109 109),Z3689,(R (R Z5357 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1376,Z6757,Z1376,Z1376⟩,(R u57 Z2522 57),Z3760⟩,⟨⟨(R u71 Z331 71),(R Z5754 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1692 65),Z6928,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u120 Z2813 120) 126),(R Z4186 u84 84)⟩,⟨⟨Z654,Z6006,Z654,Z654⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z7294 u80 80),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,(R u116 Z3117 116),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z6390,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2212,Z7612,Z2212,Z2212⟩,Z3430,(R (R Z5207 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5410 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1484 93),Z6802,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u116 Z2599 116),Z3806⟩,⟨⟨(R u65 Z427 65),(R (R Z5803 u107 107) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1740,(R Z6993 u28 28),Z1740,Z1740⟩,(R u57 Z2939 57),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R u71 Z746 71),Z6078,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1996 7),(R Z7427 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3233 u64 64),Z5045⟩,⟨⟨Z1108,Z6518,Z1108,Z1108⟩,⟨Z2280,(R Z7742 u28 28),Z2280,Z2280⟩,Z3515,Z5302⟩⟩,⟨⟨⟨Z141,(R Z5609 u109 109),Z141,Z141⟩,⟨Z1560,Z6848,Z1560,Z1560⟩,(R u116 Z2646 116),Z3863⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5834 u109 109) u117 117),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R Z1813 u107 107),Z7064,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2963 121),Z4506⟩,⟨⟨(R u65 Z845 65),Z6182,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2095 57),Z7498,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3324,(R Z5125 u84 84)⟩,⟨⟨(R (R (R Z1205 u8 8) u23 23) u56 56),Z6658,(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨(R u126 Z2393 126),Z7802,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3616,(R (R (R Z5343 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨Z285,(R Z5673 u107 107),Z285,Z285⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6890,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2709 116) 120),Z3885⟩,⟨⟨(R u76 Z587 76),(R Z5871 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1842 u52 52),Z7154,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u57 Z3032 57),(R Z4642 u109 109)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6302 u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2173,Z7561,Z2173,Z2173⟩,Z3376,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨Z1352,(R Z6733 u80 80),Z1352,Z1352⟩,Z2454,Z3696,(R (R Z5362 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5377 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1361,Z6740,Z1361,Z1361⟩,(R (R Z2477 u46 46) u64 64),Z3713⟩,⟨⟨(R Z296 u102 102),(R Z5685 u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1643,Z6895,Z1643,Z1643⟩,Z2741,Z4094⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5966,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1853,(R Z7217 u28 28),Z1853,Z1853⟩,(R u121 Z3048 121),Z4670⟩,⟨⟨Z958,(R Z6334 u80 80),Z958,Z958⟩,⟨Z2186,(R Z7588 u28 28),Z2186,Z2186⟩,Z3388,(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1389,(R Z6780 u80 80),Z1389,Z1389⟩,(R u121 Z2547 121),Z3778⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5768,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u65 Z1701 65),(R Z6939 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2848 u23 23) u56 56),(R (R Z4266 u26 26) u90 90)⟩,⟨⟨Z686,Z6030,Z686,Z686⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z7322 u28 28),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1049 u5 5) u23 23) u29 29),(R Z6411 u28 28),(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R (R Z1049 u5 5) u23 23) u29 29)⟩,⟨Z2245,(R Z7693 u28 28),Z2245,Z2245⟩,Z3469,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5468,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6814,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2629,Z3833⟩,⟨⟨Z440,(R Z5816 u107 107),Z440,Z440⟩,⟨(R Z1760 u102 102),Z7009,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2947 57),Z4366⟩,⟨⟨Z774,Z6118,Z774,Z774⟩,⟨(R u71 Z2021 71),(R Z7457 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3256,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨Z1119,(R Z6546 u28 28),Z1119,Z1119⟩,⟨(R u76 Z2287 76),(R Z7751 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3525,(R (R Z5317 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R (R Z5621 u107 107) u117 117),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R u93 Z1582 93),Z6860,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2656,Z3874⟩,⟨⟨(R u76 Z522 76),Z5842,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1818,(R Z7075 u80 80),Z1818,Z1818⟩,(R u126 (R u121 Z2992 121) 126),Z4566⟩,⟨⟨(R u65 Z854 65),Z6218,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2131 u107 107) u109 109),Z7518,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3339,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R u120 Z1228 120),Z6713,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2407,Z7837,Z2407,Z2407⟩,Z3645,(R (R (R Z5348 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1366 u28 28),Z6747,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3733⟩,⟨⟨(R u71 Z318 71),(R Z5694 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6910,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u62 Z2777 62),(R Z4150 u84 84)⟩,⟨⟨(R (R (R Z620 u5 5) u15 15) u29 29),Z5979,(R (R (R Z620 u5 5) u15 15) u29 29),(R (R (R Z620 u5 5) u15 15) u29 29)⟩,⟨(R u116 Z1860 116),Z7241,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z3069 u107 107),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z6362 u28 28),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2196,(R Z7593 u28 28),Z2196,Z2196⟩,Z3415,(R (R (R Z5199 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5401 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1393,(R Z6786 u80 80),Z1393,Z1393⟩,(R Z2581 u52 52),Z3784⟩,⟨⟨(R u1 Z398 1),(R Z5784 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,Z6953,Z1712,Z1712⟩,(R u120 Z2859 120),(R (R (R Z4282 u26 26) u90 90) u109 109)⟩,⟨⟨(R Z699 u80 80),Z6046,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7403 u80 80),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u126 Z3207 126),Z5019⟩,⟨⟨Z1077,Z6434,Z1077,Z1077⟩,⟨Z2253,Z7714,Z2253,Z2253⟩,Z3475,(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5492,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6822,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R Z2637 u52 52),Z3840⟩,⟨⟨(R u76 Z467 76),(R Z5821 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1764 u102 102),Z7039,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u121 Z2952 121),(R Z4454 u117 117)⟩,⟨⟨Z811,Z6138,Z811,Z811⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z7465 u80 80),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,(R (R Z3260 u125 125) u128 128),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩,⟨⟨Z1125,Z6586,Z1125,Z1125⟩,⟨Z2313,Z7769,Z2313,Z2313⟩,Z3572,(R (R Z5321 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5643 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1591 93),Z6878,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u116 Z2694 116),Z3878⟩,⟨⟨(R u76 Z574 76),(R Z5849 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u40 Z1823 40),Z7091,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u57 Z3019 57),(R Z4594 u107 107)⟩,⟨⟨Z887,Z6238,Z887,Z887⟩,⟨(R Z2159 u46 46),Z7532,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3353,(R Z5156 u84 84)⟩,⟨⟨(R u57 Z1251 57),Z6717,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2437,Z3658,(R (R (R Z5354 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1373,Z6751,Z1373,Z1373⟩,(R u57 Z2509 57),Z3739⟩,⟨⟨(R u71 Z324 71),(R Z5704 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1672 1),(R Z6922 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2790 62),(R Z4172 u84 84)⟩,⟨⟨(R Z647 u109 109),Z5994,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u38 Z1879 38),Z7275,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R (R Z3094 u28 28) u64 64),(R Z4929 u109 109)⟩,⟨⟨Z976,Z6374,Z976,Z976⟩,⟨Z2208,Z7605,Z2208,Z2208⟩,Z3425,(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5406 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z1439 76),(R Z6796 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u116 Z2589 116),Z3801⟩,⟨⟨(R u65 Z421 65),(R Z5796 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u38 Z1724 38),Z6975,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u120 (R u116 Z2911 116) 120),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z704 u80 80),Z6073,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u7 Z1992 7),(R Z7415 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3211,Z5037⟩,⟨⟨(R Z1102 u30 30),Z6478,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2264 u12 12),(R Z7737 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3503,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5588,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u126 Z1542 126),(R Z6840 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u116 Z2643 116),Z3860⟩,⟨⟨Z493,(R Z5827 u109 109),Z493,Z493⟩,⟨(R Z1787 u3 3),(R Z7058 u28 28),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u121 Z2957 121),Z4486⟩,⟨⟨(R u1 Z823 1),Z6166,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2083,(R Z7491 u28 28),Z2083,Z2083⟩,Z3318,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨Z1182,Z6626,Z1182,Z1182⟩,⟨(R Z2320 u46 46),Z7797,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3611,(R (R Z5326 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z5666,Z247,Z247⟩,⟨(R Z1604 u87 87),Z6887,(R Z1604 u87 87),(R Z1604 u87 87)⟩,(R u120 (R u116 Z2703 116) 120),Z3882⟩,⟨⟨(R u76 Z581 76),(R Z5859 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u40 Z1831 40),Z7124,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u57 Z3029 57),(R Z4614 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6262,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2166,Z7548,Z2166,Z2166⟩,Z3372,(R (R Z5163 u84 84) u107 107)⟩,⟨⟨(R u121 (R u93 Z1279 93) 121),Z6724,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R Z2451 u109 109),Z3690,(R (R Z5358 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1377,Z6760,Z1377,Z1377⟩,(R u57 Z2524 57),Z3762⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5759 u107 107),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u65 Z1694 65),(R Z6932 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2816 126),Z4226⟩,⟨⟨Z657,Z6014,Z657,Z657⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z7297 u28 28) u80 80),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R Z3120 u128 128),(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6398,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2214,Z7614,Z2214,Z2214⟩,Z3441,Z5212⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5411 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1485 93),(R Z6808 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u116 Z2602 116),Z3823⟩,⟨⟨(R u65 Z428 65),(R Z5805 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1746,(R Z6994 u28 28),Z1746,Z1746⟩,(R u57 Z2940 57),(R (R Z4310 u26 26) u90 90)⟩,⟨⟨(R u71 Z748 71),Z6086,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1997 7),(R Z7437 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3234 u64 64),Z5046⟩,⟨⟨Z1113,Z6522,Z1113,Z1113⟩,⟨(R u76 Z2281 76),(R Z7744 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3517,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z5610,(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u29 29),Z6849,(R (R (R Z1574 u15 15) u23 23) u29 29),(R (R (R Z1574 u15 15) u23 23) u29 29)⟩,(R u116 Z2647 116),Z3864⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5837 u109 109),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1814,(R Z7068 u80 80),Z1814,Z1814⟩,(R (R u121 Z2964 121) u125 125),Z4508⟩,⟨⟨(R u65 Z847 65),Z6186,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2097 57),Z7504,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3326,(R Z5128 u84 84)⟩,⟨⟨(R (R (R Z1206 u8 8) u23 23) u56 56),Z6670,(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨(R (R Z2396 u102 102) u109 109),Z7812,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3619,(R (R (R Z5344 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨Z287,(R Z5675 u107 107),Z287,Z287⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6891 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 (R Z2716 u84 84) 116),Z3886⟩,⟨⟨(R u76 Z588 76),Z5954,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1846,(R Z7189 u80 80),Z1846,Z1846⟩,(R u57 Z3033 57),(R Z4646 u109 109)⟩,⟨⟨Z926,(R (R Z6310 u28 28) u80 80),Z926,Z926⟩,⟨Z2177,(R Z7568 u28 28),Z2177,Z2177⟩,Z3382,(R Z5172 u84 84)⟩,⟨⟨Z1353,Z6734,Z1353,Z1353⟩,(R u40 Z2459 40),Z3707,(R (R (R Z5373 u26 26) u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22983 ok22983)
