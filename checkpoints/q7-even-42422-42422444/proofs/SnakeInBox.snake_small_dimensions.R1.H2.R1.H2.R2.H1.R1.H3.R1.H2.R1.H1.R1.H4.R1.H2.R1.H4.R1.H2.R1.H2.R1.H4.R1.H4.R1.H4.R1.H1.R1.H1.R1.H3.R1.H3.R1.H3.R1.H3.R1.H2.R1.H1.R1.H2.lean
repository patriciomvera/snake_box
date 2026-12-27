import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s25195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 5637767179) (lf 57349) (lf 57349)) (node (lf 15503646887) (lf 1080987063388209224) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921869) (lf 7674593214670058078230) (lf 44535388921869) (lf 44535388921869)) (lf 2023635)) (node (node (lf 106507) (lf 1008892084881031196) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 9150639028225121796196) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 891817192172601406) (lf 47834326425623) (lf 47834326425623)) (lf 3482023)) (node (node (lf 46732801187861) (lf 8634103141776224976940) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 6494001586253917896712) (lf 101717107859607) (lf 101717107859607)) (lf 6510223393) (lf 3473717)) (node (node (lf 846764701413179532) (lf 105558753935418) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602263833815416992) (lf 7305604284502109274124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1630363545429098538) (lf 3342703))) (node (node (node (lf 1335429) (lf 1008923973335646294) (lf 1335429) (lf 1335429)) (node (lf 1351817) (lf 1053962166686400588) (lf 1351817) (lf 1351817)) (node (lf 7449731143) (lf 7305631313796454940698) (lf 7449731143) (lf 7449731143)) (lf 2040055)) (node (node (lf 6346382602072256233604) (lf 9150548916650155622428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 5682227753418909384712) (lf 62126769446957) (lf 62126769446957)) (lf 9076798001593970114710) (lf 3162383)) (node (node (lf 14429905047) (lf 98961684267060) (lf 14429905047) (lf 14429905047)) (node (lf 12953526453) (lf 7674638242969750470664) (lf 12953526453) (lf 12953526453)) (lf 15369789603) (lf 3195205)) (node (node (lf 1297089473536073758) (lf 1008923970718318650) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 15235375299) (lf 7231799298206673846292) (lf 15235375299) (lf 15235375299)) (lf 16175177901) (lf 3539321))) (node (node (node (lf 4630585349) (lf 774704903452196892) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 1035947767908483156) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843418185) (lf 999900283084193824) (lf 62127843418185) (lf 62127843418185)) (lf 2007229)) (node (node (lf 1695879) (lf 8855247897879028072492) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 7305577260705321746440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 122060489179290) (lf 3162395)) (node (node (lf 1269787) (lf 9150566944242804670516) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 7453367386077380771848) (lf 864795044384964764) (lf 864795044384964764)) (lf 9003074083391570215076) (lf 3211601)) (node (node (lf 11476967587) (lf 1035933474257207360) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 7305703368091958116372) (lf 47833655337027) (lf 47833655337027)) (lf 132507192058031) (lf 864776894657298439))) (node (node (node (lf 1105927) (lf 85767544586268) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 8486484176279750525014) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 936849888703545382) (lf 6107619411) (lf 6107619411)) (lf 2105537)) (node (node (lf 1812111379) (lf 1008900880974053420) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 7305604282303086018568) (lf 103915996995749) (lf 103915996995749)) (lf 105784551419033653416149022) (lf 3227943)) (node (node (lf 18143888187405) (lf 1080963973643862070) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 7010429357724455305228) (lf 175926222913568) (lf 175926222913568)) (lf 127008828350631) (lf 3342687)) (node (node (lf 15369281699) (lf 117653516157000) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 7674539171474529533974) (lf 44535120437257) (lf 44535120437257)) (lf 16175194289) (lf 981884783653765174)))) (node (node (node (node (lf 548869) (lf 123154631229516) (lf 548869) (lf 548869)) (node (lf 12416508069) (lf 123151745450060) (lf 12416508069) (lf 12416508069)) (node (lf 5436448837) (lf 7674638250666331865110) (lf 5436448837) (lf 5436448837)) (lf 1728691)) (node (node (lf 1155211) (lf 1080949679992700956) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 134702523547656) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672326) (lf 936856486981271620) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178761)) (node (node (lf 99516339626131) (lf 8855256909476329340980) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 7305658325498614562824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 141302345490641) (lf 3522871)) (node (node (lf 6375612447) (lf 131948912115770) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 7010501415318493364236) (lf 5570601027) (lf 5570601027)) (lf 131407411962027) (lf 3457393))) (node (node (node (lf 1597575) (lf 1035947770123173978) (lf 1597575) (lf 1597575)) (node (lf 828759099600830600) (lf 1035951066443415628) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966989007) (lf 999900282681540634) (lf 14966989007) (lf 14966989007)) (lf 2023607)) (node (node (lf 385031) (lf 8855419025868775440412) (lf 385031) (lf 385031)) (node (lf 11879702701) (lf 6493884492663606050824) (lf 11879702701) (lf 11879702701)) (lf 2040033) (lf 3293455)) (node (node (lf 12416458903) (lf 1026919677798481972) (lf 12416458903) (lf 12416458903)) (node (lf 1581241) (lf 882806691161735176) (lf 1581241) (lf 1581241)) (lf 15772442819) (lf 3227975)) (node (node (lf 123705863938193) (lf 1035951066443415610) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412161093) (lf 828747003763834900) (lf 46734412161093) (lf 46734412161093)) (lf 62129856929895) (lf 3383707))) (node (node (node (lf 2483200005) (lf 8486276978811053899804) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 1026943867054456916) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220488) (lf 8191246169420499304480) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16577847519)) (node (node (lf 10805715085) (lf 94563100737580) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 5682272789415183171592) (lf 3557187603) (lf 3557187603)) (lf 745557) (lf 3293467)) (node (node (lf 85232590957989897410068490) (lf 1026920777309962294) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 7674737322161552801800) (lf 35738356211743) (lf 35738356211743)) (lf 61029808136231) (lf 3342673)) (node (node (lf 12013887651) (lf 981890277923520576) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 936849887495585812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040943823) (lf 85771235786780))) (node (node (node (lf 581639) (lf 864776895462899740) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 8412724223781565628506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 8191237165519779430438) (lf 14698602707) (lf 14698602707)) (lf 17248952545)) (node (node (lf 5570224147) (lf 1116987273641558060) (lf 5570224147) (lf 5570224147)) (node (lf 9002857884217955877012) (lf 6493974564656153624584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123710025195735) (lf 3162411)) (node (node (lf 88521223397517) (lf 1026920777310175286) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 7674512144379207122956) (lf 106115691389089) (lf 106115691389089)) (lf 16175128805) (lf 3424613)) (node (node (lf 15369347237) (lf 126450682921032) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 7010483406417541988374) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17248952529) (lf 105562445086784)))) (node (node (node (node (lf 548875) (lf 119856096297044) (lf 548875) (lf 548875)) (node (lf 12416508041) (lf 131948912214092) (lf 12416508041) (lf 12416508041)) (node (lf 5436465227) (lf 999900282413105174) (lf 5436465227) (lf 5436465227)) (lf 2007221)) (node (node (lf 1155085) (lf 1008892084881096732) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1103490770289606676) (lf 12819226795) (lf 12819226795)) (node (lf 14430134471) (lf 936857586492899398) (lf 14430134471) (lf 14430134471)) (lf 3293449)) (node (node (lf 99516339626117) (lf 1026919677798334516) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 828755799051681800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 141302345375905) (lf 3244351)) (node (node (lf 4228112407) (lf 125351037075514) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 7231916387398939181068) (lf 13356277955) (lf 13356277955)) (lf 1071986469458690218) (lf 3506547))) (node (node (node (lf 1335443) (lf 1035951068658057312) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 1117018059967332428) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 6272640670563140157472) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 9961593105864873558022) (lf 8855446047466539712540) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12953460909) (lf 5534689829625983565832) (lf 12953460909) (lf 12953460909)) (lf 6107586587) (lf 3227925)) (node (node (lf 12416458901) (lf 981883680853753908) (lf 12416458901) (lf 12416458901)) (node (lf 1414164371814629402) (lf 1071957875511640072) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 195719848542276) (lf 3408201)) (node (node (lf 15101075617) (lf 1053968763756265530) (lf 15101075617) (lf 15101075617)) (node (lf 97926090784102505085681668) (lf 7674584206371291693076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61030076833839) (lf 9060319243))) (node (node (node (lf 11074084997) (lf 8264952078723155656732) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458380) (lf 1117015860944044116) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132506252353681) (lf 891813892295540772) (lf 132506252353681) (lf 132506252353681)) (lf 140753999085790)) (node (node (lf 11879456905) (lf 1116987273641410604) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 6493929528659879837704) (lf 12148170899) (lf 12148170899)) (lf 794701) (lf 3244321)) (node (node (lf 981870491076804746) (lf 100061195862070) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953575599) (lf 5534689831825006821388) (lf 12953575599) (lf 12953575599)) (lf 15504007367) (lf 3359063)) (node (node (lf 55528894275619) (lf 1053947873035190336) (lf 55528894275619) (lf 55528894275619)) (node (lf 963883583311200390) (lf 7674728321559367811092) (lf 963883583311200390) (lf 963883583311200390)) (lf 8855513644349823500462) (lf 94567060308012))) (node (node (node (lf 1630343) (lf 8412580074508629049372) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8634112174264247173210) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 936849888971980842) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 10403111059) (lf 1026915279752036396) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 7305631303900850290696) (lf 34638307581975) (lf 34638307581975)) (lf 15101321423) (lf 3309867)) (node (node (lf 103914386186381) (lf 8043744286519220420662) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 6051207673089068548108) (lf 106115557105825) (lf 106115557105825)) (lf 2040039) (lf 3408231)) (node (node (lf 125906229436549) (lf 117653516222536) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509461699) (lf 8191075027137100775446) (lf 129206509461699) (lf 129206509461699)) (lf 974899) (lf 9328754760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 1080981565829988428) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 7674728322658879438870) (lf 5302214727) (lf 5302214727)) (lf 8121147447)) (node (node (lf 9887797121271134789642) (lf 1080949679992766492) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16040583343) (lf 134703463465030) (lf 16040583343) (lf 16040583343)) (node (lf 16577650887) (lf 999913478834339920) (lf 16577650887) (lf 16577650887)) (lf 3244301)) (node (node (lf 10256777031044682629126) (lf 8043645206227906461748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 7010555456314998652936) (lf 12953526455) (lf 12953526455)) (lf 7181492323) (lf 3440961)) (node (node (lf 53330676293663) (lf 123151745450042) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 936849886958714892) (lf 13624729795) (lf 13624729795)) (lf 16175177963) (lf 3424633))) (node (node (node (lf 1089541) (lf 6715389547731715719196) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 1080981565829988436) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 7010528447911373914144) (lf 1712209) (lf 1712209)) (lf 3080313)) (node (node (lf 1695889) (lf 810742496027377708) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 6493920521460625080328) (lf 12953460881) (lf 12953460881)) (lf 122610245001371) (lf 3227927)) (node (node (lf 1319049) (lf 1053941275965423668) (lf 1319049) (lf 1319049)) (node (lf 12953559197) (lf 7674701293364533772296) (lf 12953559197) (lf 12953559197)) (lf 125909316706469) (lf 3244363)) (node (node (lf 2617548835) (lf 963875879145537600) (lf 2617548835) (lf 2617548835)) (node (lf 125357547602052) (lf 7674593213570546450452) (lf 125357547602052) (lf 125357547602052)) (lf 16175194347) (lf 136348502523915))) (node (node (node (lf 13221601413) (lf 8043600157037493141532) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1117019159478976596) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 855785095410728998) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 135255903944894)) (node (node (lf 14027202705) (lf 94563637723180) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 7674521149379438624776) (lf 1482805) (lf 1482805)) (lf 630813) (lf 3227941)) (node (node (lf 18143888236557) (lf 1008906378532192310) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 6124985642184786214924) (lf 35738356162593) (lf 35738356162593)) (lf 16040911015) (lf 3162463)) (node (node (lf 10773348923200854310916) (lf 8486484164185122619456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 7674755343157132083220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 202317723713584) (lf 1026915282100977708))) (node (node (node (lf 1188989884648439812) (lf 1008892084880998428) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7449485359) (lf 8486529217773582450784) (lf 7449485359) (lf 7449485359)) (node (lf 5704818709) (lf 999900284157935664) (lf 5704818709) (lf 5704818709)) (lf 3293443)) (node (node (lf 14161240211) (lf 8043744281021662281772) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 8781370829800298774536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14967038159) (lf 3244337)) (node (node (lf 720662262378037388) (lf 9150566945342316298294) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595545776) (lf 7231799293808627335180) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136355549855972) (lf 3457387)) (node (node (lf 10847144912193109417990) (lf 126450682986568) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053955576127045770) (lf 7674584207470803320854) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2023669) (lf 123154362794056))))) (node (node (node (node (node (lf 90117) (lf 9328820300) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 1117018059967332424) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996997) (lf 8191102048734865047574) (lf 5167996997) (lf 5167996997)) (lf 2023603)) (node (node (lf 221195) (lf 1026906483658948636) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1103458883646619656) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 936853188446388286) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 10182836931262867980292) (lf 819754093328646196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841239) (lf 828753600028393480) (lf 105015642841239) (lf 105015642841239)) (lf 15101321425) (lf 3522869)) (node (node (lf 2214846491) (lf 5100863546) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 6125039685380314759180) (lf 1597507) (lf 1597507)) (lf 1630361895557480490) (lf 3375473))) (node (node (node (lf 1597573) (lf 1035945571099918422) (lf 1597573) (lf 1597573)) (node (lf 1515697) (lf 1080983764853276748) (lf 1515697) (lf 1515697)) (node (lf 7449862223) (lf 828753601236353050) (lf 7449862223) (lf 7449862223)) (lf 16712130743)) (node (node (lf 702640716170477700) (lf 8265123215508996046876) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369129474381430828) (lf 5903588682303826657288) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 16711950551) (lf 3211535)) (node (node (lf 963870385950048390) (lf 963869282075770932) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526453) (lf 8191147077034557440008) (lf 12953526453) (lf 12953526453)) (lf 15772475619) (lf 3227973)) (node (node (lf 10805813393) (lf 1026940568519524410) (lf 10805813393) (lf 10805813393)) (node (lf 8338874188302428700867) (lf 7305586274501646270484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906676909) (lf 3187075))) (node (node (node (lf 1409392645) (lf 7895981168451274506268) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 1053962166686400596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192781) (lf 7305793446681575456800) (lf 62128917192781) (lf 62128917192781)) (lf 1941693)) (node (node (lf 1695919) (lf 819749695282135084) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 7674512142180183867400) (lf 1466419) (lf 1466419)) (lf 120410617757850) (lf 3195163)) (node (node (lf 50031738724379) (lf 8634112153373526245428) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 8191237149027105013768) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3244369)) (node (node (lf 12013838499) (lf 1053947873035124800) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 7674638249566820237332) (lf 56629748359235) (lf 56629748359235)) (lf 16175194319) (lf 85770967285788))) (node (node (node (lf 73735) (lf 981870486714007580) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 8634058128869695373398) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 999900283486847014) (lf 5839151171) (lf 5839151171)) (lf 17249018097)) (node (node (lf 3422724115) (lf 1026915279751970860) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 7674539163777948139528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12913153249393756454942) (lf 3260711)) (node (node (lf 2214830101) (lf 963870381587464246) (lf 2214830101) (lf 2214830101)) (node (lf 106115691421881) (lf 7231790286609372577804) (lf 106115691421881) (lf 106115691421881)) (lf 131407143297191) (lf 3514795)) (node (node (lf 125906229436579) (lf 119852807848008) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477224663142154308) (lf 6051252714582900473878) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 132507191877809) (lf 1008906381149601846)))) (node (node (node (node (lf 548871) (lf 125353386082380) (lf 548871) (lf 548871)) (node (lf 1368229) (lf 125351037141068) (lf 1368229) (lf 1368229)) (node (lf 44535388872717) (lf 882806692101259286) (lf 44535388872717) (lf 44535388872717)) (lf 1108019663920054450)) (node (node (lf 1269899) (lf 1116978477548535836) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 1103489669972656136) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 999906881764573252) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211529)) (node (node (lf 10537312389) (lf 864790088797077556) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 7453232278088559411208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123710025113761) (lf 3359035)) (node (node (lf 2080595991) (lf 5637767226) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 828753600296828940) (lf 5033746499) (lf 5033746499)) (lf 131407411765419) (lf 3482023))) (node (node (node (lf 1204363) (lf 1035947770391609434) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1053965465221333068) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 6125057710773940551712) (lf 16040730831) (lf 16040730831)) (lf 16577781975)) (node (node (lf 385055) (lf 9150566931048665137180) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 828739306377019400) (lf 106114751783085) (lf 106114751783085)) (lf 16644833494) (lf 3326223)) (node (node (lf 1319063) (lf 1035926877187440692) (lf 1319063) (lf 1319063)) (node (lf 2039993) (lf 891813890416492552) (lf 2039993) (lf 2039993)) (lf 15772442787) (lf 3260743)) (node (node (lf 123708011454621) (lf 1053965465221333050) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 7305631310497920057364) (lf 55530505183301) (lf 55530505183301)) (lf 62129856929871) (lf 100064618266635))) (node (node (node (lf 4630683653) (lf 8633850931400998748188) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 1035951066443415636) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771788) (lf 828753601907441700) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16577847487)) (node (node (lf 11879456909) (lf 94563637608492) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 5903633718300100444168) (lf 3959873587) (lf 3959873587)) (lf 745549) (lf 3326235)) (node (node (lf 120407060603027) (lf 864791189114060854) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 8191246156226359771144) (lf 34638576148527) (lf 34638576148527)) (lf 13208400242012121219142) (lf 3277139)) (node (node (lf 15235113123) (lf 1008911876090396736) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 7305766418486741418004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943791) (lf 981870490002604060))) (node (node (node (lf 1122439) (lf 864776895999770652) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 8486511200076538052698) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 7674737338654227218470) (lf 14430134467) (lf 14430134467)) (lf 17248952513)) (node (node (lf 10403094675) (lf 963864884029325356) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 828750301493461000) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123710025195727) (lf 3195179)) (node (node (lf 103914654638235) (lf 1035927976699134006) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691323553) (lf 8191020978444014092300) (lf 106115691323553) (lf 106115691323553)) (lf 1892581) (lf 3457381)) (node (node (lf 12148056197) (lf 128649974612040) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 7231844335302459260950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16174948529) (lf 981890281211904064)))) (node (node (node (node (lf 286739) (lf 123154362794068) (lf 286739) (lf 286739)) (node (lf 1515687) (lf 136347495596108) (lf 1515687) (lf 1515687)) (node (lf 5436465223) (lf 7305766419586253045782) (lf 5436465223) (lf 5436465223)) (lf 2023543)) (node (node (lf 9887652997285959254020) (lf 1026906483659014172) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452267) (lf 1103489670912180246) (lf 16040452267) (lf 16040452267)) (node (lf 14967038151) (lf 999907981276201030) (lf 14967038151) (lf 14967038151)) (lf 3326217)) (node (node (lf 810733704834072708) (lf 1035926877187293236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 7231889363602151653384) (lf 106115288719541) (lf 106115288719541)) (lf 1153045214564843680) (lf 3350935)) (node (node (lf 6375596055) (lf 128649974612026) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 882806691430170636) (lf 13624713411) (lf 13624713411)) (lf 1071986469458493610) (lf 3252619))) (node (node (node (lf 1597587) (lf 1080987064931844192) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1117019159478976588) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 828753601639006240) (lf 14966972615) (lf 14966972615)) (lf 25233924214)) (node (node (lf 1187979) (lf 9150593952646429409308) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 5682263782215928414216) (lf 11879686289) (lf 11879686289)) (lf 52232909840411) (lf 3277077)) (node (node (lf 1319061) (lf 1008905279020630068) (lf 1319061) (lf 1319061)) (node (lf 1414162721943142426) (lf 7231979435594699227144) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 195719848542244) (lf 3457353)) (node (node (lf 123708011454609) (lf 105558217130048) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681079912863791333380) (lf 828753600833699860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110620845065368920025317422) (lf 9060384779))) (node (node (node (lf 13221568645) (lf 8412526031313100505116) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 1053967664244621396) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429430990) (lf 936849888569327652) (lf 131956429430990) (lf 131956429430990)) (lf 140753999085758)) (node (node (lf 14026940553) (lf 864785692092792876) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 828744803935240200) (lf 12282388643) (lf 12282388643)) (lf 794653) (lf 3277089)) (node (node (lf 119857170497674) (lf 100061195894838) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819292335) (lf 5682263784414951669772) (lf 12819292335) (lf 12819292335)) (lf 15504007335) (lf 3408215)) (node (node (lf 55528894341157) (lf 1080969471202066496) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 8191237155624174780436) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1974385) (lf 94567060373548))) (node (node (node (lf 1122313) (lf 8633941003393546321948) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 8855491117547673960538) (lf 3288719403) (lf 3288719403)) (node (lf 981902380672499858) (lf 882806693846089776) (lf 981902380672499858) (lf 981902380672499858)) (lf 3195139)) (node (node (lf 12013723795) (lf 1035922479140995116) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 7453205256490795139080) (lf 65424633159703) (lf 65424633159703)) (lf 122610245099727) (lf 3391789)) (node (node (lf 88521223348365) (lf 8486466144289054965814) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695665) (lf 6272568601973985820684) (lf 141300197695665) (lf 141300197695665)) (lf 1974501) (lf 3457383)) (node (node (lf 8412526040113556504708) (lf 119852807913544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314800843) (lf 6272631657866327261206) (lf 129207314800843) (lf 129207314800843)) (lf 811059) (lf 9060384840)))) (node (node (node (node (lf 1106053) (lf 126450682986507) (lf 1106053) (lf 1106053)) (node (lf 1450149) (lf 1008926169741606988) (lf 1450149) (lf 1450149)) (node (lf 6375989323) (lf 7674737329858134196246) (lf 6375989323) (lf 6375989323)) (lf 7986798679)) (node (node (lf 95117487743109) (lf 1116978477548601372) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 134704134553680) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 1071971072872398928) (lf 14430036119) (lf 14430036119)) (lf 3260685)) (node (node (lf 10256777044239291965446) (lf 98961147363380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 7231916385199915925512) (lf 12953526455) (lf 12953526455)) (lf 15504023779) (lf 3522881)) (node (node (lf 1297071879269629980) (lf 125351037141050) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 14161600707) (lf 999900281742016524) (lf 14161600707) (lf 14161600707)) (lf 15906726117) (lf 3449251))) (node (node (node (lf 872488965) (lf 774704901707366428) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 1117010363385823316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750412361) (lf 882806692772347936) (lf 53331750412361) (lf 53331750412361)) (lf 2039993)) (node (node (lf 1433739) (lf 810742496564248620) (lf 1433739) (lf 1433739)) (node (lf 16174817457) (lf 828743704423596040) (lf 16174817457) (lf 16174817457)) (lf 120410684874907) (lf 3277079)) (node (node (lf 1515681) (lf 1080962874132299828) (lf 1515681) (lf 1515681)) (node (lf 12685058221) (lf 8191210127429340741640) (lf 12685058221) (lf 12685058221)) (lf 15906676933) (lf 3293515)) (node (node (lf 2885984291) (lf 981890277923455040) (lf 2885984291) (lf 2885984291)) (node (lf 125357547602052) (lf 8781397857995132813332) (lf 125357547602052) (lf 125357547602052)) (lf 132507192090831) (lf 819740897712504839))) (node (node (node (lf 11074183301) (lf 8264961085922410414108) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 1080992560946430036) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429430928) (lf 882806693175001126) (lf 131956429430928) (lf 131956429430928)) (lf 2105593)) (node (node (lf 7674638256168252833928) (lf 1116987273641525292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856932) (lf 8191029983444245594120) (lf 169328347856932) (lf 169328347856932)) (lf 12839366270349736509468) (lf 3260709)) (node (node (lf 2214830107) (lf 1026920777310109750) (lf 2214830107) (lf 2214830107)) (node (lf 175926223028272) (lf 6272559594774731063308) (lf 175926223028272) (lf 175926223028272)) (lf 16577781959) (lf 3244383)) (node (node (lf 10773348927598900822020) (lf 8855419045659984740416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 8191291198819703324692) (lf 44535120453701) (lf 44535120453701)) (lf 202317723467824) (lf 1053936877918584843))) (node (node (node (lf 145140366778374) (lf 85767544733724) (lf 145140366778374) (lf 145140366778374)) (node (lf 3154468903) (lf 8634103170363527299168) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 7305793455477668479024) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 8855419034664868462636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 6272631650169745866760) (lf 105015777091763) (lf 105015777091763)) (lf 1008928926708973774) (lf 3260721)) (node (node (lf 846764701413228692) (lf 8855446061760190873654) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595545760) (lf 7674521151578461880332) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1925227) (lf 3162479)) (node (node (lf 88859811120685952352403462) (lf 128649974677576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 8191093041535610290198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007251) (lf 125353386082376))))) (node (node (node (node (node (lf 155653) (lf 119856096297036) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 117653516222540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 6494019608349008805910) (lf 42336231399437) (lf 42336231399437)) (lf 1859795)) (node (node (lf 352267) (lf 1035913683047907356) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1103463281693196296) (lf 7449600047) (lf 7449600047)) (node (lf 65427317907479) (lf 891820490707484740) (lf 65427317907479) (lf 65427317907479)) (lf 3547567)) (node (node (lf 10182981046450943836164) (lf 819754093865517108) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 7010510420318724866056) (lf 105015642742935) (lf 105015642742935)) (lf 17248821471) (lf 3359031)) (node (node (lf 2214846487) (lf 5637734458) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 7231844329804901122060) (lf 4765294659) (lf 4765294659)) (lf 131407546245323) (lf 3408241))) (node (node (node (lf 1204359) (lf 1117010363385823243) (lf 1204359) (lf 1204359)) (node (lf 1450121) (lf 1117012562409111628) (lf 1450121) (lf 1450121)) (node (lf 14027448523) (lf 891813891624452122) (lf 14027448523) (lf 14027448523)) (lf 2023655)) (node (node (lf 774698310208405636) (lf 8412697168098940895260) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369155862660497452) (lf 6051162634893771505672) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1843415) (lf 3244303)) (node (node (lf 10805764245) (lf 981883680853688372) (lf 10805764245) (lf 10805764245)) (node (lf 1515701) (lf 8781442887394336833544) (lf 1515701) (lf 1515701)) (lf 15504007363) (lf 3162439)) (node (node (lf 12953329821) (lf 1080983764853276730) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 7674521155976508391444) (lf 1613893) (lf 1613893)) (lf 1080994218402152620) (lf 3219847))) (node (node (node (lf 2483134469) (lf 8043555121041219354652) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1080983764853276756) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 7674728328156437577760) (lf 62128917192777) (lf 62128917192777)) (lf 140753864851644)) (node (node (lf 927837190414745734) (lf 819749695819005996) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691421747) (lf 8191020976244990836744) (lf 3691421747) (lf 3691421747)) (lf 999919527894007962) (lf 3244315)) (node (node (lf 85231410240267290920763402) (lf 100061195747382) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 8781532959386884407304) (lf 35738356244535) (lf 35738356244535)) (lf 61029808365639) (lf 3260753)) (node (node (lf 15235063971) (lf 1080969471202000960) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 882806691967041556) (lf 47834058006599) (lf 47834058006599)) (lf 16175194287) (lf 85771235721244))) (node (node (node (lf 188423) (lf 1008892084880883740) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 9150566962934502342742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 1071957877524906022) (lf 5839151123) (lf 5839151123)) (lf 17249018081)) (node (node (lf 5570207763) (lf 1035922479140929580) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 6051252706886319079432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12913153249393488019486) (lf 3309863)) (node (node (lf 2214830093) (lf 981884780365381686) (lf 2214830093) (lf 2214830093)) (node (lf 106115691421857) (lf 7305577262904345001996) (lf 106115691421857) (lf 106115691421857)) (lf 135805189808295) (lf 3375461)) (node (node (lf 12148121765) (lf 123151745384520) (lf 12148121765) (lf 12148121765)) (node (lf 1477224663142154248) (lf 6125039690877872898070) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16175177937) (lf 123154631229498)))) (node (node (node (node (lf 155659) (lf 126450682920971) (lf 155659) (lf 155659)) (node (lf 12416589991) (lf 126450682986572) (lf 12416589991) (lf 12416589991)) (node (lf 5436448781) (lf 891813891356016662) (lf 5436448781) (lf 5436448781)) (lf 2040053)) (node (node (lf 1400971) (lf 963856087936303132) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1103463281961631756) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419007622332438) (lf 1071964475802632260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227913)) (node (node (lf 12147990677) (lf 98961147248692) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 7674593206973476683784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17248821457) (lf 3391803)) (node (node (lf 4228112411) (lf 119852807847994) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 7231871351402665394188) (lf 5570617411) (lf 5570617411)) (lf 129207851638955) (lf 3359091))) (node (node (node (lf 1335435) (lf 1117012563684425818) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 1080987063388209228) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 7231862355198526914592) (lf 13893198023) (lf 13893198023)) (lf 16577781943)) (node (node (lf 647199) (lf 8412724189696705167388) (lf 647199) (lf 647199)) (node (lf 16174686383) (lf 7305541231908302716936) (lf 16174686383) (lf 16174686383)) (lf 1794139) (lf 3178773)) (node (node (lf 1237129) (lf 1053941275965358132) (lf 1237129) (lf 1237129)) (node (lf 34638576050203) (lf 936849886690279432) (lf 34638576050203) (lf 34638576050203)) (lf 8634112179769926238370) (lf 3293511)) (node (node (lf 12953329809) (lf 1080987063388209210) (lf 12953329809) (lf 12953329809)) (node (lf 55531042054213) (lf 7674566191972782178324) (lf 55531042054213) (lf 55531042054213)) (lf 62129856929839) (lf 105562176487435))) (node (node (node (lf 4630814725) (lf 810733699934355484) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 1053965465221333076) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771784) (lf 7231889378995314442276) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16577716415)) (node (node (lf 14026940557) (lf 981879282807029804) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 6051207670890045292552) (lf 12282405043) (lf 12282405043)) (lf 745501) (lf 3178785)) (node (node (lf 85772310036618) (lf 864791189650931766) (lf 85772310036618) (lf 85772310036618)) (node (lf 11732417495893667069982) (lf 8781541966586139164680) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 13208400242012121219110) (lf 3391829)) (node (node (lf 8338730055520019054755) (lf 1026926274868314176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 7674701299961603538964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040911055) (lf 1008892087498440732))) (node (node (node (lf 1237127) (lf 8043645193033766928412) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 8855446081551400173658) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 882806693443436586) (lf 14430134419) (lf 14430134419)) (lf 17248821441)) (node (node (lf 12013707411) (lf 981879282807242796) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7010483398720960593928) (lf 1499191) (lf 1499191)) (lf 15101321435) (lf 3244331)) (node (node (lf 86322065875085) (lf 1053942375477051446) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744801) (lf 8781316788803793485836) (lf 141300197744801) (lf 141300197744801)) (lf 16712081639) (lf 3539301)) (node (node (lf 15369412773) (lf 131948912148552) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 7305631311597431685142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9445818464107209818288) (lf 1008911878707740736)))) (node (node (node (node (lf 548883) (lf 123154631229524) (lf 548883) (lf 548883)) (node (lf 1368201) (lf 981902372551442508) (lf 1368201) (lf 1368201)) (node (lf 6376005711) (lf 8191210135125922136086) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 9887797112474035109892) (lf 1035913683047972892) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819226791) (lf 134702523793446) (lf 12819226791) (lf 12819226791)) (node (lf 16577716439) (lf 1071965575314260038) (lf 16577716439) (lf 16577716439)) (lf 3178765)) (node (node (lf 1237015) (lf 1080962874132086836) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 7305676339897124077576) (lf 12416639157) (lf 12416639157)) (lf 6913040483) (lf 3375425)) (node (node (lf 6375858207) (lf 131948912148538) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 891813890684928012) (lf 14161584323) (lf 14161584323)) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 1597603) (lf 1117015861950873696) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 981902372551442516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 7231871362397781671968) (lf 16040714439) (lf 16040714439)) (lf 25233924214)) (node (node (lf 1187975) (lf 8634103132980131954716) (lf 1187975) (lf 1187975)) (node (lf 16174686381) (lf 5903624711100845686792) (lf 16174686381) (lf 16174686381)) (lf 122610245066955) (lf 3162391)) (node (node (lf 1220745) (lf 1026919677798547508) (lf 1220745) (lf 1220745)) (node (lf 12953559221) (lf 7305766411889671651336) (lf 12953559221) (lf 12953559221)) (lf 1603336999258325028) (lf 3162443)) (node (node (lf 1008911880453062800) (lf 105558754000960) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15302435010) (lf 7231871355800711905300) (lf 15302435010) (lf 15302435010)) (lf 13503521126143666798638) (lf 117656804573195))) (node (node (node (lf 10000375941) (lf 819740899189112860) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1117018059967332436) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329751184) (lf 828755801064947750) (lf 123159329751184) (lf 123159329751184)) (lf 140753998954686)) (node (node (lf 11879587985) (lf 9150449846254446313516) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 7231799291609604079624) (lf 12282388627) (lf 12282388627)) (lf 696397) (lf 3326241)) (node (node (lf 1286173) (lf 963870381587398710) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 5903624713299868942348) (lf 105565935550638) (lf 105565935550638)) (lf 16577847527) (lf 3490135)) (node (node (lf 55528894275589) (lf 1116998268757901376) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035945575395639430) (lf 7674737328758622568468) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129856716849) (lf 963864887317676076))) (node (node (node (lf 145136138895364) (lf 85767007830044) (lf 145136138895364) (lf 145136138895364)) (node (lf 3288719399) (lf 9150639022727563657306) (lf 3288719399) (lf 3288719399)) (node (lf 5704933445) (lf 891813893100847152) (lf 5704933445) (lf 5704933445)) (lf 3227907)) (node (node (lf 14161207443) (lf 1080958476085788716) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 7674566185375712411656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14967070935) (lf 3178801)) (node (node (lf 103914654638221) (lf 8486484158687564480566) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197630113) (lf 6493929530858903093260) (lf 141300197630113) (lf 141300197630113)) (lf 2040037) (lf 3391851)) (node (node (lf 10846928735012479320070) (lf 123151745450056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 6493992586751244533782) (lf 129207314768067) (lf 129207314768067)) (lf 679987) (lf 9328820296)))) (node (node (node (node (lf 1138821) (lf 981902375571374166) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 1026940568519524428) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 8191246163922941165590) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 95118293082253) (lf 8043744272225569259548) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 5460866824533992112136) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577650839) (lf 8191246189211708604484) (lf 16577650839) (lf 16577650839)) (lf 3293453)) (node (node (lf 84023517546408279781031942) (lf 98961684234292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515703) (lf 7305703361494888349704) (lf 1515703) (lf 1515703)) (lf 15772459235) (lf 3547567)) (node (node (lf 1297089471455674396) (lf 128649974677562) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 15235342531) (lf 7305793435686459179020) (lf 15235342531) (lf 15235342531)) (lf 15906726061) (lf 3473785))) (node (node (node (lf 1409359877) (lf 7084324429206577840156) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 1008926169741606996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434569) (lf 891813892027105312) (lf 62127843434569) (lf 62127843434569)) (lf 2105581)) (node (node (lf 1695883) (lf 8043591158634331406380) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 7010429355525432049672) (lf 16174686353) (lf 16174686353)) (lf 122060489244874) (lf 3293463)) (node (node (lf 1515657) (lf 8043744285419708792884) (lf 1515657) (lf 1515657)) (node (lf 12685058205) (lf 8781505937789120135176) (lf 12685058205) (lf 12685058205)) (lf 15906676901) (lf 3342667)) (node (node (lf 2886000675) (lf 1008911876090331200) (lf 2886000675) (lf 2886000675)) (node (lf 15302434948) (lf 7305676346494193844244) (lf 15302434948) (lf 15302434948)) (lf 132507192090799) (lf 85765799510023))) (node (node (node (lf 13221666949) (lf 8412535038512355262492) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 1117024657037197396) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 891813892429758502) (lf 5839167571) (lf 5839167571)) (lf 2105585)) (node (node (lf 1204243) (lf 94563637755948) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 5903651732698609958920) (lf 169328347856916) (lf 169328347856916)) (lf 1826911) (lf 3162407)) (node (node (lf 15944730714125) (lf 1035927976699068470) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 6493920523659648335884) (lf 175926223028256) (lf 175926223028256)) (lf 15503777959) (lf 3277151)) (node (node (lf 11611185315) (lf 8855446067257749012544) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 8781587009179482718228) (lf 40136939708425) (lf 40136939708425)) (lf 16175194349) (lf 98965375254580))) (node (node (node (lf 1122437) (lf 963856087936237596) (lf 1122437) (lf 1122437)) (node (lf 4228243499) (lf 8855473106447699329120) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 7674728336952530599984) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 1220629) (lf 8412724198492798189612) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 6493992579054663139336) (lf 105015777091751) (lf 105015777091751)) (lf 1843297) (lf 3309873)) (node (node (lf 846764701413228684) (lf 8486529194683838267446) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595480224) (lf 6272586616372495335436) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 61030076604459) (lf 3285391)) (node (node (lf 12282290339) (lf 131948912214088) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 828753600967917590) (lf 44535388921925) (lf 44535388921925)) (lf 2007219) (lf 5637767175))))) (node (node (node (node (node (lf 286725) (lf 123154362794060) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 119852807913548) (lf 11879637157) (lf 11879637157)) (node (lf 5167996941) (lf 7305703369191469744150) (lf 5167996941) (lf 5167996941)) (lf 1859763)) (node (node (lf 614411) (lf 1053928081825824796) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1103464381204840456) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 909834889216999492) (lf 65426780905495) (lf 65426780905495)) (lf 3383707)) (node (node (lf 12147925139) (lf 8412535051706494795828) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322647) (lf 7231871349203642138632) (lf 135802505322647) (lf 135802505322647)) (lf 15101321377) (lf 3408183)) (node (node (lf 4228128799) (lf 123151745351738) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 7305631306099873546252) (lf 5033730115) (lf 5033730115)) (lf 131407411962059) (lf 3441009))) (node (node (node (lf 1335431) (lf 1008926172358901850) (lf 1335431) (lf 1335431)) (node (lf 1515657) (lf 1026943867054456908) (lf 1515657) (lf 1515657)) (node (lf 14027448519) (lf 936849887898239002) (lf 14027448519) (lf 14027448519)) (lf 2023639)) (node (node (lf 774704907479523466) (lf 8486484144393913319452) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1369155863667154990) (lf 6272523563778688778248) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 2040023) (lf 3260687)) (node (node (lf 1237141) (lf 1008905279020564532) (lf 1237141) (lf 1237141)) (node (lf 16711622837) (lf 855785093397463048) (lf 16711622837) (lf 16711622837)) (lf 15504007331) (lf 3211591)) (node (node (lf 15100813469) (lf 1026943867054456890) (lf 15100813469) (lf 15100813469)) (node (lf 46734143692867) (lf 8191029990041315360788) (lf 46734143692867) (lf 46734143692867)) (lf 1957999) (lf 3416479))) (node (node (node (lf 4630618117) (lf 8412490002516081475612) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1117012562409111636) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292552) (lf 8191237162221244547104) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 17248936127)) (node (node (lf 9731940489) (lf 9150404810258172526636) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 8781316786604770230280) (lf 3959857203) (lf 3959857203)) (lf 794715) (lf 3277083)) (node (node (lf 85232590831888008332066826) (lf 981884780365168694) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 7453376393276635529224) (lf 35738356211759) (lf 35738356211759)) (lf 61029808365607) (lf 3293521)) (node (node (lf 11476983971) (lf 963875879145603136) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 891813891221798932) (lf 56630687899719) (lf 56630687899719)) (lf 16040943847) (lf 85770967351324))) (node (node (node (lf 319495) (lf 1026906483658801180) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 8855446079352376918102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102157552558725185994768402) (lf 7674728331454972461094) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17249018049)) (node (node (lf 1812127763) (lf 1080958476085723180) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 6125039683181291503624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12913148743045081579550) (lf 3326247)) (node (node (lf 88521223397525) (lf 1008906378532257846) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 7453151215494289850380) (lf 106115691389105) (lf 106115691389105)) (lf 9076870067985174806694) (lf 3391845)) (node (node (lf 11611185285) (lf 125351037075528) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 6493974572352735019030) (lf 1663051) (lf 1663051)) (lf 132507057660081) (lf 105557948629003)))) (node (node (node (node (lf 286731) (lf 131950455947340) (lf 286731) (lf 286731)) (node (lf 1450151) (lf 128649974677580) (lf 1450151) (lf 1450151)) (node (lf 1695823) (lf 936849887629803542) (lf 1695823) (lf 1695823)) (lf 2007269)) (node (node (lf 1663115) (lf 981870486714220572) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1103489670777962516) (lf 11745452199) (lf 11745452199)) (node (lf 14967038163) (lf 909835988728627270) (lf 14967038163) (lf 14967038163)) (lf 3260681)) (node (node (lf 12147925125) (lf 98961684119604) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 6494019600652427411464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101206689) (lf 3473723)) (node (node (lf 6375596059) (lf 123151745384506) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 7010555458514021908492) (lf 6644359235) (lf 6644359235)) (lf 1071986469458690250) (lf 3391859))) (node (node (node (lf 1597579) (lf 1026943869403299936) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 1117015860944044108) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 7305649331493499338784) (lf 14966972619) (lf 14966972619)) (lf 16577650871)) (node (node (lf 647215) (lf 8486511165991677591580) (lf 647215) (lf 647215)) (node (lf 132504104607919) (lf 7674476113383164837896) (lf 132504104607919) (lf 132504104607919)) (lf 6107586635) (lf 3195157)) (node (node (lf 1515671) (lf 1080962874132234292) (lf 1515671) (lf 1515671)) (node (lf 1414164371814629418) (lf 999900281473581064) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1876069) (lf 3342663)) (node (node (lf 15100813457) (lf 1053967664244621370) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 7305649324896429572116) (lf 55531042086981) (lf 55531042086981)) (lf 62129856897071) (lf 9060286475))) (node (node (node (lf 9463472261) (lf 810733700471226396) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458404) (lf 1080987063388209236) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353743) (lf 7010555471708161441828) (lf 132506252353743) (lf 132506252353743)) (lf 16040845503)) (node (node (lf 10805715081) (lf 1053936877918699564) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 6124994647185017716744) (lf 12148170915) (lf 12148170915)) (lf 794709) (lf 3211553)) (node (node (lf 119857237680266) (lf 100060658991158) (lf 119857237680266) (lf 119857237680266)) (node (lf 12953575607) (lf 8781559980984648679432) (lf 12953575607) (lf 12953575607)) (lf 13208400238163494748198) (lf 3490133)) (node (node (lf 1351717) (lf 1035933474257272896) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 7305793440084505690132) (lf 127008023044291) (lf 127008023044291)) (lf 16040911023) (lf 1116978478823964700))) (node (node (node (lf 1368199) (lf 8265006121918684200988) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 9150612001129799385178) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 891813892698193962) (lf 14698569923) (lf 14698569923)) (lf 3162371)) (node (node (lf 14161191059) (lf 1008900880974118956) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 7231844327605877866504) (lf 30239992635415) (lf 30239992635415)) (lf 15101321431) (lf 3260715)) (node (node (lf 103914386186389) (lf 1080963973643927606) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171377) (lf 5903633720499123699724) (lf 106115557171377) (lf 106115557171377)) (lf 1974503) (lf 3359079)) (node (node (lf 15369281669) (lf 136347495530568) (lf 15369281669) (lf 15369281669)) (node (lf 120410416439491) (lf 7674566193072293806102) (lf 120410416439491) (lf 120410416439491)) (lf 974947) (lf 9060319304)))) (node (node (node (node (lf 548899) (lf 125353386082388) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 1008923970718318668) (lf 12416589989) (lf 12416589989)) (node (lf 7449747535) (lf 7305793441184017317910) (lf 7449747535) (lf 7449747535)) (lf 8121147479)) (node (node (lf 9887797121270128132100) (lf 1053928081825890332) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040452263) (lf 1103503965637296166) (lf 16040452263) (lf 16040452263)) (node (lf 14967038103) (lf 936859785516154954) (lf 14967038103) (lf 14967038103)) (lf 3195149)) (node (node (lf 10256632915856606773254) (lf 864790090139303988) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 828759097586614280) (lf 12416639157) (lf 12416639157)) (lf 7181475939) (lf 3408193)) (node (node (lf 1318945) (lf 119852807913530) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 909828289194442764) (lf 15235326147) (lf 15235326147)) (lf 1071985919098699946) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 1117019160485757030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1035945568885194836) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 7305658338692754096160) (lf 16040845519) (lf 16040845519)) (lf 25233924214)) (node (node (lf 1433745) (lf 8855473069064303984668) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 6124985639985762959368) (lf 106114751766673) (lf 106114751766673)) (lf 122610245066907) (lf 3211543)) (node (node (lf 1515669) (lf 1035926877187506228) (lf 1515669) (lf 1515669)) (node (lf 12953559213) (lf 7453340364479616499720) (lf 12953559213) (lf 12953559213)) (lf 15369789637) (lf 3195211)) (node (node (lf 1335331) (lf 105558754033728) (lf 1335331) (lf 1335331)) (node (lf 13222035588) (lf 7305658332095684329492) (lf 13222035588) (lf 13222035588)) (lf 13503521126143398363182) (lf 123154362793995))) (node (node (node (lf 11074117765) (lf 819740899725983772) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 1053968763756265556) (lf 103915460059301) (lf 103915460059301)) (node (lf 131955422773392) (lf 828759099599880230) (lf 131955422773392) (lf 131955422773392)) (lf 140753462083774)) (node (node (lf 14027071633) (lf 94563100852268) (lf 14027071633) (lf 14027071633)) (node (lf 819754100241744018) (lf 7305586267904576503816) (lf 819754100241744018) (lf 819754100241744018)) (lf 696349) (lf 3195173)) (node (node (lf 18143888236565) (lf 981884780365316150) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 6051198665889813790732) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 3178845)) (node (node (lf 10773132750418740527108) (lf 8043744292016778559552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575865442438) (lf 8191246162823429537812) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 202317723713616) (lf 1008900883591462956))) (node (node (node (lf 1188989884648439812) (lf 85767544700956) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4228259887) (lf 9150666044325327929434) (lf 4228259887) (lf 4228259887)) (node (lf 5704933397) (lf 936849889374634032) (lf 5704933397) (lf 5704933397)) (lf 3260675)) (node (node (lf 12013756563) (lf 1116987273641623596) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8191075019440519381000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14967070927) (lf 3211569)) (node (node (lf 103914386137229) (lf 8855419040162426601526) (lf 103914386137229) (lf 103914386137229)) (node (lf 7121298999747529801888) (lf 828744804203675660) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2040049) (lf 3441003)) (node (node (lf 10847144907794593103878) (lf 125351037141064) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 7305649325995941199894) (lf 981897982089117834) (lf 981897982089117834)) (lf 1666396739890462770) (lf 117653516124167)))) (node (node (node (node (lf 1204357) (lf 981902375839809622) (lf 1204357) (lf 1204357)) (node (lf 1515685) (lf 1035947767908483148) (lf 1515685) (lf 1515685)) (node (lf 6375989319) (lf 828750302701420570) (lf 6375989319) (lf 6375989319)) (lf 7986667575)) (node (node (lf 95118293049477) (lf 8265105201110486532124) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446959) (lf 5534653800828964536328) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976533143) (lf 8781650085962545086532) (lf 122609976533143) (lf 122609976533143)) (lf 3326221)) (node (node (lf 12282159251) (lf 1026919677798449204) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 7453277314084833198088) (lf 16711622839) (lf 16711622839)) (lf 15369789635) (lf 3178821)) (node (node (lf 10625756967207516225564) (lf 131948912214074) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14161633475) (lf 8781532961585907662860) (lf 14161633475) (lf 14161633475)) (lf 16175177957) (lf 3506553))) (node (node (node (lf 2483101701) (lf 774704902915325980) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981860438154) (lf 1026940568519524436) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53331750395977) (lf 936849888300892192) (lf 53331750395977) (lf 53331750395977)) (lf 2105533)) (node (node (lf 1433735) (lf 8486313016404165951532) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 7231790284410349322248) (lf 132504104607889) (lf 132504104607889)) (lf 122060489244826) (lf 3326231)) (node (node (lf 828750302433935496) (lf 8412697181293080428596) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12684992669) (lf 7305793433487435923464) (lf 12684992669) (lf 12684992669)) (lf 15369543845) (lf 3178833)) (node (node (lf 6644097059) (lf 1026926274868248640) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 7231916391796985692180) (lf 1630279) (lf 1630279)) (lf 16175194343) (lf 85771235573788))) (node (node (node (lf 13221798021) (lf 85767007715356) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 8412697199984778100822) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 909828290939273254) (lf 6107603027) (lf 6107603027)) (lf 2105569)) (node (node (lf 1543675923) (lf 981879282807177260) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 7231817306008113594376) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 53332690034775) (lf 3211559)) (node (node (lf 1946378261) (lf 1053942375476985910) (lf 1946378261) (lf 1946378261)) (node (lf 1441187619047604256) (lf 828743704692031500) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407143526599) (lf 3318163)) (node (node (lf 12148056227) (lf 5637767240) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 828747003898052630) (lf 44535120453641) (lf 44535120453641)) (lf 16175194321) (lf 1008905281637974068))) (node (node (node (lf 1187977) (lf 981870486714155036) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 8855491120846208843872) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470487) (lf 8191237171017337569328) (lf 52232641470487) (lf 52232641470487)) (lf 3449251)) (node (node (lf 29139004465171) (lf 8855446056262632734764) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505339063) (lf 7010501413119470108680) (lf 135802505339063) (lf 135802505339063)) (lf 53332689952801) (lf 3391797)) (node (node (lf 846763051944411276) (lf 105558217064506) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933327044768) (lf 828747003226963980) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1630363545429098570) (lf 3309935)) (node (node (lf 12282355879) (lf 136347495596104) (lf 12282355879) (lf 12282355879)) (node (lf 5436448843) (lf 7305658333195195957270) (lf 5436448843) (lf 5436448843)) (lf 2023651) (lf 9060384844))))))
set_option maxRecDepth 524288 in
private def p25195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d633a80188ce719cc00c466f8cde00626b0c0631ac136460338d909a33039c0328d189b83060c6e04d7f884e35fa22dc08d08b5095e0468256997f035c65f43f7811e0fda173c61105cd0ba630882e887f3023c1fc420580de0812121c08d048508ee046823a847b023411e423f811a08fa0e3c08d038d0906046824087a701c41e9412380da048a050c0890141029e04480a68a83183c2a042e58c220b92175c61105d50b8e30882e2829b022c0a64151811605421eac07107a90f5e03883d687a301c41e84cc78732331a651c06f1945028e0b980a29b8b197c3224dc3853235426b0cd6100e9370604180e102ae05126dfc529006d36f602a8d1a9b7709dc1ac82a29987142c6614db9809e031c68d40a3811203240514db7872236d629f83b89a6b022469a4cfd8a1e11621ecc07107b11bbe2dc86c78cba195a1bfc6ef0d8d0dde1bf863f06ed1cf6389873c8d831e8c360469d84ea33f4124869c9b670204126804501251a9e06f811681f7047c07d41f780ce07da058c6a7016136c61228daf809e031c6914dad81b2109c0624dab81b236a621480c49b4f34f404b4da5855a0312359c77d0d65368e1ef8da18baa11226cfc3590335367606681809b3702146a64d818e4a1a2233ec063010e19f46c04d7f80de35fa6ccc5d308ad365e05b84569b2b152c37287709b270e2c6bb4d299a5202c26c8c27b19f91ca606c87289a571c9c39bc7a50e6d1ca6046828701891a9606a80c48d4302c4695811880f302c435086a50f461e4c344872900f20f221fdc08f07f5363e0378289018936361f084469b1306340418d8880f3002403c4d8b85e234426c4c0e71b0f0bc46a64d858076025a6c0c41100c60e2c6c04d8380c636061ef83ca9aff15741eb4d7d8a1e1152355c6ab016135ee05886a10f461a2403c4d7980c604626bbc57d07d9358e27f8d629aeb1a343a14d018d4202c23c7cd0103ed1b963d3878f0bed1a76049869d0dc935ce1c883b69adb018c6b64d718d1a1be26b7c4fd08a901ee031807a9adb00fc03a4d6b84ea34426b4c06319ed359e1ac82a69a6713fc2264d1180c634cc3af86e503ea004c0038d109a67018c34886bd1a6534a669481f89acb1ae436246f18ebe1bc2391c7930e451cbe389872e9a7b34f405846a38d4602c265cc0b11972111a6b1c0b1089a32e665c86a09ac3353c0cd4d5f80c6024c03b8d5d8d1a1a62119c32d0465356e04282328e1b1e9c38646ef8efa1bba6acc7490e261a7a6a3c6f10d3b1d7c34e474f8112032c12e8d468e331e6438c467b8cf61d22341c6830e9d1e663cd87988d531aa4058474d8f4e1d326abc2c705b9355667582da9aa706ac1be470b858e0b6a343c3310d0e1c2a6a8c42b01891b7606386dc8dd31e8c37446e18f261b826a7c6d10d1b1e4c3464d4980ce35226a6c065016234ac08e4d4b99d618d26a4c03d00e91a5e3d2869699f333e415240a581120292683c5f71a0e1d926a3c057014134de0428067037a34dc11a86df0dd71e943754d299a521b826a2c1ab0701350e0448057014b03340524d4180ce34da69fc18302b202c404a8d3d8d421e8c34a4d25849a0a9236ec089009e028233ec72f0cf702c433e86aa8ce31b7437286710cf61a243968d249a771a940584d259a4a01e269cc7930e5134de0de81f69a6b09140524d3380ea001408b4d3181260a8c34b87a50ded34be0478425018934b669580b09a4f349c05846b98f261ae2695c6b91a531e4c3524d278d4e334408b46fd8cf61bf2692c0090795348e04480a48d6b1e8c35a4d2180ca00fc67bc075016233dc3444d1f8efa1b1a68eccdb0545346e04480a29a1b343436e4d198316045a68bc7a30db91b0e3d286c28e4b1e8c3924d158d9a0672689c6dd0f461b320a7c08b029d1aee35d877d0dc5344608b80751a1f1ad4686c7a30d11342e0cd81031a131b3c357c7a50d5d341e3d4878c99ff023467f4d058cf61b92681c1ab0a251dd63d387749a031b94058867b0d5133fe148823e82a7022c0a94cfd837a07d20a9c0f102a533ee1518cf981621bd467bc7a30d411e2610d83808d031a043c44cf589ba144a679c08b02a51c2632e85bf0ca51a1634287088d071a0c3cf4cf182420c3a677c6150c651d463a8870a99db18dc16e8ceb8f2e1bfe3d386fe99cf1844673467f8f3219fc38c835a8d0f1a1c3ca863699d3186c1e3848899cf0b341724ce5999200da38ac35d05ee1c54382c7a90e09338e16282dc99c323f426888e299bf188432947518f521e5238fc7a90ea10abe15f82af0189116e148823a87630ec400c871f0f4619ba229c4530172116a66ec01f00660eda12bc1c104ae08ea65bc399196d336e36e87a30de933663308cd7866e191266ac07107a618ac1e84cd38e5633463be86ba999f0f4c666c5510ab6182a665c0bd018200da664c1c3038a182a663c071085a0f42662c4370189330e21484fa9983104422547598f461d6265fc50b197b10a422c42c181aa0b0265dc4470e4a32e63d1873e996f023c21683f68a23144432245098a121912658c08f072632c265ac427196701c41c883d2996310941fb41e383e2078c01b4caf867219120e3c1c7047532b631a853319571e5c3b3c7a70ecd32a630c8636994f0a842ed4ca585960d141974ca3838e0a3c102424f8542093a650c3c707c5) (q (ReplayFast.packedGroup 6 0x1f943df8ef38112022c093812b02f11f960158123094a1f92778c5b90bd93bbe0ab815916c11f9626987e49ddb07240e5860a9dd7021413986a89a57029419f8d1a87db10641c583cd1a560fb2774c067037219ba773c41d071615241e64ee581ce1a82771c08708361d8a770c10f05d53b7e06582551a453b762bd823c9db710d41eb4ed98bd63b5e213845684a70a1c1298ed5838208ea769cc3d18ea3204768c28b06d60d5253bc4c914ed32ae28b8cac94df1324537480b995618d229ac5170a691fee3fd87ef075a202a3fdc3af07521fea767c4cb141d3b362648a74944b13545124ecb8bb23b26340879c9d8f39ac6544ec59c7e0f22761c4350ca13b0606b80c916d12eee13a827917753afe249839d0ca2157c1e94ebd8076100404a4ebb89660fa26a3c2491a8d39161248e449a8f024c6a38d5a9d73062c07381449d6f0a2c1aa4eb59aee1a62759c08d05220312758c0f709ea33ca757c0f719e53ab6339868a9d5700f403a46a180ca1a82754c65f0ca11496292862d0c153a9e13981bb048e08d2752c5d5054d3a8e24d8ea181e2048a74fc4931d3b10cc1eb4e8b885a3a2a5d3cba709262e8a696c1851a5a046a74dc2cd067a0b9274cc29106a9097e12f80cb1a453a5e22b85129d2b14542994327864e3a4e08682e49d2307941714e8f88d212fa746c0eb02993a2e1cc83d2877b198c32243b5876a008c1de4e8980b23a1e1c983b68e071c0c16d4251810202141284e8586460baa741c6690c893a0619a86449cff0b341734e7d8a3a163a73dc1ab06f539e633582bb070139de33586448a43148428f80369ceb17c431b4e738c0212f2738c81b0a2539be2e285c3018a206c22885129cdb17140624e6b8e320d7240dc1a9018909461508250901b206c4064e698532174240dc4d51035399e19483809ccb0b1c1994e63838208f2730c087010a160a3ccc7990eed397e15883789cbb10a422880c48b07145c2c14e5b8862174272cc6270cb11cb6033872d1a72341472bcd3b001e07da72ac087083a1d8a729c08901920312728c39107a1393e0668e4d80b2346a725c0d71b513926291858e9c8f101402380969c8b10140238cce9c8701041ee8e41879638fe6c080769c7b0a342f18e3b88561742279c4f31c7311a425e4e3781e205326fbc0931bee067271ac0f7029935861ac81871ac138ce0c882f1022d13a623484e9097938c624b81229c5f011c20580969bdf166c6f74e2d829a053c07c84bc9c5701646914dbf8a5636fa714c6290ca10e6e1ce839b0c15389e19e82e29a1b34340fb4e2585e2037c6c886bb022d0dd61cb83b686e30dd41b886449c47170c3284e21837235b468681f49c3f0b341714e1d82b2066a70dc4150ec50dbe1b786449c33189c32f84ef0ca9385e01d83e10816385603b8d5d0129384e02f8db49c2317243284e0f86ce0d52706c01b1a35345635a8d149c171664704c5b90b25381e03680c49c0b00ec03a4e0384fe34ea700c0c308a937fe33086529bfb0cb40c681448db306ec11a86d903b137ee1c283c88b7716ec0624dc380da370a6fcc19d012a37de34b86ce9beb0e5c1dd4df3860e0c0c3054cc5853233126f8c433093e0f5a6f7c51d0b2937b604981031bd71ac434c4de99a9e06726eacdd50205379e04a8de589a206726f1c40b012935ce02e8d729bc3109c1e84ddf8232334433b4ddd884e11526edc5e90bca19126ecc3911baf124c1e84dd58d6a1ab26e9c7631a29374608481df006d359608c8d65028d373e3ab85b49b4f369c1aa4dcd820a1acc33b4dcb87220f626e4c0bf06a9371e34680769b5b0d543138da7853219426c9c385079509a6313865084cb09a4321826484c3015c064826102eb05d40504d898192348a6c2c2990189360e14c83548bef1d542fb4d7986ae0d526bbc68d00e935ae1c883ba9acf16741354d5f9a1e01d21cbc397072a182a69bc18f0ec534ce02b82631a4534c632f862709de194236cc6d90dd93406022824d1a0134a606b845481470154051431189360f42184c3090c060c42690cd35054934060408d308d3b020434e4ccf8102369a3c7c0670f1d1ea60338d288f4f01c4667467d883219f2338c0690ce11e960c28d208467021411947a3882a34ca3cdc2771acd1e4e0438d768f23021c6c9478d850236223c5c0811abd1a9e0c286a68f0301c46d6477f830a35e23bec1851ad51dee2098d828ef302046c2477384f634da03ac06300e901de0318076828b020c0a241f580ce07d204bc081012d08d60428234828f020c0a34149810605221e5c0690795024e040809287d7021c1f543c980d20f221e6c069079907ee03381fa83f3019c0fc411d80ca047208cc0650231046e032811a822f019408b43e9810e0fa204ac08101290266040809887db021c1f647698f361da2379c7a70de519d63c986748db31e4c36c46b18f261ac23b1c7a31a0119be3d1866e8e6b1e8c3bd471d8f461cd238dc71d0e351c0e38e87028eab1d8c3aa476f8f161de23b5c78b0ee51cce3c587328ec31e2c3b546798f5219e23afc7a90edd1c4e38987808ebb1c4c3b047498e261d223abc75f0efd119e3be84668e971df43ae46d38efa1b4a339c7a50ce51c863d287208daf1e9436b45f78f2217da33cc78d0bed136e3ab84da88cf1d2c23340198cf2006233bc6770031) (ReplayFast.packedGroup 6 0x1c4037806d00d600a4012801b004e1e3459a8a99165631746068c931e962ef45e384ab02660eec23e8495091e30f429785370a7e06143058c5117ef00fc6b681b90d121a2c35a86d70236076c17682d905ad2ef659a80710f1a01ac649806d181a01bc62e843f088a1fe407e80df177a1a2434586910d6a1a5c37e8e3319022fdc5ca8bff027e3c840b48c250316046423e84aa97ff01c40378c5d016a006c63a82751a412fde0358071165600f401380950ef205540b08245187a116c7908c6f049231d25dec06b00e23aac5954baf816a38325d3c1611bd52cd659a8b878ff212aa5c0cb81184205745c34b8182c2055c5c04b3588fa2cd41f0878d08761114038806d0052006c09b8ba707762eba5d3cba708fa0f84038806d175f3d3460b813b007a037c5d78c42974f11f4038806f00da04ec5d38bff186e2edc01e80df175f357c3bf4ba7827614fc29b860f0a5e01c40368025004e2ebc5d38bed183a2fdc01e8495091e06e46b6860b0d161a4436b86fd03b60b645de8c1305f60b5a5dec07100da1e6c1118c06975f183c297847d00e231245de82451a5a01c4344868b0d6a1b5c08c80050026037c0ec8bae977b01c45de86891a5b35b47558bae977b01c403080270d6a046408d800d01be0bc43b18bcb04f6116c5de4c49827601c40c581851842312424a848f1d62182a5a3c2f1050234b259ac445087e1e34035807116961ec40378b0900da2b5c21d80c100c200a409b813b15822bc406f81851eaa11f427d84ad1aca349c35186ab05de0bc439b8713166a193c5a685b50b6e15ec28c8f3708c60fa41fc8b469acb01bc038806b1aca2c227aac06b00e201b456b818501be01bc58486a11acb0a0c1408b4d0c9e2cd2407c1b91e651e36222878d087e203a5a0c0290036167c1dc478d87b60f7c21d843f0ff201ac7aa8b29168601ac1ed806d07be2b54255813b026e11f45778f4d030a037c08c86b70e6e1e342568d6515be12e45a08b4587160fa23c6c06b00da2b540c2806f160e00943c68cf315bd1e36041878d1dca2ccc141864f16893d5e0c58ee49eab00a400d857307753d3e28a85309c13382431c4add85e2349a551cf4f1546057456e4f4f82c2055c5504deb812a37ac0824f3b8b320fe279cc28304ea2cc42f08b168ff33ce431d87f900e201ac014801b1e9e2cac79d8f4a9e9f01ac014801b07be0f6c7a74f539e962caa720c017000e39027a8c04100ee0ecc390868a9e9f3cec5944f4d80e23d341ef83e1179d3d36038806b15820f6c55f4f4b87be0f846424f498d121c941e44f478052006c29d83ba9e8b168c3224e43870a390a7a1cd7105491aee0fd86bb02393d060608f3f816a115279ecddb08b13ce631d8f388ff31fcc26787f89e73030405a8029003615dc22c8f391e7715d41dd4f3980d62cb40388c9119120f743f985750ff53cde30d85f719d11f8606080b50fc13cd6347872b07be0f2400480769e6709d43c746718ce207da38ac18b031a1c52798c6050c120732797c1b91e5b0a0c0fb4f2b888e371e6e387428e471c8c39c4f2999960f4a793c43507a53c9629185969c4719747114f2387260fda790c0d506d6141c0da4d4781c205740a34d1f8c52194a364c2791a75051619682490d92051400280131a8d1b263648d1f0de21a6c11980070125351e1398d469e3f01940c986a89e3b0e843054f1b897232da78cc191023935960c580e702ae359278bc1bd0f1d39ae73586389e2b05bc7464f13933e13544ca4f11867e3c3e0be818101d633ca50cc4a514313c36218858707420fe2522ca45099613245084a45948a28e626a8a229433185c51c84d514311c3e0a1870e9e171e5c3b385309e1316fc783c6250ca13c16317860a99af19b466b4f03875a3c0628b85309dff04843178e749dfb0c5c74d47cf8c520d3c3e74e7588d212f474584a099d70eac29842df9cea1d8429985ef0be618d467582de9ceb1c043ce8e7505bd354e321863d1aa532562d485190afd32366468b3107ba32523c3cb0318b60f7462e476d8ed21e1a381c5170a661c0c3b64efb83ca0baa686cd0d00ed1c2631287089def0d0c3294eef866a0b8a40ac4410bad1f862ef84588f9306c41c047c59dde1f843e287c909b2200a3e4ceef0fc2135c3e2c7c909aa1f123dfc5990f7d1f863f2881509aa1f82777c4d31ddd3bce0e9870a9ddf3bbc26787c89ddf02240458ef69c131e5c37f8d56989f07a41324c1f8112022c0bf47e58672022404587e4975310745c7c5b70eae1aa25c4c24b048e2e3a416c7970dfe1c2a404cb890492313a3f5c08f011613b426047e5835605f23f0c809099e200a3e7c6610ca912760158123093a1f943f08ef3099a1f3a3b7c6810bad1c3e11783330b021dbc38747cf894e1f3a3f2c02b1df6048a3f0c4a710591efe047808d1c111c1e28b8532893b1efc24e812f0256049c7798ba91df912760158123093a049c24b8efb0f7e04543f087070cc20b2c3e583430ca91f2e30c86848e0f1efc77987cb0fc218641658115017602241aa87eb068a1f9417b8eef06621c343834ba982862dfe044808b183e2dfc0b08ba88d0b0bdc31b86850f413a063088e809dfb13243e44efb811e022c23484c29df300ec03b8d5d9aba1de277bc339034a05f277ac0890116069c0be47e58c320b2c1a287148f7f))) (q (ReplayFast.packedGroup 6 0x2a1229bc0c1016a01b40358a8715aa0f6c5628ad8894301b403584a1026e2ac2250c21f090613740cb863f0a26107c0c480b5003634ac250822300d604dc55c44a180d609d429b84a1026e2afa250c64300d60094250833f06762c9c0a68a9d1566020477244a18faa12842a087d3075a1f62548c36f00de01ac5818137156d17a606080b515890dbe038806f0bd20dbc62e8137176d0dbe5a380410bd2076c0388bb117762ef427e850f0a1a2eac0c4836f178e2a643228a91164e0cec78a8821176a30940ac8b94964f009400d8112952305545da436f8a1a02fc038806d026e2a445d18b270c8a2efc548836f06c62f045dc8bca977f088c5e0877d1b160bb41aa8bca975701c45d5813718792ef60608f3f17772d1c1f085e900e2324409b8bd497730bc43be4bb59bd201d25d8cb4707c217a45d8813700e21f7c5ea4bb1968e0f8424080c1016a01c43eb8bf6975b1a2403a4ba5849a025a5d0c50f1e812d1e2f4848100e2321409b8bce958f1e7431c4a8f844631f23dac4e10eba1afa2f4c1db09020f741ef85e9026e1ed22f4c06d1742120c2f447b5951e0f7c1ee848103b6030405a807100de01b45fb8c0b18b6115c3da85eb18e52a3e1ef83dd0902076c06080b500e211f42f48137094a11545fb45e9883e030405a806f00da01845478bd117422ed422b85e9032617ac4178bbf16c60204563437380da01ac0c4819315950dbe1b9836e8cf719ec2254b41837207d259ac1691a352c9e0378071176e09d41118bc095c308bc65244a180e201b430285ff09411ed620f80610326120c3da8ac784ea1d8c3508689000a01d255ec27b1a8120ce06080b51682115a418c14d15c11bde36b86f6905f02d400d8d2b014a209e2d08644904302d400d8bbc902f1b840fb4537817e01ac0138245047614dc5528247154d1ffe30c86839a96338a29bc249049a2bea23dc0290036183c1dd41db88f6076c03585370d06140c09b8b2e8d07076c29b86830ffe04dc1ed806b1027120459447ff83b614dc0358c488ff71fec3ff83ab102d201e2c582428d0701ac29b807103b604dc595453788f6076c34185368fbf030405a87d78bca115a341c3dd07c20e9403887d70a061a0a3ebc0710fad14de23d81db00e214dc281813709023d2c644474d80e200a400d83b70e991f4661f83df18791d3662183df18891a0e09b8c928beb088c63f4537890204dc645448f9912140c645447b83b6123c3fc88350d0614dc41886150c661e5c37f874d0fa20f74409847b09ae17d43e682dd021a1f7a3e8c1db026e123c29b88310d060f1c410806b165e204c26484f5104d14de341848f0ff21edc0ed80c1016a01c4037806d00d60184014801b100e1f4409b8d2d165e2b4c2558133077611f43158aeb0ad214dc22c8567165a104c5a3864f164d1f460ed8683100e030405a806b105e2ca41ed87d1165920be09b81da900f00a400d8abd07be030405a80710ade11643ebc13717ed1a0e0ed848100e201ac09b8b2b1e962cd2282c33f0fad0f8e40383b9088215cc41941db83b601c41f18bd509023d321f1c07103b62f5c281848f03b610e406080b508b215cc2b7882f10621fe441a86150c661e7439983e3075a204a1c6c50308a9076e1c683df03b63d045ed83df17922f741118bcd1785076e1c683dd151e0f7c247806f00da00a400d86830a062e945dc8bd10a0e14145d6818517fe3d1c1dd8bb10c8a14bc01f81b91ada1a2c34786d70da6076c0ec819d03420b64122815506ae0d02562cddb08ad2af62b583ba8d072f4c240c02900360eda1c7cd0f0efd0e36240838d09461fe21c6c48f00d62b1424084a5106a1edc23e806f156e01b45588abb00c21a0c561841302762ad40c28b47071a0e3a341c47d00d62eec341448789723c8a1c7c487158d0e362a482831a7634e41e68015071e0e346a682f305de208e31986790f2912060358abb09021a0e09d8ab4890301ac0378ab7158a01b455880710052006c5c3850309522b0c7a683db077614dc3418ac70a92120440cc6250acd1a0e035806d0a062b0c7a6802900360eec1ed841309522ac434183c70ad61202341c06b00de2adc0368ab100c21ed45a384878c9e2af2240c8371032208c240848708f61a0c319448f818202d403584fd0f1a123c690845515852eee036806b1562061406080b508b201bc55b8071158201842f587e115722b1c5dd84210a921cac1e68011002a1a82395c72b1a72334469d800d0231348627e8d209a5b01bc03581371605348606080b5091e1154035878d189304dc5964c21810634fa609c2811b151f462b78458891f123c09b878d018202d403887d108aa2f523e8c48f0f1a00a400d83dd1e822f443e883b897bb087c5d84bcd80de2ee413a81b900da2e9409d8bad030a35b46c58689179a345c32781f70a922f723e8c06f177214bc29f8bb1007e06e43e8824503b21b5c34580748fa302d400d8d2316d21f44126822317851f4626887d0951f00a400d860f07762a3a603cb55030a2d42247c78d018202d424784551791123e099848f170d2fde648849587ba3222247c78d00de01b401480250036009c23e8b3507ba3d0454d8c9918c2303c61f8c89092a123c0c283bb17fe14bc29b8c5317ee182a5ffc029003636d25dec17701412cd606080b500e21154648478d8ff2) (q (ReplayFast.packedGroup 6 0x123c1ed843b16661a9c0ce815502ae053456f46a7830a037c03580610da20f0435c80850d4e2c4c1768e98891f04ec250835900d6123c59c45f580d600940aa8157029a2b8a247c357078b02fc18e835487831b4436686b90ec60f1408c43bb844606fa0edc06f00d6076c583438d837e04ec08b80a307ba0f0424783bb00de0d7c61a80df018202d46a486890d6a0cac1c68c468777123c08b83dd037e04ec03783bb090230d21ddc481091e045c1ee80a3007a06fc09d80df00c22e141dd821f1859123e1e0811707ba028c0df80c1016a018435e848f08aa00f406f8029003613f42818719076e061406f85f50d721b440ce816104462e4238cc35f1abe17d619585f486bf11ec1af46bd8782045c1ee80a3007a037c0378f410a061af46af832b152e0d7c63446bd8a0613f40c280a301be045c0378481171a31a40b08d1506550f0608b80a3037e04ec1e086bd07be0f74037848118cd1af61ee83df00c2123c2408a8e891f061406f8d4904ea1a2434686b51a2e1dfc1e383c51cad0eee04083ba87830f743a643bb83720eec6b683c11d590eee0dc80811ada1a2435a8d171dd204641e180ab03ed06fe03581bf07762cb408b83db10250eee06080b51afa01ac051806d01fa04fa1afc833018202d400d845508ae34ac74141bf814600f403a8481037d0cae0c98483023106fe34486b5022e0f7c1ee80a300da322460580df037e143c2478c3b09061dfa0dfc11707ba01bc62d83df19121a4437e86890e6a345c06080bf016a01c4035802708b21f842e985eb191a31cc210854904f20a946a085b3048a3b746364117818202d403881bf06561af408b8f4b1afa324208bc0a3037e00f45d686bd014601b40388c0d01be0cac5d08c9106be141c6498193082a1c641a181970d6a045c1768ed300e201bc62e806b00c2009c14d82750ec602140408c6f172a08a412c845a86bf1af4051806d00e2303406f835f1926064c3c6811908fa00a400d83bb0aea12aa3c6c1bf0d7a01c4668868f1ada2ffc628471980da01c4606806f18ba01841848c8105020bc43d58d2686bf1af4038832b00da30345d08c9100de317426e87f90f1a20d43ea835f06860bc418487e286bf01c463a819719020dac3f6835f0e3218e23eac6bd00de01ac14d8bff04511d4e12680928d7b04ec195436185420d821f2c0b50036348a1d3c19118250cae0518071065630f40df8025074e055435e80a3037e0cac0388c3d07ca0e9e038806d17da037c0378c371a921a2434586af007a04142408c4307520e9c10f8c2f0f623ba2195c1bf00e201b43a987d50656061460d83e10902305a195c1bf014600f4038806f00da20846488c6b1836037c1958d48904306fc051803d176a10ee27e843a86572ed434484fd0d6a1dfc23e832b09551f560518155004a05340aa8071016a006c68d8b808f7310ec3e647b7830a2ed23cfc0250eab05c40a647538ea606140368071031230742818f408ea7030405a8455037e028c01e87531aee1b423a9c4fd014601c4012819d02aa0f9435ec14d17011226286864487cb05545d741bf80e201ac0518b2b037e04ec57883e509fa01ac038806d15ae061406f81190d721b4405a801b10410f96035807100da2b5c0518b2b037e04ec578818501be046435c86d11e822d2421d819d02aa05841f28aac887713fc3c643e580d601c40368ad7030a037c08c86bd0dfa33440378b09016a018400d80a108762c541f28255088a10f458e87b704ea02c221dc06b00e201b456b818501be046435c86d100de2c24012808504f61a8421d883103390f9605a801b01420914037807100d62c2412a8b1d04ea0a921b7c16101290bce35886c4837f01ac038836f165612a409d81bf0cbe0dba0dfc0a300d601c41b78af107ca02d400d851309ba120459f87d50146012c035807100da2b5c0c2836f09fa037c0378b0900c2067436886b10d720414353845d074e0bbc17984890ea61d54372879f037e18e43dc86749063055c418473182c237e21f2c0c1016a0f9422b454780862e9a1f2c0a300d601c40368ad706de143c578843909fa01bc5848b2b0cd2177c5a68a8505de0bcc281863b07ca2d2c398873308fe1b943ce8f090a8e18cc41b4a8580d601c40368ad7016a018400d81850d4e1ae43688821833a1f560aa81611a362ab21b7c47d170d028e06080b5014611541b7848100e201ac3ea8b2b16520f6c59647d589020dbc09b87d4894301c40358aef15ea0f6c57841db87b62c32098cb1b07b62c82051c36f0902076c038806b1522128441080a315e204c456040a380d6028c55f813115dd028e03580a30a1e04dc55a40a387b6107c27e806b00c21f543e98af50326120c0518aaf04462c84542808104ea1aaa410c4a106de1204038806b16562ca457583db0a1e2cb2250ca9109fa0dbc24081db00e201ac0c484a115122aec5958b29083e0f6c5968a9915622aac417882102ee0cec5934ab1818202d4035806101021aac79c8456953301ac0388b2b00da2b4c241841f150b1d7427244a186de01c403584a1026e2b02417c50d0c8a18f406080b5105e115a250c1db09ba065c240836f094218f4289806b026e2afc3ecc0c1016a115c2cf87fa8fa701b40358ad507b62b62250c48106de1f4c0ed8a91094237123eac06b1e9a2b0a3e9c06b026e) (ReplayFast.packedGroup 6 0x1354474488789aa221a551c4d7107d238e26a88e29543135426b884c925313544944a97878e2a5a54fc4cf10b52a5e54b863695331d7c3ca4a978f3a1dac2a54a938a2a18546564a91858a187433c4813902632a215ec2bd1b492a3e3108650951713645054a8989aa220a543c1d3150b0b1416d4a83873e3c72440c601097d20de41b887f10f61344448487f89a61364504483789aa133c26b8880906b226c26c8a12906726dc26c886a90630a6c133482f8046346a296c3a10a59209e21283f890430e6421683f890270b146aa48098bbe19423fdc6270c151dde184812d04511da63bb87691e011fe61a28ec68fe7196c3d947ed82823992332c60d0cca1912235c46b006d1f8e32f8f068fc310e42eb47df8cc219423ecc5190c2a208a3ebc0f102a11f566aa86388fa711b430543bd8c1a0ef23e6c6690a251f1e2fc86448f870f1c2a547b980361fca3d9c6210ca9051613b81448f63126475f47ad83d6374234ec0670d391eae5c488088f3f02043644793832238923c8c4171b450f0e30b83c286bf02241af478d808a2e923c5c0d91db11d4e14586a4846709f4119474d883a1e4a39ac4190f211cc601d878a822f104408b4719867a3a4a1b7c04306dd0c9e19e83268daf033469545058cc2141235ec59b1cf9095e14882568d4f043477e46738cba3c22338c65b19bd071e14781c68bd315bc1e945378a9211ea29ac43705260312286c4331bb114161a78d1e80f301e400180111d8912ee3138dfe82eb03240ba44a19d9218e2247c609061d12361238dba890310c4149858b0ba111ee7208670887713d474743e58cbe19521f1c05b02250dce2648372878b0ebc29a43c388ba12321b9c4d709aa21fa1afc06b018e33120edc1b9050207d20dfc3911bc104c633585ec822f0e1c1fe83e88183155c79340bf9c520d5205ac33f0cd2209a051c1a5067219841bd40298c2a14547858634804f1524796401b80da01ac09881bf022e009c00d802902762b2a014c06d018202d41ef845502762fba00dc027026206fc08b80a3017e0f7c01e806d018202d40378029003611541e28c01077214bc29f822317f230240dc8d6d0d161a5c36b806103b234d45bd40bf80d604c403680bf004e045c0ed83c515b210ec014801b07c5076e035806d150e030405a8f3c817f06fc013813b00da01ac09881170146030405a80bf1596076c22a8ad883b701ac098806d037e028c21d821f159a088c56881db153e1e7c1f28ac9067e055c3e641db8876028c0b0824d0a0a1ee205fc13b00da00f41ef8f41043e2fe45f78d6d0d121a2c34b848f1a2e01b40378c01037209d40fb83c300c22dec3cf8be101060384774406182c21d4a013c131037e045c05184a1004e0f7403080bf0a1a030405a87d70c8902fe036847b15250186281850f017e01bc036806101560d7c0c38189182a300c10f836306aa076c5fd435f815601b405f806f17ca2fc410f819517c62fa41b1835503b70bb4710406187ba00f4281850f00da01bc03081db17d62f945f8835f0446107c5b78be7010209d467b41db87ba076c05a806d003634ac2408b7883b700f427e81611769009e250806d00d604c408b8a87097612240ed8027153e01b403581310942045c0df850f0a062b6c1b9841f1596028c021816100d601b40378acf00c2088c56882750d461a5c3a9821f159912ee32188330a6d128608b813109020f12247c22318110f1603687d307ba0f7c60c43c180861cc21ddc16303390e3633f86388263120409842ff89720542098c38d037e028c08b80c1016a0eec09883c508aa04ec24786730782037c28184a10ff60bfc30787d909110bfe05a801b1a560bfa250c18500de01ac5838b1b168609d425042ff818200a41fc83f706c619043fd85e90a3a372425d82ff05f6182a339c0df00de01ac5738ae904ea3d042818af70326128620f84830d410f0606f806b00c21a9c1c28673015e02b4210841f07821c6439a84a115f21af457b473580d62c9435e8b228e3301ac59e8b3b0d7b140c3f044a1818202d41ac84a08d4f037c06080b500de01ac0308b0715de2c6c5998275030a0d641e084a19ade06821e2c117071a04c424783bb037e04ec05180df00de01ac03083c5094210641c58673160e2bbc58d8b3304ea061456e467381be01bc035806100961a9c5738aed1c661adc33981b9043e2b92353c04b01be01bc03580610d4e2c645808e330d6e19cc0dc821f15f91a9e0c2804b01be01bc03580610d4e2c1431d835904ee17d41e0847d034213f425546a7830a037c035806104ea34ec693867505e206e410f8afe894301bc035806115e62c2c58f8b37030a09d41ac82f10782068469384fd08421f845a743c5837e0f1425045f5830a1a821e2c363078917a607e806b154605e43e383a90f8512861c681310bd201ac30787fb1515123e2478027018202d403584550f6220bc3d983a91515123e0138081018202d40358a831bb61f7c2448458804f020c0408085017e01ac012802703b62a84553823b067e05320edc0b5003634aa098c117071a076c03583bb026209d40df813b0942061405180df00c2123c2fa843b03420f0419487ac8beb076c13a813b09420ca40c280df00c21eb41e085f50335123e035838d0776045c09881bf027612841ac835703b609d40c280a3004a)))) (q (q (ReplayFast.packedGroup 6 0x75a0cfc4ff033d35ee0318273016134061ac82771a0133c66788d6c9ae30d3c68f8377035a2f0256dc0df030a2b6a391c38707d61c8c1d9480b90163c0a2f0c5e10901359607580ef097d355618a8e1e9a9f05e436b817a8a6f108429b4d418ba210dc32a4d3f884e0f5a69ac661177a1952696cbf90bb534ae01f80768df71b4c37d4d278d86051a422c4cb1089348607381189a1f0ce40be4d099dda08ea243c42f090d340e776845a99e335c41514cdf871610641e54ccb807601da656c0f502452b662128ad8991b0b2c1984301860a0c041bb4b7d810a020c5be4c518a723142645c08504e6091c67d4c81885a0e641ec40178022005c3c74c0d8b36303217cc06500ce0be263fc6b90cea118c5d04c7d89da12fa63ccf4300ed31ae0d283391635319e208844898a3017c0f94c4991c2311e26788dc988b2e1401b810705c90e8630284bf09860e845794c43885e0fda292c6110a491db622083ab0bae1db42984c35866a30d261bc3f509790c4e1898ce6986b0c4c70f4c2f80be2e92616c4f51c7130960318d7a983b00f40708157028e27d403b4c1b81a601ac6d44c1988320e2c1e4423f81c2060c0a341cb847e08ec0e5858e86db0db41b28644982f034c60ac50316f5304606684251a36008c1fb4c0d8a3a1642605c5b90b2130260a08c008917037c232848a9807162c1fc4c01858e0cc25ffc19b1a9e01da5fdc70d065d2fe6764863497ef31745f8c48318c52fbe163867897af120c5eb4bed8cba347a17ac2cb068a0bd2030c04300c12fae2098f3497d309e47524b79867a2de251ec66d1a0521fe26b887e9147228c51e47b38cb61eca5f3c65d1cdd2ea60438ba897cb0194693471583061c52395c0650e552f8e0c28ba097c30f845eec04100ed2f6e371868f00ea001c0fb4bd79e6a0f7c668877f002a00147624bd581063d5a193cb85064d0aae15b82ab01892eee32f8bba8f67188432882990f652f4e19d8e9097a318942e7865292db034c22b495f92da13544af4bcf8b4e175a5e6c33b0c892f2e02e83b6978706cc5de4bc18b8639b25dfc28d0d492ef61a880c4977713b4289411f823e0c3a566cacd137613544e448058992135440241fd83fa07324fac6c30d15279619c81ab030107c64fa84cf09aa2792084c1f1021114961668524959b13245664bb7848e0d6a5dac63f03012e960478ba483470cf408681a303012ec626784d1136d2d2e0a58b4a975f11a47824287850e0a342c84bab850e08ea5d3c0471bc509060e08240974b0e4c01b4ba3818608ea5d0c0df02310e7e1cf83f682130cf40844ab989063d5a3e8c7d115d528ee238814b14762bcc2614a3b897a12fc1fc814b1995078e51d8ab9148d04260f18b8502120b925c8c03d00ed1f4e07a860a8c5f18bc3e94b898b2a16f411d4b87821200da5c2c2cf05a200da5c0c2d305aa00da5bdc42908a92cbe6318b2f18f230443be8c40861318bc678412182420c225bcc10d05d501e6034807896df03b4077860a969f068c0624b4d9036031404e8f10969711c425f4b4988de0fe25a3c51719d52d0e750817a967f0334715467b8baa19ea59ec1fd061d2cee1fe8f2a96730e441ea4b378a2e15fa2d2c5a51d012ace0e98ab2966713244abc4d512ad2b1e0e987d58faa17cc5634b2791da132c46e4ac3963a0b8a22fc45f08ba275a4a0c3af164d24e62648940925b24b426a8938957f249455f4931899624c23e1c5a90f85290e6ac844a944328842648ece9443288426a8a42944b28942648ac2944b28945234b27875a27ba592c4f10cad2c8e32f8e6f0ca128ee22f8461147525664b384d512b12c8626784d112a52c7e3b387068a4f149c01b4ac7958e14ca58ec1df03d600da58dc3291cf12c265848a489633133c5054b159ab2111a589c71d0d292b1e3b08ac6961b13e432847698ed21602558c61915612c2e20e83e8961313545134b0781621d2c2704aff8cb62bfa582c1cf05c5160628b858096030b140e987028ce3196c33884370f65282e2688a0a95ff15dc2d2864495f310dc27d44bb8cc212ec27d865695ef18943294af5864a1c623c1c2a10bb11d7e3af878294a313545164933899e13444904927926613544934a2f945e133c2688a12945f294426a8a2e95e710bc1fc4af189a2283a577c17b1b1205fa560c021006a0eda50dca1b158127d64ef84d113e92bb6150867e95d315247994ae7885e2b62572c42f08622a3a571c5190b52160256fc0b909f52b7631e865295b70414684819c95b30e4c1fc476f8f3a11043b74ad5886a0f42547c65b151d0ab615682288a4f18b4293860a95a703f467148b395a6222c26888b295a713642698a2e90a3214426884d3110521be56989bd09b221ba569c4d109a621a2428ca2709b222b2426c84d124e1364428484d89a2134c4264ad1899621ea567c9530996259251eca3d098e13344484a3d947a134c447467f8cfe18d2566c4cb136d2b2e52084cb141928fe51f84cb14152b264058f009587132c5094ac19582132c2638a089583281c2688a3c957f24c426589209573117453248a389ae228a55bc4c909aa2872559c4d515652ad626484d51441228e26484cf11452ace26488de924b13244924ab1858a208a492c4d51249286e26484d5099e286a557c4d911b9213e49084d9109d2ab626a888a91d3) (q (ReplayFast.packedGroup 6 0x39045a8818b0106019403586a91a0a085c5ae821d004e0a0c54e42179c822d4472b8b5916be04745b28421031601ac04180650d5234142a482171e5e2d5a236c429054f140c27d420d9c822d44041818b01ba01ac5f2411d841a04742ae8b58823b39045a88033023a064c5b584331bad04767208b51023a0bc45b0806b041a150c388872905da2d7c1538e0f16b90a9e7208b51044e2a74106854300d6037401982a7086a2f6c668862e854f01ac388820d0a863a4c5ad8e4116a204741788b610e520bb423682a706ae3a62236c20d0ab62db408e82ed006600c454685d516d2378423683551e12340a153ce7d054e003c40b86f88e530a447498b5a8e233cfc056840f041a150c7208b5100d6037401983d108fa04646688bdb16b2158c79e8b6c8c5f046423e83d08b1333443478076841b00cc1e98e4116a201ac06e840f086610b45b58b670326021c350803308fa0f5208ece4116a201ac06e8033023a103c219842d16d62d9c0c980871a9a11f41ea811d08662dac7208b51081e064c035842d16ce021c03286a91a0a150c2ae81f916b1047679f803307a211b423e83d31c822d4406e849316d6064c08e8cd10a8639045a8806b151a2f6c5ac820d0ac603dc5b68b5308462f522b2c077000e07d22b0c6c50dc206f41ecc2f103e904a65aa812916bd08762a4880f04390a0e0038cf685031924305420d8ac21594305406b84e20a045b6803100d608342ac8204841b01ac1068b5d04ee3ab2140cf3900d5090e1ef8f3e81eb11f47288b6480d72d6413a8b5d005609c43c0806b153a0a045b080250ea62d54062872916d209ec5ad828316da02bc0198031151a090c22d8589056e0d5416a862f0c9e1c442e38b6b01ea0f645a88bd716c91e065ac828316da09ec5ad827100621724121472985062db421587288e23192c2c4860a869b06246b142fd882e108420e8b6916ca2d9c047878084132d540c282ed01662d7403980db16be0bf45b08d8f06b20d34388868d04123cd27aac5571d3d35461468d508e571cac1e44f4d8e92111a7a3c3db1bf53d0e20f8b650846106c5b68b671e830e640604eed9dda090a79fc22715393ab67568b609e7b1084211841d16ca2dac6c58b668423084454e4f3984f23c7279acd6d16ad08361068b5e87b310d41ec4f33807e3c126c7c277050a2d745b680d90856363a796c31d16bd3c9606a8e069e4310441c383ea9e3b083c5ae421184222d7a78bcb5d0d77088c5af431196da175420b854304e2030c23e831116a201940c8801316b20a3c5ad8eeb03f71d5c2db40138322019417886bb1a763534370801303f51aee006800f0d75336e2ea8271052a0a445ac8b5b1d222d5c55e8cdb1d7d0c461e783109e2302140de8f329e17124c5b547d3860a048c07987d29af309cc1238d7919e13b2623e84831d91358e20a8d629e13090c2ce8cd89e0b2d7c1048b56843b08745ab4ef7802607da035c06b01a20312774c3df0a062da2772c15502993b760c382770ec5178624085e10bbe036a13ec08504fa34ea394c27504f62d743948b5a9db3104c208841716ca2d9c5b685571901397e762803f00ee1a243928e5f16da10dc2188b6b16ce30642418ed382562d42767c24716b534ae0678ec1153a3b146954ec982462d4260dc41f18362daa762c3df02722a7275fc24705493ab617e8b5e9d4b331c5b24e93810a3c5a712ce9916b5332602f8a8d0312061c0c2818316d62d845a88b530852140c24b806d011603c427d8ea10c9a12dc1818cc91c492eb60fc87a91a2e000c5d64e919cf23a0614183df0a6d306e20c841316ce2da40478c1a9cfb09d4033878f19f206dc0de824508b62d6a73cca9d043b08745af4d0d8006003c6864e6f9c822d4272fcb5d04f20f7c29b8b591cbe39b61048b5e9cbf2d741ef85d508262d5c01f80770d261d246d084d10899395e1098b5e9c8304bc5af4e29816e0d52712c397006d089e1138b5e9c4715241c284210799383612e8b3e9bff0cfc04e8180943b133450e4bf5893212443054b759d1e32da5b8cb710496091c5ba4b7196e209245fa4bd99bfe2f642028b689bff102c1fe8b669bf309dc6124dc79b8e2c3a6f5c4f11c451b6e35986da9bd301540894c6780ba044a587c3fd18cd2016402826c95fb1a8439589f1802a0f223f7c9f109aa27823dcc01b0f7213543f74a0d89ae1364506470f8a321c3a408c10d183d1d4665487511949201600e802d15f9200e40288110996200a57ec2b503e52aa6047808d1e492a9e2308a90954b2a9c57e8aa5048e2aa257ec24904962bf205dc0bb0f8a0d5257dc15903392a9e5538afb049a2c3a6f1c03500660b5a6ecc1e516f10ef62d083bc932f265c43284cf10c1265e26984d71331130e0a684c290c7218c26684c910c1218e43184d7132d0b26046808f1bdd09a627a826881ff0b2407f82dc9ba3159c2bc4dc981be064c08c45f3897213ea16dc5f305b536066c08c189b770334683c42508ad14c668385309b6b10047954b1b83622c6a6d4cbc11a6136962688a0c9417282c5244da38b3a148c2c84831845620c26c5c493198d36263308337069e397a6bece8d09852efe1a1832e847b3bb411e4ad786b6169c77b4943886e2efa37bc0630ded22fe45f8913045e250a37bc06500d22b5a0ebc273037600fc12382a30dee) (ReplayFast.packedGroup 6 0x6240c98ed316a907de13a829b08622d9c21b8b6b0486021c2078227153a00fc72f8c25029306245aa412f8a3a1502057c6bb16ba2d7c057821316b2087c0698a9d16ae00fc13a80b700f22d542ef842b0c7605241068b6503ee08242a180770ba21a242bd86e9025e3a9c5a88b5b0f4a17840438b66841b155c65980c10ba215e41ce859b0a81082613a81f7078e04bc5a887a51ada00341c741f7837209d40fb8d170d1235b20a4cf4316d6009c0978b50823b05345a940af8bbe10ac22b407981ae177c2158cfc80df0e44060406b83123b8a016c0d91aa1009e54e8027043a02b4037802b98262d62013c02b004e0a346d5402b801200b400e802f011e2d9c20c8b650aae3ca2013cb55153a2d7400b840f018a009c5ac864f04122d841ac8a9d015e39b45ab855919e2328c76740279772087200bc29705322d645dc8b60801300cc08e8b65004e2d4c004840f083e106400b8b6a801339045a8806b01ba0094015820d16d601e40a4800916da139c21b80c504223b041444211829200245b684e700f239045a8806b01ba0844144c5f516a9084608e8b65044e3b1454e82110e5e1a4c03d4211823a2d94762800916da08345b58079086e009c5a980331832005e3178b66801304745b2800916b215241068b6b029201e47208b5100d600940158017030a2d541138e4b04222a720a4c07900122d6408e8b651c822d44035814905122db42a4801316c20a2c1488b5d16b6336c55e8b690dce1cbc7738e2316ce32c45b1428980f200245ac8e4116a201ac06e829905262d845ad819105e2366a0a4c07900122d641068b6b004e2d4c7208b5100d6037425c8b67010e05245b6829916c206446c34149804e2d4c1068b6b09722d9c256807900122d6408e8b651c822d44035854900260fb45b0857d05222d6a03cc11d16ca39045a8847d00122d641068b6b004e2d4c012802b00f206140c88b5516c2089c3278a9d16da052472582119d022da20a4c507016e030c27d8351029606d203cc00916b204745b2807916c20524145829105322d745ad8b6d010a06f457441498422139c0a48b6c842339045a8821105da01e45b0811d16ca01940358d3b0d1a0a240048b591c822d44032806b00623a4c3c78b5b0372116c74c8b5704a609141ab8cfb16b90a261e3807b1e7d084603c8b61041a2dac108864f16d901e608e8b651c822d440048b5900ca01ac178807904222db42738d3b0d1a1b8414483c703b6159473c8b56851301ac00487a916b108460048b59023a2d9403585490f52052608e8b6500122d642a485a7041a2dac0138b5300660214043880d16b62d9c21784b907f6163440c407980122d641068b6b004e2d4c08e8b650066030c03c8085010e2d6c5b3829309720fec5b6858d0a922064406407980122d647208b5100ca01ac69d86e100f22db41498d9116b501e608e8b6500d615240fc4009841a2dac004828f16b60a5c5b6808500d60a245ae8e4116a2019414a8b6103221aac39e81490ec61b3406180dd00f22d541ac86a1032211f427d84fd034105260138b53023a2d9425684b90e6a2d9a03cc009051e2d6c042806b1c822d44032829516c20644355873d052e2db4061820d16d6009c5a9811d16ca01e423e85070be613ec5b384ad0e6901e60048e4116a20a545b08191051e2d6c042806b02910026108811d16ca39045a8807900d6037401886f9001206445b0820d16d6009c5a980f901ee00c4546864d0c16154c79682048be710bc2f946f9841a2dac0138b530066021c5b38647885e18be25c83f6801301945f286ab1ad20bb43978009040a150c3bd4079841a2dac0138b531c822d440358033004a00ac5b48e4b08522d54062818501a62a7403c847d0a0613ec25c8b67010e35a4020803f16c6384c5ab4079841a2dac0138b53023a2d947208b5100d603743508079010e0f745b38b63097232c2106c20d0ac3395c5ac44e7806202140438b5b100e2d9a1b1c549002d08367208b51032604745b2848300d600c400b854916da0834042808716b62d9c196c293100d08367208b5100d6064c08e8b650906052606e86a0802f1cb400b83cc804f05240138b6d1cae2d647208b510316020c08e8b6500d60374012802b051a083406280d916d2104c55c8be516d60bc410ec64f16c108360138b6d1c822d440c58083023a2d94032806b081e10c421b842b0d562d9c5b58b690e5e08320a4c02716da39045a8818b010604745b2806500d60874355872f029210c421b842b16ce2dac5b4820d8716120c12183c8829339045a8818b00d6020c032821d0d561d7472b8b59041a2d7c1788b6105da05240138b6d0c9e2dac08e8b651c822d44241802716da062c0198a8d0c8e139c25684b316ce0fec2c2835506c6191210ece4116a2395c5ac820d05e22d840138b6d023a2d9420f8216841b2d740a48e5716b204745b28e4116a20094015820d081e104c60d80c51d822a743be8b54841b2d741068b61004e2db47208b510316020c08e8b6500d603746a68483042f193c5b5420d8292395c5ac820d023a2d947208b51004a00ac2078413018a2da40698ec1153a2ee45aa4149804e2db472b8b591c822d440c5811d16ca01ac06e803301860a641498b6116b60bc41968561041a052420c84ad16ce172c1fd4027823a2d942108e5716b2))) (q (q (ReplayFast.packedGroup 6 0x1dfa006ce4116a2089c20e841b001900165aa802b16b239045a88227153a009c00380db0012006c5b28075001e00145b18cb5037e150c23e8bdb19a21dfa015cf05044e2a740138b5d0056001c05b8d6d0d221bf40388b5b091a35e45b040718056002400d8b650aba328a013c009015a39045a88007016e089c54e80d905fa2da45b68415004e2dac5ac864f18262d82015c00905da00ac5ac8071082a2dac00d8b6509263b62038ce4116a2001c1138a9d16d23b0406c8b550efa2d72015c2ed00362d940568e4116a2089c54e8e6d16ae009c5b48d6d0d121ad408d847d1afd009e00d8b65082a105c5b58b6d0ac63a7a00dce4116a2001c11384130842107c5b48ec1001b2db40138b6a801315840068e4116a2089c54e800900562d5c038868f0da62d7c00d835706d22d540c2819b0f4a0554041811c8037089c54e802b16ae06e400380b7001a01c43448d1703ea0bb400d8b5d1af23892038c02b16ae089c6b68a9c8057087c5af401b801a39045a88007044e2a7406a8b55030a34445af82ed06ce006c0428e24803739045a8800701aa2d540c280d916d202e41138a9d00c61d8c67b8689000a010403d86a116c60f7c07a400d9c822d441138a9d16c206440158f1d044e2a747208b5116c206440158227153a3ccc7208b5116c206441138a9d00c6003467b400f844e2a74020801a801b2d847208b510006003c0068b5700361a2468b83d91cda2d6200dc22700ea2a72006c08716ce00347208b5116c2001c00d8b551cae2d6417881db0dc6345c66886891e3234ac23e8ea48037089c54e808316a6000c0048ee51ac1005e28385f2802713fc272400780362d940578007086608245b5400780362d9478b8e5716b202bc0038b5103222d840c58b53011601c40c98b6b198a2db40098b690baa3acc5ad827502921a4437e8ebf16be087c5ab40078276004c5b4801700362d940388f171cae2d6413a8227153a002409182ed02921a2468b8d9103ea07e45ad80070a8602346408dcb018a2d9c5b1829304862db20a4c13b00262da400d8b65044e2a745f08e5116c504ee057801b16ca04ec5a881931e1504ee00d849b16c902be0098b69002e006c5b28f171cae2d6413a8227153a02bc5b1804107c2309468680870a863a2c5b340af80362d941c880af16b602340098b6900362d940388f1702760f4c75980c507a22d8414983108277006c5b2842d16ce021c09d83d50a86052209dcf171cae2d6413a8227153a018c00b801b16ca10b45b380870d561c4c0098b69086a2db42ea8cf9048a030c0578b5b151a16d42bd8491093208f2057c01316d2005c00d8b651e2e395c5ac8275044e2a7403180851d263bac69d85430eae1a345f08b6307223a2c7938b6716da15f42ea85b4802702bc00d8b65044e2a7410b8543196a2d8c02080131aee1ce2009c01b16ca109c10b854307a60e0c69f801316ce2db403881f702763acc5ad8009151a1d3425684571bba17941418b6b0312063c5aa8b530a2205ac0a84283893e142c603421780262d9c5b6801b16ca109c03881f702763acc5ad857d1cae2d6400b8f1704ea2af437387131b3216ca0fbc01316ce021c0a48f171cae2d6413a801316ce021c1138a9d00c6005c00d8b650a8632d45b1804119ed052600b8f171cae2d6413a8227153a018c10b413b96c206440ca818716a22dac5aa8df10e1232fa009c01b16ca3a2c2a18e5700362d9478b813b16c2005c5ac8275198e11f4009849b16a104ee00d8b650732109c00b80711e2e395c5ac8eb316b6378474585431e22126c6c58b5103262daa00bce4116a2103c00d8b6500e23c5c1138a9d1e7a2db409d8b6b082a106c5b48b671a5e3a2c00b85c119fa2d5209dcf3d16da006c7aa8b648253155c76d401b8506002400d812905da04ec5a88123092e04ac0a48b6a8277006c0c28b5502762d7a094ce5716b204a45b481f7044e2a7478b827503f21b9c389801b015e2db423d83dd16c638845ab8cc916aa04ac5a8819316d632fc2e985b68037395c5ac812916d207dc78b8275044e2a74004801b051e11f409182ed175907de2a481f6851f0a3c141c41f05062daa147c12916d23c5c72b8b5904ea0d8c0fb428382522da42148227153a0a0c7748454850704a45b48f171cae2d6413a8227153a14dc0fb401b82522da400d81f7815e2db200dc1f70a86089c54e8f171cae2d645a8812916d209d429b842106c6006c749848316b62dac2818429197a3acc38441f79e2e395c5ac8275044e2a7403181f716da1524210880d042f0a0c3c741f7825202bc5b44129877e3c5c72b8b5904ea089c54e8e8103ee0f7c2098b6d02522d6c0468293018a01b45a882170f5e0e3a10bc191042e2d82094ce5716b2089c54e8f171d022db41df81f7051e2d8414c839d042e2d44703808b16a6060c09442178326085a1cece5716b202142098227153a0f7c78b8275071f018c1c7428f9cae2d640428413044e2a741ef8f1704ea018c147838f8ec61a2403d428f832239ba144c3df00ed090e21c83e117b2371c1c380770b521a2438e83ea843b01c4062802f07a5084620983db1b2507de5b28b5904222d5c0fb8b6d1d023cfa108c27500d2103c0048e9116da10c421b8b6716d6021c1c5824304121aa43b18d3b1a0a1a2469c83c91d920bb42b28e788413) (ReplayFast.packedGroup 6 0x20460782d901f207040e38ed508b60a4c63082711906326c0c882f10a72309c0ae80df1baa346229ccbc9181e037c03a814f17ca1074211864c81f32e645e480a7105231c41248bc90d320b64357815d184e01d40a680f7029e03e4019801f181e01944108c9110da19244158193193212e464b8e47191214e41dc464985ca0cd43218033181e2a6c30586290c9121b620f84190c9b326425c8c968c9331c4032864d1906064413e8421083e326c3248c988c9b0d5414c864d018616441fc84bc904303dc07c80331536208471684330f4d20866638e8b1042148c5fa48298d1a04e47558b2c8d5f09245e48043181e037c6f640a79792303c06f82d9187e061405386af1731075e62982e71b66092c1678c77175631c2053c829066a0cec61f807505b21b74596811518a60b9c73f82cf014e02dc065823b06aa31dc6388c8306b2075a053c829067601d4053411580ea015c08a80a090532f246078c3f00ea0b6417588291732015c08a81e5014120a60c280df0d5f010c0b081030d621a643688de6822b01d40648c3f1792031c596803d019631dc16c8115181e38dc61380e102ae060c0818d0b0d660d5c1ac868f190635241828c60822b03240638115027d01d619e82e505a20bac0e18e9b02aa2f2416c886d165a00f403a868b0d5e040c06f80e1181e309c03681531d4238c423e8c991c723a8c6178c911912107c1ee882890db0cf411082ea90d7037c0218a9b02061ab435886b50d32024c1248c71038e340c6308e33190520ae04282731a7520a66fd80411c7d207e19f888b067e135444d481d839e1c2a40cc51519d508e611c852b03f9205e31484ed07c9203e03f8228901b0d4c5e84807875e159a07dc2d501f51ed645684cd14d11ebe2e38e488e6b129439a833f11451ea604482648f4b132445541138066008c089474d8e9a133426c89ba8f1f017c6db46fb89de36b20f3c1dd03ce00da151c2a30df606823c0ccdd18cd1dfe2a88cb28efb1334523475395a2223a3a6c86d099221aa39ac33f04d11cb614d82648e53134426c88b08e230d1464642978c86150409783a084d311a4320863f09ea09a43898710840b328c102829718191c5e13986d88e273c3425e471188d210ec71a87fa8e1339d424b8e371d1d1be62dc82688bfb180c2fe86091dd91b9e27c8ec28dc703cc09146e183062bea35dc18318391aa60428d7a8c7b105c6d045bd806216f20a2c18d028918ee20c8b448c5f0ff479045f188263d1a080c4fd02010c1618283168447197411145ef864a37622f2c3191b1107160e28c50847f055c11f45e18b32302a1f6c65f07d917060408b7c8b7f16645c445bd803e28ea2ddc7b5174116de0648e4c8b6b032459a458d80b633922bfc18b1a41159602c83930771158e149858b1cc5123e300848e832b06545c745619ea632422aec29f0b5e17622a9c31907ab19841ea45378c7630fa1dec33f077907fe0ff82010ba114ce76586348a4f069c28945258c1e3d12288c4790051142e06284f70b921f7a273c50f1a510efe1df8b7116e51396114829504090f561ea865489430d0c32c448d835a0ae2097c59b025d11ee16586e488d713d477f42db83a61d9c37f82db0a650ae615c838087f706140ce43ed8c4a13c41ecc5cd0ca10f56330837b06f2250c32943bf81222dc45f9824d18090ebe1cd83d0873b247c48d83af12390e3e126824918990df61918eee86cf189432a43639b4e195218bc29506a90c4e6158b83049630c2188c42507ed0bf620d8eba85bf0a242098f4885bb05f402a817a851f38a40da4283845e2b8a077c0ef08d5090e16685250a4d08f60758150844f0c945bc42238b72194a0fbc5bd0b75076e19a8e84823b0b3418b810f05cd040630b811d1a62040449e861912e21a9c0fb4101823a34c430b861912e2184c32f86530c2a29842b58a5f0ca2207c40e84f106a603140d7807f063a076c07e813f02a628d40808ac7113a23e40fac33f02f5076e30c8617023a34c44b8831d0c26197c328881f103a13c43298353018a01fc1a789d70c2a29842b58a5f04020d0c2f882dd0dfe1c5c1ad829b0452073c16f416b867607946aa411d83b607d42df816b1436185c08e84a514c5047630c8223023a089c4ab8964844f13bc3e78acc823b088c30b861912e2275c1a78227023a07da113c6170c320c644b842238b4e088c21c84a10bad088e2d3822309de185c2f786390f2e1e743ba86810afe175c1ff8a148447197c30983e50a260d0c11141f583b6185c30a861912ea29ac530865f09de38643e78343053227640fa85d10856144c111c1971cd507d630a861714c213bc32f8a41105220ac6d4845103e9085e4f1820989aa27ca0fbc89d09b228520edc6150b8e076c52041f589ae144c0d488a683b718540dcc4d5143d05ae50c8a6c8293023c21780c4827718f43218378823b19b419c8e7a82370204139824919f103d62d0845681b718445e640af8b52175a056c5a7181901c65a1813e80570ce473b402797be05645bb401b82c23402007c33906f900360528023104d002619a8312800f01645d240058ac22d7c002827504462d72002c0070012006c5b280051d823b6420a8f0a800b00241138027000e036c0068b6716aa006c5b28e4116a22a740158b59000a1a2435a8d17198e3a2c23e85431dee)) (q (ReplayFast.packedGroup 6 0x135c44548239ce620e2163c1f111f2092c45382091156208c49e84d513de278448d89eb0c2e0b1a4a0c7b90c522c8a49ec7b90fd613b43138b22923f1ee43f584ed0bf22c8a411c8ab0496082427686730cba229c35386fb09aa27bc4f089e9129e117441146fb8df6386247cc209049621b60f887cb8b7213b441c85870dde1eee3148e990bc1176e0e787068aa738b426044db90da27f2125c24b095207c2250c6290aa510262d384a086bb0b2c38883450f961c541ae80e702b6051c36084da849707c420489ff13fa277c1258661041213b43e789510c3218cc3ce8681014e0ce40d58a3d0872176c14d8e66881307c44368209049613b43e787eb11f2229c49e84d709aa253c3dd8874849723e44538209123e26d40f889fd13be27fc05384ed0fea250448e8ac70c7223643cb879d067e1d9c34087e113f2092c7a789fb081216742eb8dc50b4e17e441c494193fe0cf43538951068a32a47638797032e1c343888141021a05ea48fc1f110da08243f584ed11f2229c49e891f09ae135443a89b312361eec4a78ac70c52235c1f2833f068618e47048e6b0f2e03f40cb870d181205ea49ec4d513dd247e3f584ed09ae135443a87bb0d4e253a3ddc6190c6a1e7434087e10f7627a247cc9f7115713544f3489d8446116c2f041b5866e0ac40da81330701154e3dc834f0aa50b1e1638ac908f233b2148c29103962274681482d9c1620b42f048238c2a145416588228fc31ee4312865f0fc60fb41f285a705321f8473848a7930613544c2489d8c020e7c25a8e108f5f18942e38add0f5d082610489e30992277a104c4cb0411222e26a887490db13544f6486b93fe2504501483d8f720b6461b80368b0f13b430285ff097a161c41c483b8f7236fa41cc4ed1d5120d63dc8ac2905b14a462140ad845602b2414c5c71e0d2086194837681470d3c05147c38b3a19123e0c7b902222e1a3b7c76f0c651ef628c87c28f77145467787970ece11ee23d84751e9d1eb619183350cda06c41bd479f8cda0ce46a2479989ba169c3ef479382821c423bcc5a90f051d3e20983c88e570d145db8ca48a6718542d485328e53197c57b46dd83120672359cbbd07a91236194848c8d5f082c6e846ad8b1e16541498d088bfb0a442fe443f887e260c2218988887f10fc2228994887b16ac21e85d6804b00cc0128efd0f5a3552326c4010ef1192604580c48a731f7c1aa453595fa004439544b5896a10bc1cf449f98822e6c0ac8c28812f104420084471ab2025a201c46113910a3e14784fa85e3197c5e842e18c160b6623882d883eb069c0fa42d988de00da147c65f0ca5098626c8a1084af105c2ea844c84a70f8c633854084971d9c3ba8f0108063252119c4510bd9081e05b84ed03cb02fc32b41bd837a09ec11a41d7847e27d475541b586763bea0c8c7291112134c516418d8862300a0bac08d0a6905160418d36822b02dc0618e96820720b431940f999de1e6457140a789b2135443b40759082135441f406d906a135c556406797920b6403a80a71c6e309c070806d0c7e0cec19a806705da39fc08a8b990086057408186ad0d82345c0a28257060a03e4638414582ba03846418dfd18e23b541498d1e81f33644630406780da0cd419d8075014e38dc61382d9179203e4018803301e60b9c08a8b9902ba010c07081030d5a1b04033817518ed019e0ae80e10086040c35886ad0d8205141248c71038e3b5422d829318c2320c64d8067031a1e7c211841d1a8e326464b84ad188503e6036833500ea029c71b8c27179203e40ab815d187e2e6406481b5094a048a07cc06d066a029c03a80f900ce1f043de87bb18c20d141828c8281f301b419a833b179201d40538e37184e038416c80f905ce04545cc80430206051435686b10d82048c0ba8c77049231c40e08ed508b60a4c6418c9b031a1e7c21184211932127c648417584a605d207cc06d06762f2403a80a71c6e309c07082d905c2314c02481030d661a3c07c8b990dba35b4596417598e237f417840f997920b6403a80a71c6e309c0708c530092040c358869900da0cec0eb814480db2f2403a80a71c6e309c03682d919ce0bac172849d05a203e463b874f04a6081c5cc8c7118c2010c0ae81bd00ce05d41c18b1c82eb038404186770d66040a07cc2eb03ca03e20a2c0e102ba37b207cc2e5014e03e464186030c120bac5e480751c6e309c07082d9153604546818b9918e2010c0ae82491bd903e61758bc900ea029c71b8c2701c2020c16c8277031a3bec08a8b99008605740a28c71038e3b54630829300ce326c08186ad0d821d8c72a81470842325c2568cb71921029e07c80a705d6079408a40a7832231dc07c80a7181e01d431f833b066a09840ba86dd18a60b9c73f801f165a180c0a68c270466320c147850706c508ce6b686890dd20e9c63081c718e206ec1238232832303e4607807517921d3c17582e71cfe0cec19a82cf175631c475b8c830f26083c63040f980ea2f245cc80f918a60bac1738e7f06760cd416882cf029a309c0ae819118ee2eac638824b107220ec41e834505e33adc641419197922e6403a80f905ce0b440a68c2702ba180c30482eb0676303c16c886a81f307945e480a7181e03e463b8253040e31c463081910f26320a0c8c36b05160d541668629061d03e65e48b990086) (ReplayFast.packedGroup 6 0xc2a263c8ff099e0f3e4e9896f14b623d4535899e861729cc4ed8977134a29ac47d427b879e159a121c5db044d047e312827b059a080418a830b19fe0d4c26386af0cbe0fb408f87eb1005047e18a8201023e1a9c166830f0616184412180c50b4a11bc40381af0b4e193c2898127087239fc2eb888706e6224c0e78b1f0f091abe13d86a7106d169608e82010486247c7988036898f09ec166831504020c2213dc27b087b19842d243c5898e134c452427b878a189405386af04f621bc21e86df09ae132442c46df92ca133442b427b90de197c27e827b087b0cf457a810d034e05ec1688cf284f7186431987970e1a211c43182cb04f621cc31987970a2e2b244b386e484f70b2c30c86330f2a1c143ce86810f2e1c343a887f90e220f6417c82f5010a056c0c1884b04f610f46e946af878a280a1ecc7a10e361e7434082a115ae1e0a1e2c325078a0cd43e2866107b222d21e2c4a5064a189405385430c621b7c19e8af5021a089c3038c1f039e1f041e788690c321abc31985a70f2e1e743b787670d02175c22289bd078a28ac53588e08df7197c37d4969934e131c4d1487390e6135c4e8496788ea100e20189c690df197c4ee4847908e25a241ac325128620d236fc967114621bc4cb8619095a0d1416586351d8e1e5c3ca870d0e0a329438886df05e927d60d589e501d6343a038c3390652069403849e78cbe18944ee498595e2293241ac985006220d245ac6610c4e27d2438ca8b12dd219e27683ed0cbe1f8c2e789e690bb00cc1fc42b98c4a0fb415c484789ae217445a884710e229ac43341db83d6043c0ed48839106136450e489785960cca3a9c3730ea613642668a06910f28344438896941b135c26c8a0e8ea70dcc3a94261951209824d5c337056227ba4bec429085614e24a4ce191cd234c236fcabd05ee062c0ad80e71a4e1b7a47ec6190c2a25f2456c70b150a25220ebc4b303ad1c3e45688fd14f629a43878a7893372adc51f4991933613544c8497389ea0d8a4b4c8f1133525665208a0c91e325a452988f115c22732499c61512e5167e71a8e8d05c900ae2cf860f0055249e49989269297253426a894a90d32c844ac47c1822207ac0ef87c082230cf471382eb0222250a3e0c33d0f82250c17243c5931e26644d383c5135520ce41984d709aa21a24b3ca6d12cd0656211819490ab21544a984d910ad215626b84d510a925ce30b861912e51c4e2ff8712915325ac26a895c9113288c44484cb1151288e26c84cd144528d60f68226913328d44d3426184c2226253fccf313bb13b41b148ff94fe27744bd88ff14d626b2545c4d512c12a2626b84d51111259e4b384d310ad29b626b8a9e85730f543598989057129ae117875092b7256c4b444eb89d627324adc4d512b51c4e30284ed0e2620e2531c4d5099623b2530c33f0a49297e1a985c517d929462778512949719b46574a3b85b212f2514c1ed1aa927fe51d8a2883df27fc2678a5083c307bc0f080369473132451c4a47867a3a0a16ac2d511272a2c44949c189aa2702520c4d709aa2212506ca0d112928ee2678da4946b133c4cd4a29945213545254a2d803e348a16ec2dd1a46343a50fc035047528661c88ad4942b031422887cc92eb25d4085813e909f2a844274a11884e0eba501c631095527fe52784d1142127f649d84d5125d27ee3e784370a09028e18d80a2937f06bc4ef4883914a132c44142438c5a080418e811f0c22047412142d589ae2a2208fc2d5023d13ae26a89be87df13ac25e8a3d07de0fcc41349f996322c2208ec1eb023927de0d982b88537003c14d8d2c93df0ca43d3488b99c624b2410c1b110411f261fa858e801f19b40d5800e8f4f19b43e4424b9116092a1cdc39b0f4d0a4632e85b90b320a44111482d89b227ba148c291105927d624686b28e1338240b18e6a856713d438442a985520acc06249bb8cbe0d8a27cc4f908020ff45c944f9990e102c5cb40bb869e02ec4dd43d98c4e13e41ec44a1867212824f9ccf31a1d0bc61a982f093db2ed41b149eb844201c2403c6050c12201a4f4c9e71036367406242af857e1984157898316491ee60e78e9482eb1ee40ba46498f721922359c7b90d650b863dc82e085b31ee416c458d8f7216320f3c7b903cd142e3dc850a87ab1ee41ea42bd8f720af20a4c7b9029103be3dc80ee93cf1ee473842438f72090a0fbc7b903ed278e3dc8d2e800f1ee400349e18f7230ba016c7b90059277e3dc8d848a431ee429049d98f7235c24ebc7b91a690aae3dc82aa93771ee45de49898f722f0a193c7b9064d26163dc8c4493071ee45e049758f722d3a4b8c7b9174904263dc810892af1ee459149438f722e124a0c7b9170124f63dc8b4c923f1ee458e46a58f721a9247cc7b91d6522ae3dc8e5290371ee440d48a78f722f9a436c7b91cb9179e3dc8cc4855f1ee415740c58f72031201bc7b9006d0b1e10d85ec849721dc26c89de841313b463e8b490981029e12585770496229c10482c713be029c2f389df014e27fc4da886d13f607c43fa84ed123e19cc4a080b513f2254446c82cb068a33bc11788aa858f0b1c44548ab97f61e5a163c20904960b1c2f3c1f10f720ce427687eb147a247c6e285e708a2113c5de8d52858f0b1c44547bb89aa26ca377c5b90cba1bbc32885ff0f751c2631387089117))))) (q (q (q (ReplayFast.packedGroup 6 0x18d43cb870d0032069c086833d02f6050438889af0486186431a87970e1a03a4086824b034e0cf40bd81410e221d9c00c811f044e1ee44d840e9803209ac121892d1026186431a87a10e361e5c386862b0c3218d43cb870d0f2a1c141628ced1026012417c8ac703a21f6c46783450e22329417a867f05ee1c5413982350ee61bb428a80e917dd0b8e30c86350f421c6c3cb870d10260b146768049068a329438b835a84d709ac00c888684d70064171824b0486186431a87970dfe09ac0fa870d02821c444c942e38486186431a87970496006437f826b03ea186431a87970e1a0504388801909aa2672135c0fd021a222a125c24b0032215c26a824b80322612121c0190de10766046808904d903fe3138972809b16840468089100a09aa00cc019094a03fa00cc837009a224c00c8a350485006607f804d02aa224c65487970e1a0064297860f03b2119c50d84690ae607bc25789ff185a131c28d83f91bc61fea0ecc4d5124e13440ec8998809b20dc2f7892701fe1cd402685731026073c2d18464809b05544498019809a135426789270032289a026c927009a282a07fc2e301fe0bbc1e7861909d618d43ce868104c2197c1a4824b09ae13543b7878505d220fa171c57305c50ba631283d885c70bbc1e784fd0c3213ac31a87a10e361e5c386876705aa1d4c56484ad014e2d1c405835d061503fe1e780ff0c220cec43180ff06760bbc1e780ff0c320b543a98cab08ea073c174813705c50bbe07f833d079e069c086817b1d4206041778daf064a04fa21ec65f14fd0f3e41b83cf146a03fa1e7c0ff09d60f3c41b824384861ec21e7c2ef106d0d8674c865685df17bc07f425187b222ea07fc251109e094450182ef01fd0d26125875309da197c31a879d0d02153c4ac86250fc60f642d3881511b90bbe275875309da12b427e852f0692135c26a82ef0c4a26ea1a4c6190c6a1e8438d87970e1a0d2426c835d13150d260ec886085df186431a87950e3e1e743b58875110a0bbc43e4251940603fc30c84eb0c6a1e7434082510ae60d244fe836109aa24943ee887308790d86490891d088222ea1a4c0ff114a280a128ca0302aa13f407f852f0c3213ac31a87970dfe0b146718573114a0f3c128843f08ee135426487d911ca279c46f42518c3218d43ca8705058a0be43d0871b0f3a1a043cb86f304a20d843c182a10b5a16ac1a4867e887f055421f43cf879e13544738a6b132911962b581ef13fe119441880f88a2f135447044af8c3218d43cb86ff19c61e7434087950a321de45488477087d11964ff853303dd118e4468895078e21da21fc1d9119510f630c86350f2a1c7c3ce876b1242248c48d82ef12550e76268898a868f263c4ca88c9087e329a0ecc8130c3218d43cb86ff19c6012416287950e0a1c3453583450e221d4417b80e70376076436d810481ff13ac232839d109e13f416a80198c3218d43cb86ff19c6204c02487950e0a0b1417c87a10e361dd43868517159239840268b0103a210f455884d901fe13340b1801908c60d747358675068e1bb439c8d5b0b022c2c2c1439d895e0e744948934873b12bc30c86350f2e1d9c5648659073912be232861909d618d43cb86ff19c603f40aa804d0c3213ac31a87970e1a12bc0fa8793132112be30c84eb0c6a1e5c386899114d6238c478446588ca213423284eb10a221fc026446593f205542758927009b18646558ac9009a18d43cb87751cc2145c3ca87050e1a1bfc1628ce303a22ac421e82f9095e118c2328dcc8f6322645358ce088bf145c3b386e50e0e0b0c582440388be100a275c4eb1065176e27687e289d713ac51a889309d61eec30c86330f2e2b342ed87b10c32279c42348a58c1e212e19f8862908f1174372851913811eee4e386190ae618cc3ce876b0ad6211a275c84b0c3218cc3cb876709d63c0c3dd48939762272c26a89bc8487186431987970ece090a2edc2c50bb50d261a48dd290e713b43f048678c020f92431c5a31b8921664c284d510af133c51542df870a0b7a424c84913391bc64e184d513a119de22280ae8bb70b2c48544b1823e18c42bc443d99521e5430c82c5087912be543801888cf176c45c4019809a398428b8619058a338c0e88ab105f20e2407280190cee1bc423384af09622cdc2c1871104fe356a425c6190c661e5c3b389cd136e2d1c4da484989aa264a177c45d0c320bba2a7c5190ef216a446c8a9711d50f0e4f3896a85df14643ec83c70a9e0bbc1e14847939e274c08889b49087274c26a89c48f7b184452347b189aa26e21ffc5a9192a0ffc2eb462b8c5624023c2c849116e1104442476f8d021dac2d481110f06210a357c31b0d5d1b7e36f87b08df31fac43346e78cbe2942119c6690465009619e80248027105400946e38cba1be236fc6270dcd16f601985bc886b0c0c37140e981d231fa106c43504191abe33589d885bf0f7c16f46798312386a009c1890025067e0c4819e8223186c3de41098212044232ccb4710162482315c72b135d176e570890c8883110465345a58c02201a08fc11f064a2f4c2f7883708ea1d4a13dc62b0c0e09ec4a144c78c4a030c2e683ed06aa196427b8a1a88eb182471a8c7c823f15ac2b7811e86170eb41d5898a823f0c2c353811f04c110f628b8ac908ea19e2185c43d023e131c1e784c913ce) (q (ReplayFast.packedGroup 6 0x43c16686110c52297c2dc865d0f7e19440de81df03d60b1c08f886d004a20da0dec075064a043c73f862904461efc2dc8a5f0b320b34308811d020e0dec08f81c71a06072c01a8309055a11ca087c10f00ea002400c865d0b7218440de410f821e01d400480190c62077c00486110b72166432e82c7057a098417085ff088217841f882a708b61b1a170c2610622124215ec7cb0955043e03a800900320c94318810e855b1efc1f982bd101e0312087c5990cba16e4004810f004200c401a82cf0a560dec173858f038e04cc09a82290bd612ac3e58c430a25043e2cc85b905c20b9c0878135020e0dec0e382ad04750b8630186071139047e41d80371506163c2ca85cb047501d603a86a7023d0a463198cab0f2e1d9c74a8a710992295a0dccacb099206e20fecbaf0a5a30b208fc075059a0c9430881fd0c5a080408f83090a46182c100862d0b8e20dc1f6880683fb01d4004862903fa0a4432f86390e9a0b8c1ec88888523228c0fec07503fa20dc40b84ed01d20d4c72d855283fb01d408e88370c520b3430884ed01d21fac2c3855305c212040ef81fc80eb0a44192831700e90dfe27687eb16961f0401a802310790c5e252833d095d01d6004807485230c940048019106e0c5c00486250b8e148c55482910f82159c01a83990786116c3d74317864a20dc4fc89ff1526073c5bc42918a46171c31281c70b220c5c56e41bd8c4e1b8c0de42618cba16e40dec2910ca1056e0c180e7028e0dfc0de40759066098442a86390f2e1c3403a815b10c213644c5415b89ae135442f40758c321fe41a2871115da056c03a44eb89a2139626a8998898f23a447b44c594b2135451944b18ae60ed21a3c34712fd118e575846318750f3e16883ce895f04345bc81a713d5127e2b884aa836b18240da449d8ad60ed224cc1ed025d12166d7813903011106294844087470fd41d1447f88fe121452a449583d63b82248c5ff088112361fa82d9098512161d483ad146111fe1d583ad142511de097859b12e21ab2233c49b00cd0e6e24884990735119600c806c88c70f7461e44418b3216fc2c742b987ae2e8c15c43df8c4e172458643cf99e62bba1e1c5290b2d0d762648978866b29dc52e432180ce1fc426a87f4834b06941c0400986ba00241908335034a19841c0435d84360d721bec3ab075a23721aec32116f2002641b84a500110c8e2a88bf485f334c4215894880130d7400483230cce0be2191c009095619b417cc1a5021a0c8a15cccc708810a2e1e78b0280130cd4190800905f2088400441db825e15e2004c321066a0f7c61a837d059e002433582bb0ade0de2004c3df186a0df41678321066a002414586670ae20de2004c00903b60f7c1be82d1059e0ac45d5845f078615e415c84aa88bf04bc4b88dee857319b43e28321066a0ae21e1c321078615c42ba8191076a117603380a688833b6c2cb43df86420cd410d87a7106d0f3e62e83df18c10dee2c88593011e20ea191c323066a0f3c1bd400980120cd42bb8b1b095510fe63a8c7307ba2c5a1aec32306b90026004888687ab156c1d7428b86460cd43d384aa801300240d8883680130024191833507aa3bbc3018e1f140619b43d387ad023e08c414580bb09e2144a145c28b0a0638f429c43d583da12c4004c35700110f3e1728435027d001601e803b00090f0e254845286f313941bc435d866a088417cc13505d508c633689f680cf15840338495165906d630383a283233a7476d8a8e8013002405ec4a900d9009e01384d70f49009e3be889a801322cc3338323066a009c61a800902661e22033cf4b07b62ca2013c323066a1884013849d024e0f5421a82e4804f15c4013806710f222bc42d8891113e22c443285190b52186c165845d078e3652033c3230c42019c3d987df1db617442158575014e06442228c91099e118a033c575064618843338335014e06443e281b5091a11141ea8cff0d6632f42f38c9b18e22b942be8c96804f15c419186210cce0cd4269835d07861ecc3f987df0b3e169c76d85d1085602f405c840f15ca15d405381db036a20d467f80a10b82019c1e78133026a0e0424f86f70fa2086c0c480271dde06843b886090586181c36682f9098a0e8c33c870f074a08c43b443cf85ca182426288a287870c8c3108667066a1f1424686b309ee228a1aec97b14fa299c50089ad149e187c1658519078e117479b87991b29019e033835d026614da1aecc2702b22e62013c197004e127c0c981a10d9a1d6400984e3090a11fc264845f14910d6e14685d086930eb422e853085f326844d48111130d0bde54c863485df2abc42042e9924a24c2171c2e309b22112171c83f099a237a150c62909da20e42a9843107f20824135c0330299090e46684c9119503a63148838803303a400c895e81d3006442a824301d200644a5824b114a15cc13584d512c2230c150853313ce2572135c01901d2090c4a5824b114a25bc46282a10a660f0a121c2430032256a121c0e9094a090a125cb33159d090e00c824309aa255430b880b129d090e4a989630c2e2b241d58950844f1c2c4a340e990d20066074824b0032186437886350f2e1c3444381a7021a0cf4424879302f503a600c892d01d214bc37888490c3218d43cb86ff150a1e8438d870d0e560b8a074c019110e092c07486190486) (ReplayFast.packedGroup 6 0x135446f8a3903722ad4141898c804304bc164859b01360124006860f034e371419f802115823374074881709da2eec2e585c903fa20f4069802d063a25d41828228813700340e58049001a18a4099860f059204bc41988370ea6205c07484ed08ea0d0c0fe855306ea0e5c1c6809b031a1cb2099c00d0266072e0388836826720dc024802504d101c615087528093012400680710cc20d3c3148505051a0aec2b58d4080eb33cc516807481f306ac19c82dc80e300340518837001a04cc0384075835627d44f94071801a01c432180f880e31d4c006831900ea01242a086070bfe147c30283a1039638dc187821500e101d6006807502670ce407cc31b0f4d01d63a980250f02003403a805300e306c4038407599ba2b041db8971072a130a038c31904520c0409f4049801a012416484a0809320dc2cd860f149619b4097800d00920ac418c833704de16dc1c04049801a0d3c40b802080571214038400d801a21a4006824b026600ac00c87e5035615cc006895f09da2eec21c86390f3a1a0443887e1015e22a2015c00d10d20034125860f026600342cd8573149621c42b586fb00ea24cc5fc400d805600340248018801b08bc00686310a3a04bc012860f1582337416b80bd095501262d1860f19b100ae012800d009204cc2b580190056186431a87970f3a1bfc3ba8681124e2a140f7885913fe14cc07c8205048e07b2102c53301f20ffc10240498c320a2400685730c6a1e8438d879d0d021e5c38686ff0af60094297856b124e1a0c542804903de0a4444989ff04623292148c79d0d0213ac1a342898b3604cc30783390cc21912117ca1b001b04cc307884b0266186431987970dfe0a4400c800d15a627946d7822e801b00940068abe845f1294038400d82660a4400c87e5035619b42b986190c661e743408797004a2eec21c800d01fa08bc43985d70b4e20e43008c7d02821ffc3ce86810f2e1c3449680af122622fc44b422f8e1a1bfc671822e801b06ac5dd89e51b5e00346168070845f23044968915059608bc19782890686050410582088523008409986190c661e7434080750b3604cc3078a4b09da186431987970e1a15cc78989bb0c0231f40a08711108508c6395855d0db101d62cd860f149613b46e2865f0a4e10e45e78074826720dc09982910b46183c66b41338ae604ca0e3c025109d04ce41b82910cda071c3a984ed065206c45dd81150aa6209c56c89e30066008c0998230840b091c47041c78ae60a44164812f004215ac5608205106e198415384ed038e0ca40d8805307e62eec11480d91d2d0aa66ae8e04854709dc1ac82a2854f3374560848d076d0a4600c812f054e30342e482911bde3a2413282c905510a9e00c812f19ba2b043a988370b36183c6e284ed10de1804261832d00e90a461488836852f23ac47688d911e632842308ce9087233d2148c025003209a62cd860f06823712010c59b025e14745608cdd04d2172c010823b08bd0a26732833305962422143c1930b7509a660686bd0476030c7914237859207f2105c42b0852195a0fec5cb0b9203120f6c4d1188d07ae30c82cb0d09077e087801880eb01d460641c789da154a06dc3c50f690096012857101b5043e2e38da30e5208dc1aa40bd88d21fea012c0bd0bde009405e833d0c22036c2ba8afe821b1b7c5fa40db821e02f435381ec804b04342ce80db0049043605e810d038d009601281fd145d071e19280bd038e0cf417282eb059e0b440f581df183e13d441e41fd817a0c940e384a3004a0dfc51241c7817a17bc05e83250e320b3c303833d092a082c0fe83b509560ae41678607021a0cf440883cf038e0c9a105ca35017907f605e833d0c220c941bf8dc50b3a04340ef41ed864a0c5c05e41df867a0b9417581eb079d072e6be8af31d1a12fa0b5c47f10d5036e32d80da8267190c14b85410116148208ec4310ca102f641b80250179043e0128a2e821321740a64107868a2342080c65d10121f32010c0230042172c2e4823b07ee1652077c5910b2614a41fb40758c7e0d82012c0250bde20dc012800902d600642ce833b0c223712012c0250ad600940f68075062a39fc514864301de150478a8297023a041c401852081df01d416680250c2218a41cb81ed062a2f2c73f403f807e0a2203ac325004a002400c851d03da166c24c8611020201d4313810900ba14741648ac119ba03bc23b41098c4e184417382eb0c1218fc13486ad07be3c8a080c51d0b360b2430881091c4e0e4c1ca86030d5901d601281ed0012006424c8ac119ba01d4173805d08be25c411d85cb0d7901d60048019004a07b424c8ac1040a33742b9851d0b361844304860308ee0174029822902460a1c160813e804b01d42b781010266077c012810f059a01d430881cb03fa286c3de85dd1a61072e0878101064a0b34099820b044201d4314830f014e0ed441b8d310bbe119a080c10f0d4e043c01281330396073c41b82910c2e185408084c9146d0a46148888283970a8441b41bd8862154a099c10f064a39fc1668e2700ea06f441b8d3109de177c09941bd864a01d408782cd1cfe35543188629037a049c18741bd895618a431f8127061a06f42ef85030ca106f632181330c9e06f20e3c2d9074506f631f820f0bd904ce09987cc823f0dec046883b0f9200da012c0750b32))) (q (q (ReplayFast.packedGroup 6 0x1a2403f8c5b01b2315c13c80d31606018c0668b8b0076020406b8c3301f61d8c0c28bfd01e203f42028c5f0972054a07ecee5012903ee210841d18ba3c6c62f407f80fe317421080d918ae09e40698b03019a2e2c01d808101f635a406b8c33019a03640698a950312061c0c1818518c631646118bfd08da3a8425b8df3024e38dc0d18dff038a08a207dc0d7186603ec0c4818518c6125c5fe40fb80fe317421080d918ae09e40698b03019a2e2c01d80811ad1027e1b78bb280ff036462b827901a62c0c0668b8b0076020406b8c330a1a318c033c423031235a202dcb0318c20a2c1f08cb318b5015e033805b0c62009449380fb00ae2b1c3cb89f90dfe2074057407d833a344c0fc405b80b601f42ba8a2e80fb27e4517806703a601f438087611d2a15c44ff407d80ae3bcc033c067106e07b40978a2f0bca00ac03e406780ae019c0f6807f01f61e5c04f88590eea1c3437f8a1b145e009431489270e16073c05789f901fa10ec61684f502820f9c6008409166d03f603384aa81f718e4517409f8b3a286c41b833f0dfe1c3407f8025124e1c2c6ab81cf01fa07640ee809f04da05fc11587ec813f167404f809d02d20b640fe80fa81ff1bfc2ce8a1b106e0cfc01289270e16355c0e780fd03b205ec0c08dff0296027c0ee81fd023d01fe50d84ad1126019c517883702aa0064434857b0c3218d43cb87950e1a1c1402b834503d6329438882f502b63b1a03ec1e913f1019e0f68a1b05ca019a02bc05709ca263a033c57100fa019c0128837067e196c07f885903de21a449389ff0a4a0b1430e85a90a3227e4053876d00fe133c0888a0480ff28241a48a1680fb20dc19f860d00f9019e41b833f0c1a019c03ec65b0f85019e033857513f1019e42c831f0c460094306807d039e249c32d85710442114c16e81f10e06019c161810d054d01f641b85bd00fa0c7c311865b0ca615c433881ff06b61dda03ec52f06a6114c1da81f1063e15c4311846b0322019c112821500fe01f40968233018a0c3c15e8ae503690b960f683bd106d0a3e47c8175051d0b8e416881e85c308dc2e8425384a604fa16ec53f07690b1e1c3840505fa2c4c04a4085810a380a107c225166215241078b02857b00dc4a08b3c852719b41b285128437086c03841e983d202ba120c1cf015d07de1f682f1018900160028076835301a404384191a7505e613a8b4080b700944934057899e0e72028c57300ae070416b802300be014411d80c3057a087c2f4845c80af15cc16b801f00b6015c4f281a902f209043e58cf2835302340d482c7052607dc73142c78cd209042cc850f058d0b5e0e0802503e5098e02b86d71a86098c2844211881632ec10842d588220ff46c642d19b6233e2167c71d022d0b3635a87250906107c4f8832a8593141c0a684be852f0ebc508829685832a0c41342bd816e380215ccb9515560f745c942b180c601a459542ad978e2aec1ee8bc4854f3a7476d86508537317420f8c62852f10cc28940fb81f6047a097c667025d0a4628c8d948407080c16c428387da24f211cc9fb09f61f3a0eec2d303b9044633b875f022107760ee823884c318a4130426f875a0eac4db4233811a1ea2015c0250055075630083ee823b052408e41a589ee1734783402b83a21984015812f85620ce419481a4805718e43cb823305b60744097802b05b63122015c6390f2e1bfc46483391aae03f4252802a825f075411986390f2e135416d81d111ea231409784d111dd04be162861909aa0b6c46581ab0e1a1bfc19c8d5701fa298c0bd8bbb028210e40978330846708cc4d589268467249c0ea863903a21f941198921125e240c30c890d0f3a1a043cb8767124a21cc495851508f508ce0e887e50356075431c866109aa22ec49d8905121e18643ce86810f2e1c343b382cb05d213b45dd8873087224dc2eb8d2d1d2a169c1238bbf0cad07b60f6851711dd075663581d1804a01c40e787d5109d04ce32e813280e301c4141415f8b7234c2099c5991de101c6012883702be01c4099815f04de213c41981d1099a135c503898b102e0d0c38441d190be21ec1b980e90b8e22142888e08826704cc0af84d90996135441b82a1111d04ce26a84cb09b2057c41b888f01d2171c4ac81330051071e56388d282bf20dc13781c7158e057c0ef823282bf09bc148802510aa20cc42789590c320b143418029102633bc0e881d50a2a11e43cb86e5100221ec3fe870d071203940af83b10e220c2a148c0af014e0eac014895885130f6445e426f84de20da141c0af05a909be057826b9356071c16a8ac704670bbc26a8aa2826308cc098844f017504ce297813284d3022c50a4195850a0652103c65f040d06b60d6837684630df4014422f84d6209a102c5d11a8210c421b8e72839722043ef41b98fca0fbc06241338756029a097c343053503e613c867a80eb01d407c40af8ad6008204dc97114750086010800d143618c423584aa8093197c3288e3b0a25008604d865f14c2003401080490ae604cc0d381cb0c7204bc3ce86810ed61e5c3ba8a21159a06e4522861507fe146405785a90ef2152c1ed88d6825f197c31c87970f3a1e543ba87330d021c7c5228a21159a06e40978779052d072e074881717760d4c71d413392920be470c8d310dce0d0c218819709e639ac566412f8992) (ReplayFast.packedGroup 6 0xfc6254011831201a40338c61082a004c344868f0d2601ac3698749089a0a7c0d04003819230cc0c480cb18ae01a40338c61082a004c54a8003089a095c2e98c65013e3154139882b002234e404b409f831a12042aa8a828023032c62b8069017200441c286a318b61bac02c815a812f004c0338c610196315c12b8c65082a3c3422685d3019230cc0c480c7160602e454a83c90ef611f4241854317fa120462a86a90e96138c256839f07ee182c01986290245000e0648c33018e2c0c0338c610026000c0658c57017209e41398c6518aa162c1fc80350659002e631800b012e317c1cc809f1716032c06b409f98c6002c04b8c5f0732027c58180d101af315c13c827301ae319208fc74301571a34665409f812e317c055806718c2105400980b9013e1a2434987590e92111c2058cb7023e316a05ec1591845027e0098cca812f019c63084150026025c3a187410d1a1cdc34b809f18ae032c06880fd1715027e009806718c22a5413c827318ca315405e8b8b08021e3462581c1029e316c02f8ccb1606033c0ca809f1865053e08b8ba7095a12cc0aa814f1845065605c80b3072200dc1e98cd50abe2dba05ec0c7160631940338c6100de2f8462d40978026019c630844708020ff45c58c5b0196315c13c80968017019c6308c630026002c5c580c7019603245818c57032a095c05e8c6518be01bc16a8c5a832b2c0c619806718c2004c001c0630e861cfc3468679000601da05eccb70026019c6308a9504ae31942ab8f0d017a3202005c06718c2318c20a8013017202040058bfd00ca064c3b186ab0e7e1d74223840b0802316c62f8cb7023f12b4270847d1ca1002e0338c6118c6105400980b9016e02cc0058c33019e3c945818c57007601dc795869308161d2462d8257012f01bc632405b960600ec0338c61082a004c6da400b8102019c6308c63082a004c05b805b08fa047c38e867900c600040058b0301a2315c6638c5f0802025c1f58245049a09242bd8c4b1cc6315208fc01300ce318405c873f088e102c7288c5a80b7318c0c4808100ce318420a8013023e1d8c583873f095a111c200805a823f004c24d87f682372ecc0a58c5e80b732dc62f4013823e019c63080b9023601bc094855708fa124c02d8e8b18c6034406380cf09f2315c5c58c3301821a543ac80128237047c0338c61017202cc54a8c65082e066c63181a318b632cc1c88e510efe150c191855b08fa126c5fe80650326046c62b80cb01aa2e2c619808109fe06d45d9805d16de09ec0ca8c6718b205541428dd2836b058468a8be2832b02dc05989410a71046e05b80b302362e2c02c89410a72396208dc06718c231942ea827918c6064c032841701023c7c0ca875718b216cc2bd85fd023631520d1c19b18c6019c630841707c22c0c06880c7019e315c5c58c330baa102c06084ff1485066e0338c61082e047c2868d8b18b6317c1f0808707fa2c0c09c80d1018e04b46198c5717162ff4060827900ca061469e411f80ce31841458c5d01a2031c067806908260f6c62b8b8b1866316c040811f0d2e0184632827903231a8c06ec18502f501860688c5700d2019c6308413019e30cc0638b8b0102047c34a8edd18b2018406e417f8ba633020bdc12d17f901860688c57018e2e2c029806718c2033c619811f0d2a1ba40bd869f0e92104c27f81890896174c030417b80ce318405c840118be056e1c9818d07f20ee462a857b0a7e3a9c625411f80a60304088c40101ff3a1c62f40c18f1a0884625406180a6031c5c58081019e30cc0688c5700ce318420980690182317c1c98135025a2ecc5fe80df00c21a6434a86b91dba0cac07f40dd8c9e318a030c3b900c214fc62540d7831a3152060c053018e2e2c04080cf1866034462b806718c2104c03480b9016e2a54200838b0442312c022878d049a1a54667871d1dba09cc1f58c5918aa15ec2e885fd0c9615ac6fa4067819a034c5c58b031c0a019c63280d301ae30cc0668b8b01b2315c05c80b70d121a2c38e869701ba044408f8bb302b6318c0bd8d7318b6177c2ab80c11d1617441c18c5f0af6101420d83ea82f71e1c16e8c4b1b6605540ac8cdd029a308a0adc5030bbe114a0a5c15502b2308c07582fe825f14bc05340dd80ce319406b8c33019a2e2c088811f176603740a58c5f025e3d54631414b819a2e2c06b8c3300ce3194088811f17663d0406e412f81ae30cc0338c65022203345c580d31606047c5d9868f0da61a24031806b025e066c0aa81591d1a308a097c0d918ae034c58180cd17160a7420382a8823f1a3c369868b0d2e05846f2836e822306240c380ff98c603ee3278c5881bb317434786d30d121ad40338c6501a62c0c03180d7186603345c580d918ae03ec20c829b18be03fc23e849717fa15fc08c8c2301ba0bfc3278155021b367c62c40ff8a06193c2f98c5918460d6470e40fb8d12020476e8c590c9e318c03fc2cd024e2ff2033c0d3160603345c5803b00fe03fc3c3807701fe3174210806718c6036462b827901a62c0c03180cd1716020406b8c330d1203ec3b18183184503fe0338c6300fe316c06c8c5704f2034c5818063019a2e2c01d80d71866124c6638c5f083a10146108c2301f63812033c0d918ae09e40698b03019a2e2c01d808101ae019c61940fd99962c0a07dc68b0d2e)) (q (ReplayFast.packedGroup 6 0x18c001806718c2143462e841301fa032c62b81110d1a20ac62a81c900b6021c0418c5f184603dc003405b80e60044619850d18ba03f40658c5700c603cc5fe818500ce318420981110d1a016c03980111866143462e80fd0196315c0338c610826018c76e8689023503ce0398063002230cc03080030026019c630843501e6048c62c82d3024e2ecc01e850d00ee3174344841301fa032c0038c5718be021c76e40118022316c05980b9016e1a9462b88ab1716033c58180030c061824009806718c22a5466586890dd2054c2008c5f0726191c5798c230af6052c398815d176603b402e80370b1a07246258ea718a9054e0098ccb0d161a5c00180b71df21e341228152802302dc05c88ab1716033c58180b30d4a315c001801102b7091412681538492312c62a81c3047500460338c610816004204fc4ad013d052e00186030c1202dc54a82450492052a04fc11718bd01860a9806109263172030c06118b6031c5c5804700ce3184205847d0be21c9c39b8697013d054e23e806118b6019c6308b030926317402082de80c3019c63080610826143462e414b9a12315208dcb030223004c03d406188fa000c0338c610926125c62e8bfd00c22c0c5f58cd10afe3ac4611406198ba004c06880cf18ae30cc0c2853504f20182060c067081a3182055c14b1765027e0638b8b019e30cc1b78bb3012a046c0aa8159095a002e11e8c228007000c0058c5d013e2e2c055811118b6019c630840b01a2315c009815318ca18f43a086970181054e034806718c2104c20580fb019e30cc0688c5701023b7434a80c0823f04bc1d941118156027c5c5806718c2014c08880ab01a2315c04f8b8b00ce31840058c5d0026047c625878d0d3e1d2431e806180c2319208fc0130a7e029a055c09f1716002c62e8b030156019c63084130026332c01d868b0d261a5c3a4809509a6111a055c09f16062e2c00980ab0006027c5c5806718c2100462f840b18b62b9c05980b9016e002c62e80fd18661a9462b80130e86047c221813309b5047e04f8b8b00ce3184001840118be12d40098a9504ae3194786828081fb2e2c581806718c2104c00980d70da21d0c07e8c5b023e111c3708401029f308c2438c5e823f019c2808c6082370dbc04a863b023503f60b28e16813f004c0638b0300f6019c63080030016317402f8c5b0826004c34486910d261bf43a4809f089a032461980cb18ae019c630841300d2004c26d809718b2193c63280fd18be15cc2b240fd84f201a472a819917d1027e001800b019230cc0658c5700ce318462e841300d2004c2ea8c6501f6025e1a183591dba0ddc3f3405f819230cc0658c57018e2c0c0338c6118ba104c0348013017202dc0208e4300ee150c34486930d1a1c743a4805f0ba61754632864f0ba231642bd818704fa18bc62a858b18bd017e0338c610e4a17c423e80c91866032c62b841300d2004c587844d18be13f42f98c230106060c76e805b8d92316401fc64f18c9002e00180b9152a124c1ea8e9c800702e454a8003001631741cd812907ae1694666400b816e02e40338c6118c613fc61988ab1716033c581803b01aa315c009800b18be00fc221809f18ca09e463c8c610816316c62b8245049a09246258c5500be025a01fc00b18be02dc05c806718c213fc61988ab1716033c58180d518ae105401f8245049a09246258c550ac6398c632857b04f217543c88dcf0e8d00fe05b80b900ce318427f8c3311562e2c0678b030023004c77c400b80ce318427f8c3301aa315c05b80b911562e2c0678b03082a004c1c584010016193434c86951a721c7460c84df07d1002e0338c610802004c05b8245049a09246258c551cc615ec1f580ab0e71000e631800b18ba000c5c5803f1866033c008805b18bd00460678b03007600440338c61082a004c795809f81aa315c0678b0300ce318420a80130172102c07e8c5b18aa0e4c1fc857b013e02ac376409f849209cc03482351d4e06dc62589e1015620ac0c78193184603c45fe403f80220204034806718c2105400980b9031200fc33c8d3b0d461cfc06b86eb088e2c0c200840b01a2317c62d8c5700a6056a01fc01100ce318420a8013007e2c0c0688c5704e6315404f87430e8234e439b8697023e317c1c5840118320bf41f48483184612b40a98bfc823f019c63080fd0f1a312c0e0832c81fb102c0c6839318b5027e009806718c22a54223844d0802174c04f8c5e807f019c63084150026035c3a1840d088d00460338c61082a004c632801118ae0344581803f18be100422380d70e8500fe632801118ae034458180d5186601a4009806718c200fc07e811f0f4503f60088c5701aa30cc0c480d11606019c6308415002602e42d7821118b6035c3ad84e3095a3c8a06bc013015500fe5818c330102019c63080130cf21a246654011810201a40338c61002609e42ea8257069a1d0c619868d019e03f2001c00b18ba01a4631801300ce318406580c918ae30cc0018c5f010e004463282790baa0d32008cc5f018e2c0c0338c6118c6004c01f801118b500fe20a80411675004662f8087019230cc0c480cb18ae031c581806900ce318400980b9016e004462a82730cfa0d342a185d30ba237bc053401180b2317c0648c330196315c063806718c2004401f8259012f14fc16b403f9606) (ReplayFast.packedGroup 6 0x4032818515b605540b0815717162dfc06282711b16317c00883e11b722c0a008c08708220ff465c400b8026002c6b98c5a8017015c09a8b0300822e2c01d801118c2143c2818c3318c6015462f841b070e101402e8c230016018439c400b81d6317c00583e9095a0542030c68d1c0901760ac82c680ab015c00984a5198d004600981351606004420a841118c601166c58c5e808300040058dbc802704d45818c5d0026318414584130022316c005805709fa00047268bcb17160e4c6658c5f0d2610047a6401398ba015c005850f0a0630cc631801318b601747278b8b024e12942548bfd09062f2c66e8ac1005e026c16e807102a202f4450401380ae140c6318135160631741ee804100ee01fc34440118016015c27e804517c235d46c6400b80ae13f40aa800b171605cc0b68c331846060c0088c5b002631840ce86d10d1a2f8403040138022316c0058b8b02e630cc0b68c23030605dc02b815509fa000454a8135160601040ce86d10d1a01dc3c38ddb1dad00460058b8b02e630cc0b68c23030601540aa80570002004c04a806109fa067436886d30d1a004459f8a951c1a09641318c5718aa0a6c354401380162e2c0b98c3302da308c0c1815500ae13f40ce86d10d1a004c09a8b03051601ea009c01300c304d4581401380162e2c0b98c3302da308c0c1805709fa05540ce86d30f1e004a005c05702aa13f40058c5b026a2c0c0308c330122318402d8d730515016e665805b0d1e318c36986dc81230244611816f0016316c02b8a95091214ec1da4095884e35ac2b984568123018461981351606002c62d809100ae13f40a086e102fa1b4431f868d0d72332c04a80570a062f2c631812707222ff462e80e706550256289850d0515018609a800b18b601740aa805702ce06ac6118061024a2ff2030c50f01ce062c58180630102318403086b500be0464209841108fa3174049ccc718bd01866308b030d2a3af407f405f83161ad436087631a323ae4138834b05da0d5462c404798ca09e462b400b80ae049c5fe8135008e0e940aa84fd00022c0c70b8c610a1e30cc0c283fb1bee1b443468ccb0f0e109c22b878b0016315a02dcccb0d161a3c34b86d31d7a1b840a7405180021b2413b8c650bce3162022c001081636f45c540138d1e00466b68c4a80170914124824d18aa0144625400786ae2c0c0418a95000e0db41b88c591bf2315a003c059000234cc6258e2b04be096c62b8c8b18a9000e0958bfc800300045c580c71606018c0658c57000e318c02d8c330312019c63084ff00221054001801300f61a2434786930da61d2475781a10f46308c14f81448003001c631805b1866019c63084ff082a004c04080c1088e1d0439f87450d2e1b4c005819f012a0004022803b0cf2312c581821918ae0a7404c400b80be2ecc02d8c33002205540ac800a80bf019c630800718c6016c61984ff082a004c021816100be316c0308b1501290186008806718c202e4200806080b7000c05c80b7115603545c58c5702b6016c34c80b7017222ac5c580cf160600440338c611c5e193462d80619e46317a02dc0b7017222ac5c580cf01ae2c0a008c0070006182425684bf0022055471a8002802300445c5805b1866035462b80cf1606004c0a5873080bf102c58a8ba680b7001c631818900ce318427f819d000e318c0c4806718c213fc20a86cd007f1d64271401180ce31840038c63082a000c00980c7019603245818c571866018c27f8011007e31641ac819f012e1b3201fc189086a11f4270875d0daa0672008c06718c2001c63180c9186613fc0638bfd07f61b44346811a800f000c009806718c201840088c3301e6001c62d803f16062f7402086890d161a3c36086970da60274611805b174e2ffc0ce8b8b09fa032c56f8c57095a0d640a38c5901ce02aa02dc00718b6004c0338011007e2c0c5ee86930e921a3c369800300c230cc0798c6100b62e2c0658c5700be2b7c27e8257034231941ac80fa80bf016c5c580111866027461181571766015400180ed000e316c01f805f0026019c5818bdd0d121c740498c61016612b408b8c5f0732250c6f4409d800e316c0098067007e2c0c5ee86890e3a024c0018c6101ee054417f809e80b7001c62d801300ce004401f8b0317ba1a2438e80931866000c630815900b6308c62f80f702a212b408b403f812600446198003018e2e2c07e803e8127001c62d80111866004c0338c6102aa024c06880c718ae2e2c2058ba70d3e1d2431e8c650c9e31641bb83591365024e0498c2302aa001c62d800300c2004461980f30026019c6308b0317ba010470b86890d1e2ffc5c586c10da6032c0ce8c5709fa0d6456f8c59095a10d40a380e717f9024e0aa800718b6000c0308011186603cc30186090026019c63080b7152a024c581806317ba385c3468b8b0196017c04e8c571a123c6c62a8c5f082220aa049c155007f001c62d800300c2004461980f30026019c63080d1018e315c5c5840b174e1a6c34f86d30e9218f4632864f0219001e0018061002230cc079801300ce31840038b0301a2031c62b8b8b0102143462e80690826044409a8bb30086052c0498695012e1d8c62c8279007d0446001815501fb056471a8c2281e7061c0c28c59015710d45fe405b82c202aa003c011186603cc5fe818500e6)))) (q (q (ReplayFast.packedGroup 6 0x1040298b8b00b2022401f87ef000a31740018c5f08320e2c0058bb300422c0c01e80770d121c941e5861b0d1a01a40438001152a01440c180f3030e308c62c80f11d42179c1838c65072e151401b81b70cde038c07285f709150146044800318be1064034808700021d8c1388051018a315c21b8c65010a020e76f8c548043010401f800100aa014c5c58021017a01540298b8b18c2037401f800318be001462e841900d2021c041843718ca005c13c85d505a1020e04480730006317c1c5841900d2021c00084fb018a12b413886a30d5602c46e987370e5e1b4c1f483cb012e110c10782d118ad014e0058bb302c2014a02ac0011829010600080410852020c22a40418006317c0028c5d08320e2c62d808300821d043458055079601a40438c6117ba0ff45878b030322174c2a1800b1766012c0018c5f04e216bc63284370ba215ec053852f0e45020e62d800318be001462e841900162ecc27e850318c20ff4009844716061d043a286970da60dbc5c58db902aa04b41fd8bfc80ab000c62f800518ba0e2c20c87271a721d0c02084fd0a0631841fe84468083002c5d9804b0006317c000804116f63182020c72107fa047a01fc00518ba000c62f800b176611f424b8c1901062ff200ac4ad0b522be463240058002001424980111d3e15c424984aa800b10cc28184590ade3a7a001c003002a362c6314003800a2e2c0018c3300162ecc0b0809100a500560018c33031200145c5800b1766058402984250002331c23e849b17fa35bc0da4005800630cc0028c5b00162ecc000804118c20054207842f18c601540c484ff033a05540ab8db91a36308c581801f17c2054434484ad007d00560208c61000630cc0028c5b00162ecc059801508fa124c24b8c5d17fa104c1ed8dfb0107334c5f14015802a01046308003186614040208c61082601a405980031866023c0058bb3000203141388083184612e4323803319e5020e041818302ae374a059c00318660104630800b1766318c0c484ff077601563668055002a001462d86d10d1a2f845818d3918c601742f84041800630cc0008091198e12946ee40038166318402080150006104c02080c1000a316c09c8b0317c21a2435a868d00c600041958c630a0e17cc0a48c2304e2020c0c58d3a8183002c5d980df000501060028c5b00aa1a245f0804080ab11f40028c5b0e4a1ad42f88c5d0926016c6314017844a315a00accc718b900160058bb31d122e2c00a8cc718ba0154029816102ba30cc611813916060a2c002868902562ff4166801718c501567448b8b002a331c02a40bd82aa393205acd8100ed018658182dd189600042e985eb0bbe315c63282791ada1a4437e8d2500c20a92029cc6100162ecc0218053160602d462f8eb51d7902d60298b03017a31840058bb300860054663828b0169014e05e8c6100162ecc0298139186604b45fe80ff030a100428083c0817b31840058bb30086316c70b8ba716061a6435880bd08f2041205ec00b1766037c0bd40b5881a3852040c56d0955016e0058bb308fa126c6e48bfc802b020400a8c6100ab109404884e71865005600a80551605005605a8c5d0826002c5d98043072611f403b86890e4a0f2400a80bd17fa125c631805b018230ca02dc00b1766058427f805a818311f41c98c5d016a002c5d9804300ee104c34487250792005400180bd97d633442bf832b1846191c63140558726015205ac3930872015414540819b16318c05a842d1d16331c0008cb7095a02046308d070ad20ed2040c47d00162ecc000841509362ff414384ff010230cc5c581691c990206040800b1766000406f81930d4209c432440b596ea331a059c42509cd02ae5fe809d030a002c5d980ab18b610141e084fd013d02ae23e8bfd037e317460b8bf0813f00046ee8b7b17ed02760058bb317c61adc34b840706dd024e5f18bfc812331742128001152a02445818c1708ae115463180931716013c69180b51b7102460488c5d00162ecc03980950d121a3c369809d02aa05845c58c111c9e12e43c38c63059a38dc5fe409d884a000422a809989fa140c0ce818918c502560058eab1765024662e819700162ecc61180e102ae060c0488b03007a026436886cf0d1a1b0c03b8147012a1e1a04cc00b1766308c0c18157084a00046b7819c8123308c212800b0002305c22a8c6301222e2c0278d4f1a35025e1468299021a315a04ac4ad1961024e27e80930a1e30ca049c081083e01a40058bb3000206240b08dd304e2278a048c00b1766010c040841f00d213f4070818f02ba143c61986e11bee374c367824504e21b0c0a38dc1095a08b41888a1f18a901fe000842b11f101ee5fe80df0655006e0058bb30002006c1518061971609147154021844a08840088c5d0fde01746318061093a00040ba8c571896315412383b5004215d429d88db05c6099a030cc5718c231942ea84b109b50176241817a80ab014c1db401180220e4459c83ed07a100ee20083b700b22e2a008cc5b09fa3184008803b008304e4581401198b6002c5d9847918c230cc0058bb318b6012c27e801118c606240208b03198e317c1fe83c1171604b45fe8adb008b05546dc404189fa00ee00980928023316c27e8c6100222ff40968b03008a004e5f08d7505a900462198c611866002c5d98c5b0096) (q (ReplayFast.packedGroup 6 0x18422b4007800a30cc0958007002b001409c8c32800f31740018c5f00162ecc581803d002a02d400a800b1766001c5fe80df0006317c62e838b083200146198087051601e4632805518c6064c19586b70d7e1cdc39783eb079a16c435040159606001c5fe800318be317420c8005186611f42418c63002a0a2c1e38cbf1986174c2568079006e18ec63281fb0e7500560028c330a0e002c5d9803d0006317c62e838b0832015463080770d121a4c392871d0e92337c31d83eb002a1122003cbfd000e318462e800b1766037c0018c5f0832001461980870002143c2298b7b013e318c00bc193006e1a82003c00318be0014619840107fa2e2c62d80590b6e16d40aa8c23031610e40058bb30006317c62e841900d20014619808702722c0c145803d00ee001c02f8688800b002c5d98001000a062400b8c6100a613fc5c5801b18b639340aa819d0da21ae40108c5d008e01ea010c01718c2006c62d80210006317c1c8803a8043008403280408043001400b8c6109fe000c62f841b0312021c0058bb30042058c6e940218036316c0108bfd007e011c0258c6504f2011462b4047802e3174023812d0515011e0018c5f07161a3469c801718c2002c5d9874f008e2e44581404b8722126c56a403f802e014c5c5801b18b60164044800518c213fc0c484dd0006317c0058bb300021b443a1819d034233040aa8157053e02846118c5704aa097407887d701363cc425e4021802e001463084ff0312002c5d9802118ae0114632803f0d721b441dd403f80162ecc06f801b18b600fc0024045802e014c5c5801b18b6016413f80828043002c5d980df0036316c002801718c213fc0018c5f0836062404380f918ca008422587430d7200fe5f1832b08fa286462e402180162ecc06f801b18b6001400b8c6109fe062414f81a100de1b4462e86b90655006e00b80531716001463084ff0006317c20d8189010e002c5d983fd00262c0c00d83db18ba04b4112822117fa315c03280df01f23194094847d00b6129c35086bf04e21d240bf820c8037111c3a286d3008a067200bc0170042316c00281890006317c0058bb3003600fc5c5840506de017434c869509be1ae40358be30083018c5fe812d160500fe00b8021000a06240018c5f00162ecc01f8c5d0352010435c804f0f0d00fe01f80170006317c002841b0312021c0008a9500a2126c02d8bfd19a201940584041802e002c5d9802118b6012c00281890006317c0d48d390d1a021200dc03f0036005c0018c5f0042316c1c3800b1766012c002841b031201cc5c5807f18ba06a40208d390d1a1cdc1f483a9010b01dc60c8047160501fe0018c5f0836002c5d98001152a014423e849b17fa0a1c27e8ddc80e70e1c202836f16260fa2028cde1004600cc21380730eaa0142039c0f501490146244864508b2198c2554041802e000c62f80050836062404380690d4500fe00d800318be008462d8387000a002c5d98c23096608fc36286cb0d721cf417e840507522e2c35d8b03025a36e46d78bfd03ea027c2bf401b80162ecc0108c5b009600140018c5f0036308c0708157096600fc082401b8082006c5fe812d00a1017620283c080a313f400b800b1766008462d804b0006317c002841b031213740438b0300c6374c69d81550d1a1f5c03b84e9097a1e1c2378de08037010427e801700162ecc0108c5b0096000c62f800508360624043800101be2b6c00d86a102aa2e2c23e848318ba20bc6f040418082114a027c12d00ba024a020c041002e002c5d9802118b6012c0018c5f000a106c0c480871ad22c0a020c00318be01045c5812d0155010654a804f0dae376a01fc2f3047d005e01f8b03002e000423e804718ba378413884270081011e02e8004807f01cc0108001007e1e1c213803708ad00fe010801708fa09c462d8005000200fc62e84271bc2010601780c4807f002c5d9804b00ee1a24138800318be106c0008e43059a150c5fe804118ae00fc21585e305c2029a01fcc650b5e00dc26d401780162ecc0108c5b0096000c62f803f17fa005c581804718ba1e1c05a404784e20004213849b1bc200bc7034017807e2ff400b8041800209dc139827918b23154632808d1b8500fe054800318be008462d838700162ecc02580050312021c06f8be31bbe00fc581809d1716011c0208c56808f013c10c8c4b0376020a020c27704e609e462c8c5500fe319201fccd10d1e025201bc5eb0bbe011a010c03f17fa002c5d98005006e2f8c35c86d1004201041fd84fd0006317c000809d17162cfc2298455056a10ac0234041800a00fc5fe803700162ecc06f800318be106c0c480870d4100de23e8483006d00fe0968b03007e308c045800b176600f4010800318be001420d8189010e00047558d690d1e09c436980c5013210ac632845304f217ac62b403f9606002c5d9800318be075c0024037837e3172010c00b176605540b08e4f1715006e2028546800b318c0018c5f010e002c5d9800518ba01a420c8021006e3184029828b07b62e2c06e8c5b044a08840968c5718962ff406f801b18b20d7c63282790baa17d41e38ba88037000c62f8087003611143cd8edd0de900de02a8c628043318c0008c1500162ecc6318021160600f403b86890d1a01040028c5d00a62e2c02c803717fa0614028403798c6) (ReplayFast.packedGroup 6 0x334069829719fe003c1da80a70402006c000843f05720ab413a804300461a7463683dd1621003e2b58002800f000c2b58007000613b432f862500120d8a003c0030bb613b432f882907da19cc2a187eb09fa0bb40fb8007001e143c06982a1014e05541da84a5026e049c0858011097a331c231843f03fe019c5978275031201f2008c203091d003e276865f00060d9c1f685db0fd626fc5dd400d8ae2000a003c0d501b22eea001c4a9000e003c5dd87eb002e00340078bbb094a004c01880030c0218a463e8ea112da04fc10f807100d9000e0078bbb0fd600c400180c5019a00fc2768011001a11d4003802d0aa612041fa8585003e359c13286410c1611c40f3401f8cbe00940048341003e1912008c00f177600c4008400d800e003c5dd80310fd613b4453800d002317fc2c3803e801b001c27687eb114e004c0078b4b02aa2eec01684a5001213f4008881707ca048c3008603097a12046dd81810c860cfc2bc800d027e034c683400d9b7604f410f8213039a15044b88039001a00842638aa5077e1eac3db8c38804300841df8aa5074e1edc1894021918e041c46a4011800e13b43f588a70026003c5dd802d094a00c4004865f0c960a6406289e901a603343208b4b0af2006c09f80210fa611bc0f08228800f13b432f8009001e2eec0188207008213b432f8657001220e43008c7d0026003c01980bf052a09c40748eb71d3234c475084bd190217fc5478025177613f4256803b0302190c19f85910032131456c882702d6001c01a84c7077e00dc032838f002231ea01dc8390c0231f42fc8bbb006205c401d4033801e13b432f865701d2002441c860118fa3a6425e85ff177602fc0a68033008a13b430084bd177600c432f87c71e760452022c6430b22209a020c5731d2d00c627684250856208a009c4a9004a004c01884ed00121bbc6b2878107c6076a01fc0030ba220e2018c013001e2eec01f8839085600c4104403f977613b430084bd004a044c4134031801e13b4001883904d21742009c00f177613b432f80130c0217e425e8c7d084a05bc3e380310076003c5dd84ed0c0212f421287eb0cbe192c4538d97040900ee0048207158900c65dd8425001213b43778585040e115a009c00f177613b400188390856004c25e8c7d02de09a402485851b8a199400fc60f0af1004e276865f1aca00243f5846f06c604dc08581270579003e007881701d213b43f581a7037a26fa007c00f003e004c018801e802700243e584ed1072180425e8c7d00260d52018c0091b05007e004800f0f961fac276865f07ca195c30085c30b8a12f463e881b021100460c9841f09062094583400f802213b43f9800e802300246c184ed151e003e2bc84ed0cbe003c7688657051a15cc27681a70aa610c400885d0801f0024276865f001e12f43008362801f0024276865f001e20e432b860118fa3a6460681e50027069c0618108801f15cc3f584310902003c40d85d10b0a004c06480250012183c32f8645189e0d02009c7eb09da19244ef886718f900460d78236801f10c4001860118fa172c1fc8033034e0532004c7eb09da197c0098009035626240d98553018a0f9432b85cb0c02042463e4009802600fc276865f1776003c00485db0396195c05d814d08a200c401d845b181a0102004c00f1776004c276865f001220a401d820880132eec00f800909da1c4c007855301a6114405b801108ea004c3e785d105661614022860f10420ca4325860b08e232b41294045803e2eec2288041895215e200fc00f1776004c27687eb13ae180463e801f0b9600ea00fc0130fd60312008cbbb0fd600b2007cbbb09da197c00f800f07ca195c14680d90021007e19c8bbb002613b43f5865f01760d444f480d9009d004e01f84ed0f9e197c06180b9003e2eec212820b0856004c2a9401f8cbe069405c80c3007e13b43e781ab0aa61094218811d0cae009430085f905920db4149836906d600c409c8379003e00c429e81f2807f13b401f8041008a12f4023842503622eea023c4ed0cbe00fc0208045097a1fac19b80470f8617e432a80031072142c4c4858b056e2eec0668d668083197c19b84ed0f9e1fac51e804106a2012c4f482ab009f04dc3cf404b83aa25f2023c4ed007e011408484bc808b11c40a6403f89da197c63e84c1039617ec2378431007e0fe2020c65f001e082c155403f866e1f0a01ec1cf00e100ee1178e2c806f2e745cf8549171900d66348c9f0a923272011cb95191e0ac461e8c9318de31d4642841b03123912010c655086a182a00dc137063a27b200bc4511305005652f886c802714e403a80118c0206e2005c61505ee1532003c035004607ca002c81b000713b441c829907c9000600a8b03000e0014619800318be021c0058bb30002004462d801308fa006c631841b00420f84630849b084e143c5fe845901be005a010c01b18c6004c0058bb3002a2c0c01e80070b12016a00dc0130926001a009c01b18c2001c00983d7000a30cc000850f0102116200dc00318be004462d8387002a2c0c1f083fd025e3d42009c01118b6005458180070006317c213843318c2318c1f08be100261fbc34484df059d00460058bb3002a2c0c01e8007002214346318d5f00b500460088007093e2ce2008c01b000e00440378d30803700540038001084e))) (q (q (ReplayFast.packedGroup 5 0xcd402b80010c42000c012893900ae000431080030c520d7402b80010c42189c001800b09922992005c0570c42189426280010006002c2d48ecc80170b143108625098a015c000862703c6184c005821714ea0f1c148400b8992000e02b86210042003c05781cf0c52002400c80250016015c2b980310002184c31a87970f3a1bcc37f868100061c2c00d40039176000c4fe400b801e07a431080570cbe003c530800a801f015c0008621144a015c0008a3f0c52002430986370f2e006402b865f000218942fc802503a2001c053800f05b62afa007c23111e5003628a85191501002e00080268013002402b80af0c1e00343a983390a7a3712004c00d001200ac4cd400981460024015800d04d6036a004c009001a0d3c282831b0ab2048411c821b1041002600686310af20aec194800b005a003c4fd834f0a0a1abc11c80090bbe00740178121043a0ee410a8320801f00340158969004a003415d8329005623f433087c500220d0c007803d0205003e483893f10a6244416581430d0d002e15d89ef0362208432181310c96007a004c329001d001641980570052274c009803313aa18e43ce86810012002c4e787e90cbe203400282828067002c2b889ce8013002c4e785710066273446989d5158e0022019c00b0ad6273a005c00b00662752005c00b0aea2732019c00b139a090431c87970dfe009448b870b1301002e00982ed0052274c28a8025122e00cc4ea863915262b1c3ce8681006a002c2ec817904ea347201ac025122e00cc4ea86390f2a185428a85a713022fbc02b80011a62100a019c4a900ad004e02b8013139e00cc4e68515006227544da894d136e20643b280250946000448b89c7154e2722019c0310aea2752018c9b50026273c4a6861d0c6a1e5c3b389b7103200c44e64013802615ac4e64013804a245c2b889d50026071a018c0af039e00944098916805326d42bb89d50ae627342b789cf04de00a2016c0c306a2171425d401b950a006c26489448047015c010c0011449007e327810080372a141134017816e02e449e401383be015a008c011001e04ec4c184bb041617b2008c1b1055e0dda007c2bf0359003600080568013009448b4007867e1f0a002c7eb10e5000e12780ad0f050006000800d09da197c001882900120a842324001800e000c2ed85cf09da197c1b383ed0c4a00243f58b4b0df20014000860918fa10f406282fb0606034c09f40018002000c37c80070bb6173c276865f10520fb431287eb058219044f44001800e000c31287eb07da001437c84ed169605542ed85cf0cbe20a41b3800909d2130425e843d0bf6031401682ed1bfe) (ReplayFast.packedGroup 3 0x24007815f0b72088c2cc865101de38a4147400d800200344018a5f0ece000c6f58573000e000401289571036031400a8011157e2ad455b80190e0d0046099826101961904787400d8ae60004005c025157e266c16d8b26800f00043a94003804a015c0008abf0026003400580570cbe18a430985f90006001c0e88071039e352c4564003802600340018057000218a400880199566266a009c00d00ae000431480af039e0046409824a801b1884011400b8c42189c312862900ae000c000800f03c6002c00884c5001a184c0538a6f075a14c4162835c8023003c00080251271003e00480188017015c2b980010c42)) (q (ReplayFast.packedGroup 2 0x2c31c87970dfe003432f80010012000c0578acd148a073c1ec870b0485001631c800d0cbe00040048003004a27f400284c905122462002c003004a0944002400b8c721e5c012800100162afc55b80190fa900360038003002218e43cb800d14be000c6f585730002009419f804d127900466f5865f0002) (ReplayFast.packedGroup 1 0x2b84a90002289402b8005001a001c32f800314c218c419f8ef50002005c0fb8578800b0024003865f000629840068631001e043c2bc4003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25195 : (runProg 6 (evenMask 217) (s25195,get4 s25195 0) p25195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h64 h76 h79 h84 h93 h100 h102 h106 h108 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4515 u102 102) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z952 84),(R Z5690 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1928,Z7222,Z1928,Z1928⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5005 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5858,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,(R Z7734 u28 28),Z2204,Z2204⟩,Z3335⟩,⟨⟨Z459,Z5299,Z459,Z459⟩,⟨Z1375,Z6807,Z1375,Z1375⟩,(R u46 Z2469 46),Z3568⟩,⟨⟨(R Z704 u110 110),(R (R Z5511 u93 93) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1658,Z6925,Z1658,Z1658⟩,(R (R Z2741 u54 54) u61 61),Z3825⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5728 u102 102),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1996 7),Z7300,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z294,Z5027,Z294,Z294⟩,⟨Z1197,Z6715,Z1197,Z1197⟩,Z2241,Z3382⟩,⟨⟨(R u76 Z529 76),(R (R Z5363 u102 102) u106 106),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u84 Z1431 84),Z6834,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2542 121),Z3633⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z5552 u93 93),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u65 Z1704 65),Z7045,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2813 126),Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4927 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u93 93),(R Z5763 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2042,(R Z7450 u28 28),Z2042,Z2042⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z329 71),Z5205,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1232,Z6741,Z1232,Z1232⟩,(R (R Z2345 u110 110) u125 125),Z3441⟩,⟨⟨Z599,Z5395,Z599,Z599⟩,⟨(R Z1547 u93 93),Z6857,(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2611,Z3690⟩,⟨⟨(R u65 Z843 65),(R Z5603 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,Z7121,Z1767,Z1767⟩,Z2858,Z4069⟩⟩,⟨⟨⟨Z88,(R (R Z4969 u93 93) u106 106),Z88,Z88⟩,⟨Z1119,Z5791,Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R Z7592 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u1 Z392 1),(R Z5261 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,Z6772,Z1319,Z1319⟩,Z2423,Z3501⟩,⟨⟨Z663,(R Z5461 u102 102),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6892,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2655,Z3757⟩,⟨⟨(R u84 Z894 84),(R (R Z5654 u100 100) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,Z7183,Z1831,Z1831⟩,(R u116 Z2911 116),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4528 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z998 84),(R (R Z5710 u102 102) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u46 Z1935 46),Z7243,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5009 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5990 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u44 44),(R Z7743 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3351⟩,⟨⟨Z472,Z5324,Z472,Z472⟩,⟨Z1388,Z6811,Z1388,Z1388⟩,Z2488,Z3579⟩,⟨⟨(R u7 Z714 7),(R (R Z5529 u93 93) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),Z6950,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2758,Z3829⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4630,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R Z5733 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2012 71),(R Z7359 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z312 7),Z5033,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1209 84),Z6720,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u108 (R u76 Z2287 76) 108),Z3388⟩,⟨⟨(R u76 Z578 76),(R Z5367 u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6840 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u121 Z2550 121),Z3645⟩,⟨⟨Z799,(R Z5567 u93 93),Z799,Z799⟩,⟨Z1723,(R Z7058 u28 28),Z1723,Z1723⟩,Z2826,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4932,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,(R Z5768 u106 106),Z1079,Z1079⟩,⟨(R Z2053 u8 8),Z7471,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z5224 u93 93) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z6748,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u62 (R u46 Z2354 46) 62),Z3447⟩,⟨⟨Z625,(R Z5425 u93 93),Z625,Z625⟩,⟨Z1559,Z6864,Z1559,Z1559⟩,Z2632,Z3696⟩,⟨⟨(R u65 Z854 65),(R Z5609 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z7132 u28 28),Z1787,Z1787⟩,(R u127 Z2865 127),(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4980 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,Z5817,Z1125,Z1125⟩,⟨(R u121 Z2121 121),Z7609,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u1 Z402 1),(R Z5266 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1339,Z6782,Z1339,Z1339⟩,Z2428,Z3517⟩,⟨⟨Z680,(R Z5467 u106 106),Z680,Z680⟩,⟨Z1638,Z6896,Z1638,Z1638⟩,(R u116 Z2693 116),Z3778⟩,⟨⟨(R u84 Z903 84),(R (R Z5658 u100 100) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,Z7193,Z1893,Z1893⟩,(R u116 Z2921 116),(R Z4432 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4560 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1004 84),(R (R Z5714 u102 102) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1981 7),(R Z7254 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z247,(R Z5014 u106 106),Z247,Z247⟩,⟨(R u71 Z1169 71),Z6142,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2217 108),(R Z7749 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3357⟩,⟨⟨Z483,(R Z5334 u93 93),Z483,Z483⟩,⟨Z1392,(R Z6819 u28 28),Z1392,Z1392⟩,Z2500,Z3609⟩,⟨⟨(R u7 Z722 7),(R (R Z5536 u93 93) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z6984,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2767 u125 125),Z3840⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5741 u102 102),Z1038,Z1038⟩,⟨(R u71 Z2019 71),Z7411,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z5039,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u84 Z1219 84),Z6731,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u46 Z2302 46),Z3415⟩,⟨⟨(R u76 Z584 76),(R Z5374 u106 106),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6847 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3653⟩,⟨⟨(R u76 Z803 76),(R Z5577 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1734,Z7090,Z1734,Z1734⟩,Z2838,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4945,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5772 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2076,(R Z7524 u28 28),Z2076,Z2076⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u71 Z366 71),(R Z5233 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z6753,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u62 (R u46 Z2362 46) 62),Z3471⟩,⟨⟨(R Z650 u93 93),(R (R Z5444 u100 100) u106 106),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u127 Z1588 127),Z6884,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u116 Z2642 116),Z3716⟩,⟨⟨Z873,(R Z5613 u106 106),Z873,Z873⟩,⟨(R Z1813 u100 100),Z7147,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2874,(R Z4210 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4985,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z5828,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z7647 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨(R u65 Z424 65),(R Z5271 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z6786,Z1358,Z1358⟩,(R u127 Z2435 127),Z3524⟩,⟨⟨Z686,Z5473,Z686,Z686⟩,⟨Z1646,Z6903,Z1646,Z1646⟩,(R u116 (R u84 Z2701 84) 116),Z3786⟩,⟨⟨Z910,(R (R Z5663 u100 100) u106 106),Z910,Z910⟩,⟨Z1909,Z7199,Z1909,Z1909⟩,(R u57 Z2941 57),(R (R Z4472 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4570 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R Z5722 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),Z7267,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z271 u8 8),(R Z5018 u106 106),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u71 Z1175 71),(R Z6542 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2223 108),(R Z7760 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3375⟩,⟨⟨(R Z515 u12 12),Z5344,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1425 84),Z6830,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z2518 57),Z3616⟩,⟨⟨Z768,(R (R Z5544 u93 93) u106 106),Z768,Z768⟩,⟨(R u65 Z1698 65),(R Z6996 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2800 126),Z3860⟩⟩,⟨⟨⟨Z35,Z4922,Z35,Z35⟩,⟨Z1056,(R Z5758 u106 106),Z1056,Z1056⟩,⟨Z2030,Z7425,Z2030,Z2030⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z5197 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),Z6737,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2336,Z3425⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5378 u106 106),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u126 Z1542 126),Z6851,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2596,Z3665⟩,⟨⟨(R u1 Z814 1),(R Z5599 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7102,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u127 Z2853 127),Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4958,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5781 u106 106),Z1108,Z1108⟩,⟨(R Z2081 u100 100),(R Z7588 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z370 71),(R (R Z5248 u100 100) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,Z6759,Z1288,Z1288⟩,(R u62 (R u46 Z2368 46) 62),Z3491⟩,⟨⟨Z654,(R Z5457 u102 102),Z654,Z654⟩,⟨Z1614,Z6888,Z1614,Z1614⟩,(R u116 Z2646 116),Z3750⟩,⟨⟨(R Z887 u20 20),Z5627,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1817,Z7158,Z1817,Z1817⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4230⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4995 u100 100),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u7 Z1139 7),Z5838,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2154 46),(R Z7694 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3325⟩,⟨⟨(R u65 Z431 65),Z5277,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z6792,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u127 Z2444 127),Z3547⟩,⟨⟨(R Z700 u110 110),Z5486,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1654,Z6909,Z1654,Z1654⟩,(R u116 (R Z2713 u100 100) 116),Z3806⟩,⟨⟨(R Z942 u20 20),(R (R Z5667 u100 100) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1920 u102 102),Z7210,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 Z2949 121),(R Z4486 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4516 u102 102) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R Z5696 u100 100),Z958,Z958⟩,⟨(R u46 Z1929 46),Z7224,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5006 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R Z7736 u28 28),Z2207,Z2207⟩,Z3337⟩,⟨⟨(R Z461 u12 12),(R Z5316 u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1379,(R Z6808 u28 28),Z1379,Z1379⟩,(R u108 Z2485 108),Z3570⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z6933,Z1659,Z1659⟩,(R (R Z2744 u54 54) u61 61),Z3826⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5729 u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1997 7),(R Z7322 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z295 u102 102),Z5029,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1203 u8 8) u20 20),Z6716,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,(R u108 Z2274 108),Z3384⟩,⟨⟨(R Z545 u79 79),(R Z5364 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u76 Z1432 76),Z6836,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u121 Z2544 121),Z3635⟩,⟨⟨(R u76 Z795 76),(R Z5560 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1706,Z7046,Z1706,Z1706⟩,(R u126 Z2816 126),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4928,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u93 93),(R Z5764 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2044,Z7461,Z2044,Z2044⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z332 71),(R Z5211 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z6743,Z1235,Z1235⟩,(R (R Z2346 u110 110) u125 125),Z3443⟩,⟨⟨Z609,Z5408,Z609,Z609⟩,⟨Z1553,Z6860,Z1553,Z1553⟩,Z2613,Z3691⟩,⟨⟨(R u65 Z845 65),(R Z5604 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,Z7123,Z1768,Z1768⟩,(R u127 Z2859 127),(R Z4078 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4971 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5792,Z1121,Z1121⟩,⟨(R u57 Z2097 57),(R Z7594 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u1 Z395 1),(R Z5262 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1336,Z6774,Z1336,Z1336⟩,(R Z2425 u63 63),Z3503⟩,⟨⟨(R u46 Z665 46),(R Z5464 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1633,Z6893,Z1633,Z1633⟩,Z2658,Z3763⟩,⟨⟨Z899,(R (R Z5655 u100 100) u102 102),Z899,Z899⟩,⟨(R (R Z1839 u44 44) u52 52),Z7188,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2914,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4530 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5711 u102 102) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1937,(R Z7249 u28 28),Z1937,Z1937⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5010 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5998,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u44 44),(R Z7745 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3352⟩,⟨⟨(R u76 Z477 76),(R Z5327 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1389,Z6812,Z1389,Z1389⟩,Z2489,Z3589⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z6961 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2761,Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5734 u102 102),Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z7398,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z314 7),Z5034,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R Z6721 u28 28),Z1210,Z1210⟩,(R u108 (R (R Z2289 u100 100) u106 106) 108),Z3390⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5368 u102 102),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6841 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u121 Z2551 121),Z3647⟩,⟨⟨Z800,(R Z5568 u93 93),Z800,Z800⟩,⟨Z1724,Z7075,Z1724,Z1724⟩,Z2828,Z3915⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4933,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z5769 u106 106),Z1082,Z1082⟩,⟨(R Z2054 u8 8),(R Z7491 u28 28),(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z5225 u93 93) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z6749,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 (R u46 Z2356 46) 62),Z3449⟩,⟨⟨Z632,(R Z5432 u102 102),Z632,Z632⟩,⟨Z1564,Z6866,Z1564,Z1564⟩,(R Z2634 u52 52),Z3703⟩,⟨⟨(R u65 Z856 65),(R Z5610 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z7138,Z1788,Z1788⟩,(R u127 Z2866 127),Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4981 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,Z5818,Z1126,Z1126⟩,⟨(R u121 Z2123 121),Z7613,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z418 65),(R Z5268 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R Z6783 u28 28),Z1340,Z1340⟩,Z2429,Z3519⟩,⟨⟨Z681,(R Z5468 u106 106),Z681,Z681⟩,⟨Z1640,Z6898,Z1640,Z1640⟩,(R u116 (R u84 Z2696 84) 116),Z3780⟩,⟨⟨(R u84 Z904 84),(R (R Z5659 u100 100) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,Z7194,Z1894,Z1894⟩,(R u116 Z2923 116),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4562 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5715 u102 102) u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1984 7),Z7258,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3018⟩,⟨⟨(R Z268 u8 8),(R Z5015 u106 106),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u71 Z1171 71),Z6202,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2220 108),(R Z7751 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3359⟩,⟨⟨(R Z491 u106 106),(R Z5335 u93 93),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1421,Z6821,Z1421,Z1421⟩,(R Z2504 u110 110),Z3613⟩,⟨⟨(R u7 Z723 7),(R (R Z5538 u93 93) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z6993 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2769 u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4662,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5745 u102 102),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z7413 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z318 71),Z5040,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1220 84),Z6732,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2310,Z3417⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5375 u106 106),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6848,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3656⟩,⟨⟨Z804,(R (R Z5587 u100 100) u102 102),Z804,Z804⟩,⟨Z1735,(R Z7097 u28 28),Z1735,Z1735⟩,Z2848,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4946,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z5775 u106 106),Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7526 u28 28),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u71 Z367 71),(R Z5237 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R Z6754 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 (R u46 Z2364 46) 62),Z3472⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5454 u102 102) u106 106),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u127 Z1597 127),Z6885,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u116 Z2643 116),Z3718⟩,⟨⟨Z882,(R Z5614 u106 106),Z882,Z882⟩,⟨(R Z1814 u100 100),Z7149,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2878,(R Z4214 u106 106)⟩⟩,⟨⟨⟨Z141,Z4987,Z141,Z141⟩,⟨(R u7 Z1132 7),Z5832,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u106 106),(R Z7689 u28 28),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3319⟩,⟨⟨(R u65 Z427 65),(R Z5272 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1361,Z6787,Z1361,Z1361⟩,Z2438,Z3528⟩,⟨⟨Z689,Z5476,Z689,Z689⟩,⟨Z1650,Z6905,Z1650,Z1650⟩,(R u116 (R u84 Z2705 84) 116),Z3789⟩,⟨⟨Z915,(R (R Z5664 u100 100) u106 106),Z915,Z915⟩,⟨Z1911,Z7203,Z1911,Z1911⟩,(R u57 Z2946 57),(R (R Z4474 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4571 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5725 u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1992 7),Z7273,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z285,(R Z5019 u106 106),Z285,Z285⟩,⟨Z1182,(R Z6550 u28 28),Z1182,Z1182⟩,⟨(R u108 Z2224 108),(R Z7762 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3376⟩,⟨⟨(R Z518 u12 12),(R (R Z5352 u100 100) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),Z6831,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2535 121),Z3619⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5545 u93 93) u106 106),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u65 Z1700 65),(R Z6998 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2803 126),Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4923 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u93 93),(R Z5759 u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2035,(R Z7445 u28 28),Z2035,Z2035⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u71 Z325 71),(R Z5198 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1226 84),(R Z6738 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2339,Z3427⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5379 u106 106),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u126 Z1544 126),Z6853,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u116 Z2598 116),Z3668⟩,⟨⟨(R u1 Z817 1),(R Z5600 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7106,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2854,Z4061⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4959,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1112,(R Z5783 u106 106),Z1112,Z1112⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7589 u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z386,(R Z5256 u100 100),Z386,Z386⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6761,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u46 Z2370 46),Z3493⟩,⟨⟨(R u46 Z656 46),(R Z5458 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6889,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 Z2647 116),Z3753⟩,⟨⟨(R Z888 u20 20),Z5629,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1819,Z7164,Z1819,Z1819⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4239⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z5002 u102 102) u106 106),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u7 Z1141 7),Z5839,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7705,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3326⟩,⟨⟨Z436,Z5289,Z436,Z436⟩,⟨Z1368,Z6794,Z1368,Z1368⟩,(R Z2449 u79 79),Z3548⟩,⟨⟨(R Z701 u110 110),Z5491,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1655,Z6912,Z1655,Z1655⟩,Z2719,Z3818⟩,⟨⟨Z943,(R (R Z5668 u100 100) u106 106),Z943,Z943⟩,⟨Z1923,Z7212,Z1923,Z1923⟩,(R u121 Z2952 121),(R Z4490 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4524 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R Z5708 u102 102) u106 106),Z969,Z969⟩,⟨Z1931,Z7227,Z1931,Z1931⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5007 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5958,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2208,(R Z7741 u28 28),Z2208,Z2208⟩,Z3339⟩,⟨⟨(R Z462 u12 12),(R Z5317 u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,Z6809,Z1384,Z1384⟩,(R u108 Z2486 108),Z3572⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z6938,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2748,Z3827⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5730 u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2007 71),(R Z7355 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z296 u102 102),Z5030,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1205 u8 8) u20 20),Z6717,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,(R u108 (R u76 Z2275 76) 108),Z3385⟩,⟨⟨(R u76 Z573 76),(R Z5365 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6838,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u121 Z2547 121),Z3642⟩,⟨⟨(R u76 Z796 76),(R Z5563 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1712,Z7048,Z1712,Z1712⟩,(R Z2821 u102 102),Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4929,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5765 u106 106),Z1076,Z1076⟩,⟨Z2047,Z7463,Z2047,Z2047⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5212 u106 106),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1239 57),Z6745,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2347 u125 125),Z3445⟩,⟨⟨Z620,(R (R Z5421 u93 93) u106 106),Z620,Z620⟩,⟨Z1554,Z6862,Z1554,Z1554⟩,Z2625,Z3692⟩,⟨⟨(R u65 Z847 65),(R Z5605 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,(R Z7129 u28 28),Z1770,Z1770⟩,(R u127 Z2860 127),(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4972 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,Z5794,Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R Z7596 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z396 1),(R Z5263 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1337,Z6779,Z1337,Z1337⟩,(R Z2426 u63 63),Z3505⟩,⟨⟨(R u46 Z667 46),(R Z5465 u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1635,Z6894,Z1635,Z1635⟩,Z2659,Z3775⟩,⟨⟨(R u84 Z901 84),(R (R Z5656 u100 100) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7189,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u116 Z2916 116),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4535 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1001 84),(R (R Z5712 u102 102) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u46 Z1939 46),(R Z7250 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5012 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z6030,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2213 u44 44),(R Z7747 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3353⟩,⟨⟨(R u76 Z478 76),(R (R Z5329 u93 93) u102 102),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1390,Z6813,Z1390,Z1390⟩,(R u108 Z2497 108),Z3591⟩,⟨⟨(R u7 Z719 7),(R (R Z5534 u93 93) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),Z6963,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2764,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z5735 u102 102),Z1025,Z1025⟩,⟨(R u71 Z2016 71),Z7403,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z315 7),Z5036,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1215 84),Z6724,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2295,Z3412⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5369 u102 102),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1461,(R Z6843 u28 28),Z1461,Z1461⟩,Z2556,Z3649⟩,⟨⟨(R u76 Z801 76),(R Z5569 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1726,Z7077,Z1726,Z1726⟩,Z2829,Z3923⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4941 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,(R Z5770 u106 106),Z1088,Z1088⟩,⟨(R Z2055 u8 8),Z7504,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z364 71),(R Z5227 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),Z6750,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u62 (R u46 Z2358 46) 62),Z3469⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5433 u106 106),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R Z1578 u63 63),Z6868,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2635 u52 52),Z3708⟩,⟨⟨Z859,(R Z5611 u106 106),Z859,Z859⟩,⟨Z1791,Z7140,Z1791,Z1791⟩,(R u127 Z2868 127),Z4094⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,Z5820,Z1127,Z1127⟩,⟨(R u121 Z2125 121),(R Z7644 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z421 65),(R Z5269 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z6784,Z1341,Z1341⟩,(R u127 Z2430 127),Z3521⟩,⟨⟨Z683,(R Z5469 u106 106),Z683,Z683⟩,⟨Z1642,Z6900,Z1642,Z1642⟩,(R u116 Z2697 116),Z3783⟩,⟨⟨(R u84 Z905 84),(R (R Z5660 u100 100) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z7195,Z1897,Z1897⟩,Z2928,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4564 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5717 u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1986 7),Z7262,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z269 u8 8),(R Z5016 u106 106),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u71 Z1172 71),(R Z6410 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2221 108),(R Z7753 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3372⟩,⟨⟨Z493,(R Z5337 u93 93),Z493,Z493⟩,⟨(R u84 Z1422 84),Z6822,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z2509 57),Z3614⟩,⟨⟨(R u7 Z725 7),(R (R Z5539 u93 93) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z6994 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2770 u125 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z5753 u106 106),Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z7415,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z319 71),Z5043,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1221 84),Z6733,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2332,Z3422⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5376 u106 106),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u126 Z1539 126),Z6849,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2585 u54 54) u58 58),Z3661⟩,⟨⟨(R Z808 u79 79),(R (R Z5588 u100 100) u106 106),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z7099,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R Z2849 u63 63),Z3939⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4955 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5777 u106 106),Z1105,Z1105⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7568 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u71 Z368 71),Z5245,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z6756,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 (R u46 Z2365 46) 62),Z3475⟩,⟨⟨Z652,(R Z5455 u102 102),Z652,Z652⟩,⟨(R (R Z1600 u79 79) u93 93),Z6886,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R u116 Z2644 116),Z3722⟩,⟨⟨Z884,(R Z5615 u106 106),Z884,Z884⟩,⟨(R Z1815 u100 100),Z7153,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2888,Z4218⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4991 u100 100) u102 102),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u7 Z1135 7),Z5833,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2141 46),(R Z7690 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3321⟩,⟨⟨(R u65 Z428 65),(R Z5274 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z6788,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u127 Z2439 127),Z3545⟩,⟨⟨Z692,Z5483,Z692,Z692⟩,⟨Z1652,Z6906,Z1652,Z1652⟩,(R u116 (R u84 Z2707 84) 116),Z3803⟩,⟨⟨(R Z938 u20 20),(R (R Z5665 u100 100) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,Z7204,Z1914,Z1914⟩,(R u57 Z2947 57),(R (R Z4476 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4590,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1010 84),(R Z5726 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),Z7275,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z287,Z5021,Z287,Z287⟩,⟨Z1184,Z6713,Z1184,Z1184⟩,⟨(R u108 Z2225 108),Z7800,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3378⟩,⟨⟨Z519,(R (R Z5353 u100 100) u106 106),Z519,Z519⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6832,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u121 Z2538 121),Z3620⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z5547 u93 93) u106 106),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u65 Z1701 65),Z7009,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2807 126),Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4924,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1072,(R Z5761 u106 106),Z1072,Z1072⟩,⟨Z2036,(R Z7446 u28 28),Z2036,Z2036⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z326 71),Z5200,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1227 84),Z6739,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2342 u110 110) u125 125),Z3428⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5382,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1545 126),Z6855,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u116 Z2599 116),Z3670⟩,⟨⟨(R u1 Z823 1),(R Z5601 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z7111,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,Z2855,(R Z4065 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4960,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5786 u106 106),Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z7590 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z387,(R (R Z5258 u102 102) u106 106),Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6764,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2401,Z3498⟩,⟨⟨Z657,(R Z5459 u102 102),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6890,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 Z2649 116),Z3754⟩,⟨⟨(R u84 Z891 84),Z5635,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,Z7166,Z1822,Z1822⟩,(R u116 Z2905 116),(R Z4272 u102 102)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5003 u102 102),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u7 Z1143 7),Z5844,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z7707,Z2189,Z2189⟩,Z3328⟩,⟨⟨Z440,Z5292,Z440,Z440⟩,⟨Z1372,Z6795,Z1372,Z1372⟩,Z2454,Z3550⟩,⟨⟨(R Z702 u110 110),Z5494,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1656,Z6920,Z1656,Z1656⟩,Z2735,Z3823⟩,⟨⟨(R u84 Z945 84),(R (R Z5669 u100 100) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,(R Z7217 u28 28),Z1925,Z1925⟩,(R u121 Z2953 121),(R (R Z4513 u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4526 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),(R (R Z5709 u102 102) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u46 Z1933 46),Z7241,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5008 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z5962,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,(R Z7742 u28 28),Z2209,Z2209⟩,Z3341⟩,⟨⟨(R u76 Z469 76),Z5321,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1386,Z6810,Z1386,Z1386⟩,(R u108 Z2487 108),Z3574⟩,⟨⟨(R u7 Z713 7),(R (R Z5525 u93 93) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z6939,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2757,Z3828⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4622,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5732 u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2010 71),(R Z7357 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z297 u102 102),Z5031,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1207 u8 8) u20 20),Z6719,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,(R u108 (R u76 Z2278 76) 108),Z3386⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5366 u102 102),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u76 Z1436 76),(R Z6839 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u121 Z2548 121),Z3644⟩,⟨⟨(R u76 Z797 76),(R Z5566 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1714,Z7050,Z1714,Z1714⟩,Z2825,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4931,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5766 u106 106),Z1077,Z1077⟩,⟨(R Z2052 u8 8),Z7465,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u71 Z361 71),Z5220,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z6747,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u46 Z2351 46) 62),Z3446⟩,⟨⟨Z621,(R Z5423 u93 93),Z621,Z621⟩,⟨Z1558,Z6863,Z1558,Z1558⟩,Z2626,Z3694⟩,⟨⟨(R u65 Z849 65),(R Z5608 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R Z7130 u28 28),Z1773,Z1773⟩,(R u127 Z2862 127),(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4973 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,Z5799,Z1124,Z1124⟩,⟨Z2105,Z7607,Z2105,Z2105⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z398 1),(R Z5265 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z6780,Z1338,Z1338⟩,(R Z2427 u63 63),Z3506⟩,⟨⟨Z679,(R Z5466 u106 106),Z679,Z679⟩,⟨Z1637,Z6895,Z1637,Z1637⟩,Z2665,Z3776⟩,⟨⟨(R u84 Z902 84),(R (R Z5657 u100 100) u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z7191,Z1871,Z1871⟩,Z2920,(R Z4423 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4542 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5713 u102 102) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1977,(R Z7252 u28 28),Z1977,Z1977⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5013 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z6138,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2216 108),(R Z7748 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3355⟩,⟨⟨(R u76 Z480 76),(R (R Z5330 u93 93) u106 106),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1391,Z6818,Z1391,Z1391⟩,(R u108 Z2498 108),Z3594⟩,⟨⟨(R u7 Z720 7),(R (R Z5535 u93 93) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),Z6983,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2766 u125 125),Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4650,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R Z5736 u102 102),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z7404,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z316 7),Z5037,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1217,Z6726,Z1217,Z1217⟩,(R u46 Z2300 46),Z3413⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5370 u102 102),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6845 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2560,Z3651⟩,⟨⟨(R u76 Z802 76),(R Z5573 u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1729,Z7088,Z1729,Z1729⟩,Z2832,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4942 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5771 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2064,Z7513,Z2064,Z2064⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z365 71),(R Z5231 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),Z6751,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 (R u46 Z2360 46) 62),Z3470⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5443 u100 100) u102 102),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u127 Z1586 127),Z6873,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2637 u52 52),Z3713⟩,⟨⟨Z864,(R Z5612 u106 106),Z864,Z864⟩,⟨Z1805,Z7145,Z1805,Z1805⟩,(R u127 Z2869 127),Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,Z5826,Z1128,Z1128⟩,⟨(R u121 Z2126 121),(R Z7645 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩,⟨⟨(R u65 Z422 65),(R Z5270 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,Z6785,Z1355,Z1355⟩,(R u127 Z2433 127),Z3522⟩,⟨⟨Z684,(R Z5470 u106 106),Z684,Z684⟩,⟨Z1643,Z6902,Z1643,Z1643⟩,(R u116 (R u84 Z2699 84) 116),Z3784⟩,⟨⟨(R u84 Z906 84),(R (R Z5661 u100 100) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1908,Z7197,Z1908,Z1908⟩,(R u57 Z2939 57),(R (R Z4470 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4566 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),(R Z5718 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1987 7),Z7265,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z270 u8 8),(R Z5017 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u71 Z1174 71),Z6438,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2222 108),(R Z7754 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3373⟩,⟨⟨(R Z514 u12 12),(R Z5342 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1423 76),(R Z6829 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u57 Z2512 57),Z3615⟩,⟨⟨Z758,(R (R Z5543 u93 93) u106 106),Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z6995 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2771 u125 125),Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4702,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R Z5756 u106 106),Z1053,Z1053⟩,⟨(R u71 Z2023 71),Z7416,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z321 71),Z5048,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z6735,Z1222,Z1222⟩,Z2334,Z3424⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5377 u106 106),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u126 Z1541 126),Z6850,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 Z2589 116),Z3663⟩,⟨⟨Z811,(R (R Z5598 u102 102) u106 106),Z811,Z811⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z7100,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R Z2850 u63 63),Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4956 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R Z5779 u106 106),Z1107,Z1107⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7578 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u71 Z369 71),(R (R Z5247 u100 100) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u93 93),Z6757,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u62 (R u46 Z2367 46) 62),Z3489⟩,⟨⟨Z653,(R Z5456 u102 102),Z653,Z653⟩,⟨Z1606,Z6887,Z1606,Z1606⟩,(R u116 Z2645 116),Z3742⟩,⟨⟨(R Z885 u20 20),Z5617,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1816 u100 100),Z7155,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4226⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4992 u100 100) u106 106),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u7 Z1137 7),Z5835,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2143 46),(R Z7692 u28 28),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3323⟩,⟨⟨(R u65 Z430 65),(R Z5275 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z6790,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u127 Z2441 127),Z3546⟩,⟨⟨Z695,Z5485,Z695,Z695⟩,⟨Z1653,(R Z6907 u28 28),Z1653,Z1653⟩,(R u116 (R u84 Z2710 84) 116),Z3805⟩,⟨⟨(R Z940 u20 20),(R (R Z5666 u100 100) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u102 102),Z7208,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4477 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4592,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5727 u102 102),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1995 7),(R Z7297 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z290,Z5022,Z290,Z290⟩,⟨Z1191,Z6714,Z1191,Z1191⟩,⟨Z2233,Z7816,Z2233,Z2233⟩,Z3380⟩,⟨⟨(R u76 Z522 76),(R Z5357 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1429 84),Z6833,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2541 121),Z3632⟩,⟨⟨(R Z782 u8 8),(R (R Z5548 u93 93) u106 106),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u65 Z1703 65),Z7015,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2809 126),Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4926 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1073 u93 93),(R Z5762 u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2041,(R Z7448 u28 28),Z2041,Z2041⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z328 71),Z5203,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,Z6740,Z1228,Z1228⟩,(R (R Z2344 u110 110) u125 125),Z3430⟩,⟨⟨(R u76 Z593 76),Z5391,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1546 126),Z6856,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2602 116),Z3689⟩,⟨⟨(R u1 Z827 1),(R Z5602 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z7120,Z1765,Z1765⟩,(R u127 Z2856 127),(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4968 u93 93) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,Z5790,Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z7591 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u1 Z389 1),(R Z5260 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6771,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2402,Z3500⟩,⟨⟨(R u46 Z659 46),(R Z5460 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6891 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2651,Z3756⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5653 u100 100) u102 102) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1825,(R Z7178 u28 28),Z1825,Z1825⟩,(R u116 Z2910 116),Z4286⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5004 u102 102),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1145 7),Z5847,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2202,Z7709,Z2202,Z2202⟩,Z3333⟩,⟨⟨Z446,Z5295,Z446,Z446⟩,⟨Z1374,Z6797,Z1374,Z1374⟩,Z2463,Z3564⟩,⟨⟨(R Z703 u110 110),(R (R Z5510 u93 93) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1657,(R Z6922 u28 28),Z1657,Z1657⟩,(R (R Z2740 u54 54) u61 61),Z3824⟩,⟨⟨(R u84 Z948 84),(R (R Z5670 u100 100) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u46 Z1926 46),Z7220,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z2955 121),(R (R Z4514 u102 102) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25195 ok25195)
