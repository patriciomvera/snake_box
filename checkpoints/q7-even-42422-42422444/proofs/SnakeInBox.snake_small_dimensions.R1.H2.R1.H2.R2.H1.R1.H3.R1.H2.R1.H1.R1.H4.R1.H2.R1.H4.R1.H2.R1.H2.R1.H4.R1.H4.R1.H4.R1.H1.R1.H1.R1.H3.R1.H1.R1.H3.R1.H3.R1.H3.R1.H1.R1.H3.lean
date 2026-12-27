import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24183 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053942375476805656) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 123152148201556) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 5033730115) (lf 811091)) (node (node (lf 1400971) (lf 8043645193033766928412) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 6493974564656153624584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 43985633099844) (lf 3277079)) (node (node (lf 1543675923) (lf 864790092555223092) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 7674566191972782178324) (lf 12953460909) (lf 12953460909)) (lf 16577716375) (lf 9060384792)) (node (node (lf 120409073868947) (lf 1144014369366786102) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820228122) (lf 828753601907441700) (lf 34088820228122) (lf 34088820228122)) (lf 123710025179345) (lf 112158239719431))) (node (node (node (lf 1204359) (lf 112157031759896) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 1008926170815397978) (lf 55528357404707) (lf 55528357404707)) (lf 55531042021381) (lf 8523800631)) (node (node (lf 7527046286980775231620) (lf 9371954881531346681884) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 7674728314962298044424) (lf 26941055131661) (lf 26941055131661)) (lf 7449731147) (lf 3260711)) (node (node (lf 29139004465171) (lf 1008905279423381556) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550856883) (lf 972878684514615316) (lf 12550856883) (lf 12550856883)) (lf 1794139) (lf 810733704162213916)) (node (node (lf 88521223397517) (lf 981886981401952314) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211759) (lf 7969849220534656024624) (lf 35738356211759) (lf 35738356211759)) (lf 6778798148) (lf 119854821228551))) (node (node (node (lf 4630814725) (lf 1053965465221333016) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 123153356210272) (lf 56628540137507) (lf 56628540137507)) (lf 1777863) (lf 140204310388927)) (node (node (lf 1302667) (lf 8043618180232095678508) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 8191020978444014092300) (lf 3288719403) (lf 3288719403)) (lf 62128917192721) (lf 3227975)) (node (node (lf 1237015) (lf 837769594302578742) (lf 1237015) (lf 1237015)) (node (lf 101167217803412) (lf 828755799991205910) (lf 101167217803412) (lf 101167217803412)) (lf 1843357) (lf 1008900883859898412)) (node (node (lf 4228112407) (lf 1144019866924777536) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117039) (lf 8191291221909447508030) (lf 140200686117039) (lf 140200686117039)) (lf 131407411765419) (lf 9060679792))) (node (node (node (lf 1368199) (lf 810733701544968220) (lf 1368199) (lf 1368199)) (node (lf 1515687) (lf 5460866824533992112136) (lf 1515687) (lf 1515687)) (lf 129206509478091) (lf 3211529)) (node (node (lf 5435957257) (lf 9371954890327439704108) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 855785093665898508) (lf 16040452267) (lf 16040452267)) (lf 14698569923) (lf 3342687)) (node (node (lf 48930482233353) (lf 1053942375477051446) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322647) (lf 7969732118148251156512) (lf 135802505322647) (lf 135802505322647)) (lf 140202833862863) (lf 100064618512438)) (node (node (lf 53328528777241) (lf 112157031825484) (lf 53328528777241) (lf 53328528777241)) (lf 35738356162593) (lf 140203773485263) (lf 94566053412888)))) (node (node (node (node (lf 155659) (lf 864793387331960856) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1144037459110920276) (lf 2886000675) (lf 2886000675)) (lf 15235326147) (lf 2023651)) (node (node (lf 80999653353768227677749252) (lf 918820091528314908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 828752500516749320) (lf 129204361732267) (lf 129204361732267)) (lf 114912724082885) (lf 3244315)) (node (node (lf 10134659219) (lf 98962758074420) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 828752501322055700) (lf 864788446912544912) (lf 864788446912544912)) (lf 1108007568621060246) (lf 9328951320)) (node (node (lf 8043618171440365453450) (lf 864793388674187322) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 8781505953182282924068) (lf 105015911211163) (lf 105015911211163)) (lf 15101206689) (lf 123154631229524))) (node (node (node (lf 1335435) (lf 119852807913496) (lf 1335435) (lf 1335435)) (node (lf 55528357404677) (lf 119854284439642) (lf 55528357404677) (lf 55528357404677)) (lf 1468216364241534982) (lf 2023607)) (node (node (lf 253963) (lf 1053928082765594652) (lf 253963) (lf 253963)) (node (lf 26391299309580) (lf 5903624713299868942348) (lf 26391299309580) (lf 26391299309580)) (lf 14027448523) (lf 3195179)) (node (node (lf 46730922074117) (lf 9371954894725486215220) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550824083) (lf 6051252714582900473878) (lf 12550824083) (lf 12550824083)) (lf 51683154083866) (lf 85770967498780)) (node (node (lf 88521223348365) (lf 102262098411578) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956063) (lf 936853188446388286) (lf 69823350956063) (lf 69823350956063)) (lf 56631493189671) (lf 123152148201483))) (node (node (node (lf 11074117765) (lf 8053882904) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 1144037459111116896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1777861) (lf 140204243140798)) (node (node (lf 1433735) (lf 864785694508711980) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 828744804203675660) (lf 3154468903) (lf 3154468903)) (lf 123709085573325) (lf 3195211)) (node (node (lf 10256632915856673923078) (lf 864791190724673590) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638307581975) (lf 891813891356016662) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034767) (lf 1144008872681259052)) (node (node (lf 10805829783) (lf 1008911876358930496) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866551) (lf 8191264204709729747014) (lf 140200551866551) (lf 140200551866551)) (lf 129207784521898) (lf 774704900767711256))) (node (node (node (lf 9739988966106397196292) (lf 9371756723147742019612) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450149) (lf 7969624018563054534664) (lf 1450149) (lf 1450149)) (lf 129206509461699) (lf 3326217)) (node (node (lf 9731940489) (lf 1053936878858616876) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 1071957875780075532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48384216547348) (lf 3187075)) (node (node (lf 50031738724379) (lf 981884781036519478) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 7969786161343779700768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114587295) (lf 100064618643510)) (node (node (lf 87046200935750735069642768) (lf 981896877006602316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4362469408) (lf 131407344681134) (lf 98962757812248)))) (node (node (node (node (lf 548883) (lf 1144016568389681176) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 139646433280084) (lf 15235063971) (lf 15235063971)) (lf 14161633475) (lf 1859763)) (node (node (lf 95118293082253) (lf 1053928081825890332) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 855785093397463048) (lf 129205167022243) (lf 129205167022243)) (lf 936861435992506508) (lf 3211553)) (node (node (lf 10403111059) (lf 98964100251700) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 828753600833699860) (lf 3557187619) (lf 3557187619)) (lf 1777753) (lf 9060614168)) (node (node (lf 18143888236557) (lf 864793389882146874) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 972878685722574886) (lf 104466155389082) (lf 104466155389082)) (lf 6913040483) (lf 9328967764))) (node (node (node (lf 1597603) (lf 7516880920) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 119854821326938) (lf 11611185315) (lf 11611185315)) (lf 12027736546106338197510) (lf 991320)) (node (node (lf 647199) (lf 8264952087519248678956) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 6493920523659648335884) (lf 97318390292621) (lf 97318390292621)) (lf 13893198023) (lf 3211569)) (node (node (lf 99516339626131) (lf 1053941276905127988) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 7010483406417541988374) (lf 29140413874196) (lf 29140413874196)) (lf 122610245066955) (lf 85771236081692)) (node (node (lf 1302559) (lf 102262635364410) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 936856486981271620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1925227) (lf 9060679780))) (node (node (node (lf 13221798021) (lf 128650914381848) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 139646433427556) (lf 11879637157) (lf 11879637157)) (lf 972891882010476680) (lf 3195139)) (node (node (lf 1695919) (lf 94566053740588) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 7969669056758351577100) (lf 7449468967) (lf 7449468967)) (lf 15101206673) (lf 3244369)) (node (node (lf 18143619768341) (lf 8265060179407863906358) (lf 18143619768341) (lf 18143619768341)) (node (lf 531458844581576742) (lf 7674728322658879438870) (lf 531458844581576742) (lf 531458844581576742)) (lf 69825498701855) (lf 98965107032116)) (node (node (lf 12819095707) (lf 1144019866924908608) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 69826572574827) (lf 85768618082328))) (node (node (node (lf 1187977) (lf 8043600157037493141532) (lf 1187977) (lf 1187977)) (node (lf 12416589961) (lf 6493920521460625080328) (lf 12416589961) (lf 12416589961)) (lf 8634058124478226456714) (lf 3211535)) (node (node (lf 10805715081) (lf 8264961099116549947444) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 828744804740546580) (lf 62126769446957) (lf 62126769446957)) (lf 14967054535) (lf 85770966892568)) (node (node (lf 85232590957988797898440714) (lf 1008906380142968886) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416639157) (lf 972878685319921696) (lf 12416639157) (lf 12416639157)) (lf 53332690018337) (lf 100064887242806)) (node (node (lf 106113677893777) (lf 1053954471044661324) (lf 106113677893777) (lf 106113677893777)) (lf 106115288670369) (lf 62129856716849) (lf 1144013269854748696)))) (node (node (node (node (lf 1138821) (lf 105561169854488) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 139646433427540) (lf 12013887651) (lf 12013887651)) (lf 46734412128323) (lf 8523817079)) (node (node (lf 112711552966797) (lf 981870487519576092) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 1071957875511640072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6376005711) (lf 3309861)) (node (node (lf 14161240211) (lf 8634058110177997701172) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 855785094202769428) (lf 12282405043) (lf 12282405043)) (lf 66526963769369) (lf 139647037456408)) (node (node (lf 17594132414476) (lf 1008908577555513402) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244535) (lf 1071957877793341482) (lf 35738356244535) (lf 35738356244535)) (lf 15772442819) (lf 9329115220))) (node (node (node (lf 4630585349) (lf 1053962166686400536) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 1144034160576233562) (lf 11611185285) (lf 11611185285)) (lf 1630405) (lf 69826908110910)) (node (node (lf 1187975) (lf 8264961094718503436332) (lf 1187975) (lf 1187975)) (node (lf 96768634470540) (lf 7305577262904345001996) (lf 96768634470540) (lf 96768634470540)) (lf 16040714439) (lf 3277119)) (node (node (lf 98966516703378) (lf 837769591886659638) (lf 98966516703378) (lf 98966516703378)) (node (lf 101716973625493) (lf 8781370837496880168982) (lf 101716973625493) (lf 101716973625493)) (lf 1843419) (lf 819749699509993516)) (node (node (lf 6375612447) (lf 105559962058816) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117051) (lf 7674737351848366751806) (lf 140200686117051) (lf 140200686117051)) (lf 60480320782378) (lf 9329115238))) (node (node (node (lf 319495) (lf 774704903452196892) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 139646433427558) (lf 12416589991) (lf 12416589991)) (lf 58829979639883) (lf 3293443)) (node (node (lf 2214731789) (lf 981879283612598316) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 7010456379322219577356) (lf 12819243183) (lf 12819243183)) (lf 6107586579) (lf 3162463)) (node (node (lf 48930482233367) (lf 981884780365381686) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 828752501724708890) (lf 105015777091751) (lf 105015777091751)) (lf 12913288357382577569822) (lf 98965375615028)) (node (node (lf 14966841503) (lf 105561170247744) (lf 14966841503) (lf 14966841503)) (lf 9371810785588751483038) (lf 69826438324271) (lf 1144000075715018776))) (node (node (node (lf 352267) (lf 7084387479601361141788) (lf 352267) (lf 352267)) (node (lf 828759099600830600) (lf 6493929528659879837704) (lf 828759099600830600) (lf 828759099600830600)) (lf 44535388921925) (lf 3326223)) (node (node (lf 14027071633) (lf 8043618184630142189620) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 6493974571253223391252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14967005383) (lf 98965375057944)) (node (node (lf 120407060603027) (lf 1144014369366769718) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 8191210140623480274976) (lf 1531963) (lf 1531963)) (lf 53332622901280) (lf 102263910498362)) (node (node (lf 1008894837821505680) (lf 119853613269076) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115624206496) (lf 7583957040) (lf 100061195714584))))) (node (node (node (node (node (lf 155653) (lf 100063074762776) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1053965465221333076) (lf 1335331) (lf 1335331)) (lf 5033746499) (lf 811059)) (node (node (lf 1663115) (lf 864776897073512476) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 828750301493461000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 43985633099788) (lf 3293463)) (node (node (lf 1812111379) (lf 918833286875807796) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 7969714097152671875092) (lf 11879686289) (lf 11879686289)) (lf 16577519767) (lf 9328820248)) (node (node (lf 6862900449933387776138) (lf 1053942376416755766) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32438948806682) (lf 828755800930730020) (lf 32438948806682) (lf 32438948806682)) (lf 123710025179297) (lf 112159246712908))) (node (node (node (lf 1335431) (lf 112157702848536) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 1008926171352268890) (lf 55528894275619) (lf 55528894275619)) (lf 13758931139) (lf 7986798647)) (node (node (lf 253969) (lf 85769960849436) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 7674755336560062316552) (lf 24741897609229) (lf 24741897609229)) (lf 6375989319) (lf 3309863)) (node (node (lf 46731190509587) (lf 8634085131775761973300) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388643) (lf 999900282278887444) (lf 12282388643) (lf 12282388643)) (lf 52232909840411) (lf 819740903416971292)) (node (node (lf 10805813403) (lf 1008908579166224442) (lf 10805813403) (lf 10805813403)) (node (lf 35738356211743) (lf 8781505959779352690736) (lf 35738356211743) (lf 35738356211743)) (lf 6778798116) (lf 119854821228555))) (node (node (node (lf 9463472261) (lf 123152819290136) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 1053965466160939104) (lf 56628540203047) (lf 56628540203047)) (lf 14564253833) (lf 140203773386943)) (node (node (lf 1433739) (lf 837764096744439852) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 8781316788803793485836) (lf 3288719399) (lf 3288719399)) (lf 12396644407632502292496) (lf 3260743)) (node (node (lf 30238650343447) (lf 864791189650931766) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 7969786155846221561878) (lf 1499191) (lf 1499191)) (lf 1679517) (lf 94566053412871)) (node (node (lf 6375596055) (lf 981890278594658368) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117023) (lf 8781587032269226901566) (lf 140200686117023) (lf 140200686117023)) (lf 130857656139978) (lf 9329115248))) (node (node (node (lf 1630343) (lf 810733701679185948) (lf 1630343) (lf 1630343)) (node (lf 1368201) (lf 7231754255613330292744) (lf 1368201) (lf 1368201)) (lf 129206375243971) (lf 3227913)) (node (node (lf 3288604689) (lf 94566053871660) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 882806691430170636) (lf 12819226791) (lf 12819226791)) (lf 14698569875) (lf 3285391)) (node (node (lf 396334361072549908) (lf 100063075008566) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 7010591510958326464662) (lf 828753601639006240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140202833862815) (lf 100064886947894)) (node (node (lf 53330676293661) (lf 1053954470104957004) (lf 53330676293661) (lf 53330676293661)) (lf 4362584112) (lf 140203773485231) (lf 837768490630152216)))) (node (node (node (node (lf 286731) (lf 102260219002904) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 8053882964) (lf 11208532131) (lf 11208532131)) (lf 13624729795) (lf 2023635)) (node (node (lf 81000833945388945089052676) (lf 918820093944234012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 7969732104954111623176) (lf 129204227498147) (lf 129204227498147)) (lf 14027432139) (lf 3277083)) (node (node (lf 10403094675) (lf 98962892292148) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 7305649324896429572116) (lf 1466419) (lf 1466419)) (lf 1108004269683425430) (lf 9060532248)) (node (node (lf 8043618172539877081226) (lf 8043645209526441345082) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 882806693175001126) (lf 102816351084699) (lf 102816351084699)) (lf 123709622460577) (lf 9060515924))) (node (node (node (lf 1597579) (lf 6711574552) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 119854821310554) (lf 55528894275589) (lf 55528894275589)) (lf 12027736546106338197510) (lf 8121139288)) (node (node (lf 385035) (lf 85769960947740) (lf 385035) (lf 385035)) (node (lf 24741830492172) (lf 6051198665889813790732) (lf 24741830492172) (lf 24741830492172)) (lf 14027448519) (lf 3244331)) (node (node (lf 46732801155093) (lf 98964100382772) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 6125039690877872898070) (lf 1482805) (lf 1482805)) (lf 51683154018330) (lf 85768752300043)) (node (node (lf 10805813389) (lf 102262635282490) (lf 10805813389) (lf 10805813389)) (node (lf 69823216705591) (lf 972881985465417790) (lf 69823216705591) (lf 69823216705591)) (lf 61029808136231) (lf 123154362990688))) (node (node (node (lf 13221601413) (lf 139646433263640) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8053899364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1613961) (lf 140203706269886)) (node (node (lf 1695879) (lf 918828890037256236) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 7231799293808627335180) (lf 4228243499) (lf 4228243499)) (lf 15101206735) (lf 3244363)) (node (node (lf 10256632915856606773254) (lf 864791190858891318) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 972878684648833046) (lf 65425170161703) (lf 65425170161703)) (lf 69825498701915) (lf 98965106884660)) (node (node (lf 12819112095) (lf 1008911877701107776) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866543) (lf 8191291228506517274698) (lf 140200551866543) (lf 140200551866543)) (lf 1071985919098699946) (lf 837755296490422296))) (node (node (node (lf 1188959098322862084) (lf 6863008536317934354460) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416491657) (lf 5534689829625983565832) (lf 12416491657) (lf 12416491657)) (lf 129207314768067) (lf 3178765)) (node (node (lf 10805715085) (lf 94566053969964) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 5903633724897170210836) (lf 1450033) (lf 1450033)) (lf 46734747664404) (lf 3219847)) (node (node (lf 50031738740763) (lf 981884781170737206) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 855785095008075808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9371954918371161129118) (lf 100064618659894)) (node (node (lf 87046201075363972919787536) (lf 1008918474770874444) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115691389105) (lf 1144045712696787118) (lf 98962892029976)))) (node (node (node (node (lf 548899) (lf 105558753935384) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 128650914381908) (lf 11476983971) (lf 11476983971)) (lf 15235375299) (lf 1728691)) (node (node (lf 112711552868493) (lf 85769960718364) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 882806691161735176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1695823) (lf 3244321)) (node (node (lf 12013723795) (lf 1144013269855010868) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 7453250299084138692628) (lf 3557187603) (lf 3557187603)) (lf 66526963769429) (lf 8053260295)) (node (node (lf 15944730714125) (lf 864793391090106426) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 7674701309857208188966) (lf 102816283967642) (lf 102816283967642)) (lf 7181475939) (lf 8053751815))) (node (node (node (lf 7158066364012550996100) (lf 8053751832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 1144034160576086106) (lf 12148056227) (lf 12148056227)) (lf 1630403) (lf 2089087)) (node (node (lf 647215) (lf 810742498980167724) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 828743704692031500) (lf 97318390243469) (lf 97318390243469)) (lf 14966972619) (lf 3244337)) (node (node (lf 99516339626117) (lf 98964100481076) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557064724) (lf 7231844335302459260950) (lf 3557064724) (lf 3557064724)) (lf 122610245001371) (lf 1144000076588236828)) (node (node (lf 2214846491) (lf 1144016568390189114) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 936859785516154954) (lf 106115691405495) (lf 106115691405495)) (lf 61030076604459) (lf 9329115236))) (node (node (node (lf 1105927) (lf 8053981208) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 128650914381926) (lf 12416508069) (lf 12416508069)) (lf 1663051) (lf 3227907)) (node (node (lf 7600842271574581133446) (lf 1144008871808499756) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 6125012663782550487052) (lf 7449600047) (lf 7449600047)) (lf 1008921229322190992) (lf 3342673)) (node (node (lf 13745439023113) (lf 918834386253217846) (lf 13745439023113) (lf 13745439023113)) (node (lf 531458844581576726) (lf 7674755344256643710998) (lf 531458844581576726) (lf 531458844581576726)) (lf 12913153249393756454942) (lf 98964099989511)) (node (node (lf 14966579355) (lf 105561170165824) (lf 14966579355) (lf 14966579355)) (lf 7084410014100092207262) (lf 69826572574823) (lf 85768752300056))) (node (node (node (lf 1138699) (lf 819740900933943324) (lf 1138699) (lf 1138699)) (node (lf 1515697) (lf 828743704423596040) (lf 1515697) (lf 1515697)) (lf 8634058123378647646346) (lf 3244303)) (node (node (lf 11879456905) (lf 819754095073476660) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 7969669061156398088212) (lf 62126769446929) (lf 62126769446929)) (lf 14967054487) (lf 85771235328024)) (node (node (lf 85232590957989897410068490) (lf 9371954895824997842998) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 1071957877122252832) (lf 12953526455) (lf 12953526455)) (lf 53332689952801) (lf 102263641915450)) (node (node (lf 123708011454621) (lf 112158240014412) (lf 123708011454621) (lf 123708011454621)) (lf 869299194036617376) (lf 7584202832) (lf 837769590141796376)))) (node (node (node (node (lf 1204357) (lf 1144019866924613656) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1008926170010091610) (lf 15235113123) (lf 15235113123)) (lf 55530505150531) (lf 8121147495)) (node (node (lf 6346382602072256233604) (lf 981870488727535644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 7969849198544423469064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7449747535) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 981883682330198068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 882806691967041556) (lf 12550840499) (lf 12550840499)) (lf 1549291054346960920) (lf 774704906874748956)) (node (node (lf 15944663597068) (lf 102262635135034) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244527) (lf 8781505956480817807402) (lf 35738356244527) (lf 35738356244527)) (lf 15772442787) (lf 139647305891924))) (node (node (node (lf 1409392645) (lf 119854821228568) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 1053965465221365856) (lf 12148056197) (lf 12148056197)) (lf 13356277897) (lf 69826907979838)) (node (node (lf 1302673) (lf 819749697026965548) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 7453151215494289850380) (lf 95119165653132) (lf 95119165653132)) (lf 16040845519) (lf 3350935)) (node (node (lf 98966046916740) (lf 8264979114614571089974) (lf 98966046916740) (lf 98966046916740)) (node (lf 101167217918116) (lf 828752501456273430) (lf 101167217918116) (lf 101167217918116)) (lf 1794253) (lf 94567060373548)) (node (node (lf 2080595991) (lf 1053947873035190336) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 7969885257028256448574) (lf 106115691372719) (lf 106115691372719)) (lf 58830449360938) (lf 139647037456486))) (node (node (node (lf 581639) (lf 774704905868115996) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 128650914431082) (lf 11879637129) (lf 11879637129)) (lf 99740291179273090748661770) (lf 3318163)) (node (node (lf 3288473613) (lf 981879284820557868) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 828750301761896460) (lf 16040468655) (lf 16040468655)) (lf 1794259) (lf 3211615)) (node (node (lf 48929945346057) (lf 1008906378532257846) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 7969786158045244817434) (lf 105015777091735) (lf 105015777091735)) (lf 15101321423) (lf 1144013270459334708)) (node (node (lf 1318945) (lf 1144019866925072448) (lf 1318945) (lf 1318945)) (lf 9371810785588483047582) (lf 69826438291535) (lf 810742494416699416))) (node (node (node (lf 614411) (lf 837755298235498524) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 828744803935240200) (lf 1400875) (lf 1400875)) (lf 44535388921869) (lf 3162391)) (node (node (lf 14027202705) (lf 8264979113515059462196) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 828750302298767380) (lf 11879702701) (lf 11879702701)) (lf 14967005335) (lf 100064618266648)) (node (node (lf 120409073885339) (lf 1053942375477198902) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 7969876233336327274528) (lf 34638576050203) (lf 34638576050203)) (lf 53332622835744) (lf 105562176798784)) (node (node (lf 1008911880453079196) (lf 119854284357716) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115221553312) (lf 974947) (lf 981884780365135896))))) (node (node (node (node (node (lf 286725) (lf 100063611633688) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 123152819290196) (lf 2617548835) (lf 2617548835)) (lf 13624713411) (lf 679987)) (node (node (lf 1155085) (lf 864776898415689756) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 7010483398720960593928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 42336164282380) (lf 3326231)) (node (node (lf 5570207763) (lf 918833288083767348) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 6125057704176870785044) (lf 106114751766673) (lf 106114751766673)) (lf 1108007568621060294) (lf 123154362794008)) (node (node (lf 8043492070650799079562) (lf 100063612108854) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 855785095276511268) (lf 105015911276715) (lf 105015911276715)) (lf 123710025113761) (lf 112159515148364))) (node (node (node (lf 1597575) (lf 112158239719448) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 9371954915616207143002) (lf 29140078338053) (lf 29140078338053)) (lf 112163408068740) (lf 2089207)) (node (node (lf 385041) (lf 85769423994908) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 5534689831825006821388) (lf 26941055082509) (lf 26941055082509)) (lf 7449731143) (lf 3326247)) (node (node (lf 29139004497941) (lf 1008905280094470196) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 1071957876316946452) (lf 12282388627) (lf 12282388627)) (lf 50033349713947) (lf 85770967351324)) (node (node (lf 86322065875085) (lf 102262635266106) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 882809992917844030) (lf 69823350956087) (lf 69823350956087)) (lf 55531914428452) (lf 119856096542810))) (node (node (node (lf 10000343173) (lf 123153356161048) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 9371999954911015813216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1630345) (lf 140204243271902)) (node (node (lf 1695883) (lf 9371783753541599313964) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 5682272791614206427148) (lf 4228259887) (lf 4228259887)) (lf 12396716465226540220432) (lf 3293511)) (node (node (lf 84022336846697872777953286) (lf 8043645207327418089526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680295) (lf 855785094336987158) (lf 34638307680295) (lf 34638307680295)) (lf 123159933714588) (lf 94567060668460)) (node (node (lf 6375858207) (lf 981890278728876096) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 8191327250706466537534) (lf 105015911309487) (lf 105015911309487)) (lf 130857656139946) (lf 139646433427463))) (node (node (node (lf 1122313) (lf 8633886960198017777692) (lf 1122313) (lf 1122313)) (node (lf 12416589989) (lf 7453115184498247565320) (lf 12416589989) (lf 12416589989)) (lf 129207314784459) (lf 3260681)) (node (node (lf 5436088337) (lf 94566053888044) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 909828289194442764) (lf 16040452263) (lf 16040452263)) (lf 48933972254741) (lf 3309935)) (node (node (lf 396334361072549896) (lf 100063611879478) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 9076653869361651925158) (lf 7305658338692754096160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114587355) (lf 981884783653765174)) (node (node (lf 53330676293657) (lf 112158239785036) (lf 53330676293657) (lf 53330676293657)) (lf 4362584096) (lf 139654017663182) (lf 98961684070424)))) (node (node (node (node (lf 548875) (lf 1008908577555300376) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 139646433263700) (lf 11476967587) (lf 11476967587)) (lf 14161600707) (lf 2023603)) (node (node (lf 81000834017446539126980612) (lf 85768618541084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 828753600028393480) (lf 129205167038635) (lf 129205167038635)) (lf 13758980293) (lf 3326235)) (node (node (lf 12013707411) (lf 1053941275965423668) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 7453223277486374420500) (lf 3691421747) (lf 3691421747)) (lf 1108007568620961942) (lf 6845300747)) (node (node (lf 1286173) (lf 8265006138411358617658) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 891813892429758502) (lf 104466155454634) (lf 104466155454634)) (lf 1013431976446263456) (lf 9328951380))) (node (node (node (lf 1335443) (lf 6845792280) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 1144034160576069722) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1468229558381068294) (lf 991350)) (node (node (lf 385031) (lf 1144000075715772444) (lf 385031) (lf 385031)) (node (lf 26391299260428) (lf 6124985642184786214924) (lf 26391299260428) (lf 26391299260428)) (lf 14966989007) (lf 3309867)) (node (node (lf 46731190509573) (lf 1144013269855141940) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557179428) (lf 6493974572352735019030) (lf 3557179428) (lf 3557179428)) (lf 50033282596890) (lf 85770967646236)) (node (node (lf 10537312397) (lf 1144016568390041658) (lf 10537312397) (lf 10537312397)) (node (lf 96111964126363120197550110) (lf 1071961177267748926) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 531485236082262086) (lf 123154631426144))) (node (node (node (lf 11074183301) (lf 8053899288) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 128650914381924) (lf 12282290339) (lf 12282290339)) (lf 1777873) (lf 1148553160883421374)) (node (node (lf 1433759) (lf 981879282807242796) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 7453160222693544607756) (lf 7449468971) (lf 7449468971)) (lf 14027432081) (lf 3342667)) (node (node (lf 12282159251) (lf 864791192066850870) (lf 12282159251) (lf 12282159251)) (node (lf 65425170161687) (lf 1071957876451164182) (lf 65425170161687) (lf 65425170161687)) (lf 53332690034719) (lf 98965375320116)) (node (node (lf 14966595743) (lf 9371954901322555981888) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 1957999) (lf 85767544340504))) (node (node (node (lf 1188963496839159814) (lf 7084369465202851627036) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1515685) (lf 5903624711100845686792) (lf 1515685) (lf 1515685)) (lf 8043708269824413548682) (lf 3195149)) (node (node (lf 11879456909) (lf 1144008871808794668) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 6051207677487115059220) (lf 62126769446959) (lf 62126769446959)) (lf 48384216432660) (lf 100064886702087)) (node (node (lf 85231410240267290920763402) (lf 981884782378696758) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 882806692772347936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843297) (lf 100064887095350)) (node (node (lf 106113677910173) (lf 112158239916108) (lf 106113677910173) (lf 106113677910173)) (lf 106115691389089) (lf 139654017433774) (lf 1053941275965161496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981890277923356696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1144042956669141076) (lf 12013854883) (lf 12013854883)) (lf 8338874188302428700867) (lf 135255098540210)) (node (node (lf 95118293049477) (lf 1144000075715477532) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 891813890416492552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5436465227) (lf 3277089)) (node (node (lf 14161207443) (lf 8265123228703135580212) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 828759098391920660) (lf 3959873587) (lf 3959873587)) (lf 53332287332377) (lf 9060679704)) (node (node (lf 18143888187405) (lf 918836586618650682) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 7969849215037097885734) (lf 855786745484361882) (lf 855786745484361882)) (lf 6778806339) (lf 9060679764))) (node (node (node (lf 872488965) (lf 139646433132568) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 1053962167626055770) (lf 99517413499043) (lf 99517413499043)) (lf 1695943) (lf 69826438225983)) (node (node (lf 81605370723245044590002182) (lf 6863008545114027376684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 7010429357724455305228) (lf 792728653582860428) (lf 792728653582860428)) (lf 16040714443) (lf 3309873)) (node (node (lf 810733704834072708) (lf 1144013269855240244) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 7305631311597431685142) (lf 101716973740181) (lf 101716973740181)) (lf 120410684874907) (lf 810742499986800684)) (node (node (lf 2214846487) (lf 918839885153534016) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 1071975470918910040) (lf 106115691405487) (lf 106115691405487)) (lf 60480320979018) (lf 139647037456484))) (node (node (node (lf 73735) (lf 139646433427480) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 1144042956669141094) (lf 11208532105) (lf 11208532105)) (lf 50032947060803) (lf 3252619)) (node (node (lf 1187857) (lf 8265123224305089069100) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 6272586616372495335436) (lf 11879702699) (lf 11879702699)) (lf 1728595) (lf 3211609)) (node (node (lf 48929945346069) (lf 918834386387435574) (lf 48929945346069) (lf 48929945346069)) (node (lf 531458844581478422) (lf 828750302701420570) (lf 531458844581478422) (lf 531458844581478422)) (lf 105785658228184424664121374) (lf 98965107179572)) (node (node (lf 12819095703) (lf 1144019866924924992) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751548590) (lf 62129856897071) (lf 1053928081825431576))) (node (node (node (lf 106507) (lf 819740902141902876) (lf 106507) (lf 106507)) (node (lf 1450121) (lf 7969660047360073564168) (lf 1450121) (lf 1450121)) (lf 8634058124478159274122) (lf 3260687)) (node (node (lf 14026940553) (lf 819754096281436212) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 828747003763834900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14564253847) (lf 94567060045848)) (node (node (lf 102815008792731) (lf 100062404050998) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 7674701306558673305632) (lf 12953526453) (lf 12953526453)) (lf 53332287299617) (lf 102262634921991)) (node (node (lf 123708011454609) (lf 1144026463994839116) (lf 123708011454609) (lf 123708011454609)) (lf 106115624272048) (lf 7584202800) (lf 864791188308672536)))) (node (node (node (node (lf 1335429) (lf 112155823800344) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1008926170144309338) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042021443) (lf 8121147447)) (node (node (lf 7526974222789667537028) (lf 1008892085149630492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 8781505937789120135176) (lf 1417261) (lf 1417261)) (lf 5302214727) (lf 3211559)) (node (node (lf 1220629) (lf 981883682867068980) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 891813891221798932) (lf 12148170915) (lf 12148170915)) (lf 1549304248956297240) (lf 774704907143184412)) (node (node (lf 17594132365324) (lf 1144016568389894202) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356244511) (lf 972878686393663536) (lf 35738356244511) (lf 35738356244511)) (lf 128658095751330) (lf 1008926172627337306))) (node (node (node (lf 2483134469) (lf 123152013983768) (lf 2483134469) (lf 2483134469)) (node (lf 810742502000967812) (lf 123153356193888) (lf 810742502000967812) (lf 810742502000967812)) (lf 14564335815) (lf 69826371108926)) (node (node (lf 1433745) (lf 819749698234925100) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 7674512144379207122956) (lf 96768634421388) (lf 96768634421388)) (lf 1712209) (lf 3162439)) (node (node (lf 810733704834072708) (lf 837769592960401462) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101167217918100) (lf 7969732112650693017622) (lf 101167217918100) (lf 101167217918100)) (lf 1794205) (lf 94567328809004)) (node (node (lf 4228112411) (lf 105560633147456) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372703) (lf 7969903271426765963326) (lf 106115691372703) (lf 106115691372703)) (lf 131407411962059) (lf 139647305891942))) (node (node (node (lf 1122439) (lf 7527082315773431414812) (lf 1122439) (lf 1122439)) (node (lf 1450151) (lf 1144042956669255786) (lf 1450151) (lf 1450151)) (lf 99740291233317385788735498) (lf 3326211)) (node (node (lf 2214731785) (lf 8634085127377715462188) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 7969714092754625363980) (lf 11745452199) (lf 11745452199)) (lf 1728707) (lf 3277151)) (node (node (lf 18143619751945) (lf 100062269702198) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505339063) (lf 999900282681540634) (lf 135802505339063) (lf 135802505339063)) (lf 17114603743) (lf 837769595577647158)) (node (node (lf 53330676293663) (lf 1008918473160163404) (lf 53330676293663) (lf 53330676293663)) (lf 9371806279240076607646) (lf 69826438291503) (lf 94563637493784))) (node (node (node (lf 1155211) (lf 837755300651417628) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 7969669054559328321544) (lf 32438613270563) (lf 32438613270563)) (lf 42336231399437) (lf 3211543)) (node (node (lf 7674638256168252833928) (lf 837768494790950964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 7231844334202947633172) (lf 106114751783085) (lf 106114751783085)) (lf 16577716423) (lf 100064886702104)) (node (node (lf 102815008776339) (lf 100063075156022) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088820293674) (lf 7969903254934091546656) (lf 34088820293674) (lf 34088820293674)) (lf 53332220182560) (lf 105562176946240)) (node (node (lf 8265006124671624773776) (lf 119854821228628) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1597507) (lf 974931) (lf 1008906378532012056))))) (node (node (node (node (node (lf 548869) (lf 1144014369366392856) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 123153356161108) (lf 2885984291) (lf 2885984291)) (lf 14161584323) (lf 64877763379250)) (node (node (lf 42334217805837) (lf 9371810766343270563868) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 7969714090555602108424) (lf 102816082665643) (lf 102816082665643)) (lf 43985633050636) (lf 3195163)) (node (node (lf 1812127763) (lf 1008905279020630068) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 6493992585651732906004) (lf 12953460881) (lf 12953460881)) (lf 999917878626533526) (lf 123154631229464)) (node (node (lf 8043618172539944263818) (lf 1144014369366933558) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 7674701308757696561188) (lf 105015911276699) (lf 105015911276699)) (lf 15101272225) (lf 119856096297044))) (node (node (node (lf 1204363) (lf 1144026463994478616) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 119853613351002) (lf 55528894341157) (lf 55528894341157)) (lf 1630279) (lf 17114783927)) (node (node (lf 647185) (lf 85769960865820) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 5682263784414951669772) (lf 26391299309604) (lf 26391299309604)) (lf 7449862223) (lf 3162411)) (node (node (lf 46731190542357) (lf 1008905280631341108) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 7674755343157132083220) (lf 12550824099) (lf 12550824099)) (lf 51683154083914) (lf 85771235786780)) (node (node (lf 10537361557) (lf 1144016568390025274) (lf 10537361557) (lf 10537361557)) (node (lf 69823350956079) (lf 891817192172601406) (lf 69823350956079) (lf 69823350956079)) (lf 6778552356) (lf 123154362843232))) (node (node (node (lf 10000375941) (lf 1144037459110920216) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 123153356292192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1712325) (lf 140204243271870)) (node (node (lf 1302663) (lf 864785692092792876) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 5903633720499123699724) (lf 7449485359) (lf 7449485359)) (lf 14027448525) (lf 3342663)) (node (node (lf 10256524826167014998022) (lf 8265006136212335362102) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638307680279) (lf 882806692101259286) (lf 34638307680279) (lf 34638307680279)) (lf 1826911) (lf 94567329103916)) (node (node (lf 10805829787) (lf 981890279936835648) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 7674755370644922777670) (lf 105015911309471) (lf 105015911309471)) (lf 130857655943338) (lf 139646433427467))) (node (node (node (lf 9739988966106397196292) (lf 810733702887145500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 7674476113383164837896) (lf 11879620745) (lf 11879620745)) (lf 120410416439491) (lf 3293449)) (node (node (lf 5436219409) (lf 1144008871808647212) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 936849886958714892) (lf 16040583343) (lf 16040583343)) (lf 48384216547396) (lf 3252619)) (node (node (lf 1269787) (lf 1144014369366638646) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 7674638256163890004000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114587343) (lf 1008906381418037302)) (node (node (lf 87045020344130017658339344) (lf 981896876469731404) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738289045536) (lf 139654017663150) (lf 1008905279020367896)))) (node (node (node (node (lf 286739) (lf 102262634922008) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 8053899348) (lf 12013838499) (lf 12013838499)) (lf 15235342531) (lf 1859795)) (node (node (lf 95117487743109) (lf 85768752758812) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167055019) (lf 7969786148149640167432) (lf 129205167055019) (lf 129205167055019)) (lf 13758980237) (lf 3178785)) (node (node (lf 14161191059) (lf 98963563380788) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 7969732111551181389844) (lf 3959857203) (lf 3959857203)) (lf 1108007568218308758) (lf 9328967704)) (node (node (lf 18143888236565) (lf 864793389747929146) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 936849888703545382) (lf 104466155454618) (lf 104466155454618)) (lf 1859683) (lf 6845792267))) (node (node (node (lf 1597587) (lf 128649974677528) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 119854284456026) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1468229558850871302) (lf 8121139288)) (node (node (lf 385055) (lf 810742496564248620) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 6272559594774731063308) (lf 97318390292645) (lf 97318390292645)) (lf 16040730831) (lf 3178801)) (node (node (lf 46732801187861) (lf 98964100399156) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557179412) (lf 828750302432985110) (lf 3557179412) (lf 3557179412)) (lf 14967070875) (lf 85769960259595)) (node (node (lf 720662262378037388) (lf 1053944575440011322) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96114251527134608588390430) (lf 909834889216999492) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 531485236082262054) (lf 1144037459983581280))) (node (node (node (lf 13221666949) (lf 139646433280024) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 8053981284) (lf 819750800901554310) (lf 819750800901554310)) (lf 1777801) (lf 3187075)) (node (node (lf 1695903) (lf 1008900880974118956) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 7674521151578461880332) (lf 4228243495) (lf 4228243495)) (lf 123709085556881) (lf 3178833)) (node (node (lf 819742003734659206) (lf 918834385179476022) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 279253416822489110) (lf 7453367393773962166294) (lf 279253416822489110) (lf 279253416822489110)) (lf 69825498701903) (lf 981883683873701940)) (node (node (lf 10671579287) (lf 105561170149440) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 62129856929895) (lf 1008892084880637976))) (node (node (node (lf 1122437) (lf 819740899725983772) (lf 1122437) (lf 1122437)) (node (lf 1351817) (lf 6051198663690790535176) (lf 1351817) (lf 1351817)) (lf 8634004080183119200394) (lf 3162383)) (node (node (lf 14026940557) (lf 819754093865517108) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605713) (lf 6493929535256949604372) (lf 35737416605713) (lf 35737416605713)) (lf 14564352151) (lf 9060679691)) (node (node (lf 85232590831888008332066826) (lf 8634085132875273601078) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 891813892027105312) (lf 106115288719541) (lf 106115288719541)) (lf 53332690018385) (lf 100064618807350)) (node (node (lf 123708011454623) (lf 112158239932492) (lf 123708011454623) (lf 123708011454623)) (lf 106115691323553) (lf 1144045712696787118) (lf 98964099989528)))) (node (node (node (node (lf 1106053) (lf 105559827677208) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 8053981268) (lf 15235080355) (lf 15235080355)) (lf 1613893) (lf 2023543)) (node (node (lf 112711552835717) (lf 8265123215508996046876) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 972878683709308936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 5436465223) (lf 3195173)) (node (node (lf 12013756563) (lf 981883681659109428) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 7453277320681902964756) (lf 3691405347) (lf 3691405347)) (lf 66526426865689) (lf 9329115160)) (node (node (lf 17594132414484) (lf 981886979388637242) (lf 17594132414484) (lf 17594132414484)) (node (lf 1564735) (lf 8781505954281794551846) (lf 1564735) (lf 1564735)) (lf 7181492323) (lf 8053751819))) (node (node (node (lf 2483101701) (lf 1008926169741606936) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 119854821408858) (lf 12148121765) (lf 12148121765)) (lf 14564253893) (lf 69826908110942)) (node (node (lf 1187979) (lf 819749695819005996) (lf 1187979) (lf 1187979)) (node (lf 96768634470564) (lf 7231790286609372577804) (lf 96768634470564) (lf 96768634470564)) (lf 14966972615) (lf 3244351)) (node (node (lf 85771907383428) (lf 1144013269855305780) (lf 85771907383428) (lf 85771907383428)) (node (lf 99517816152213) (lf 7969714098252183502870) (lf 99517816152213) (lf 99517816152213)) (lf 999919527894007962) (lf 819749699241558060)) (node (node (lf 4228128799) (lf 105559827841088) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 8781532989073698357310) (lf 106115691405471) (lf 106115691405471)) (lf 60480320978986) (lf 9060679782))) (node (node (node (lf 188423) (lf 6641602571436743295004) (lf 188423) (lf 188423)) (node (lf 1368229) (lf 8053981286) (lf 1368229) (lf 1368229)) (lf 58829979623499) (lf 3260675)) (node (node (lf 1140957193) (lf 981879283478380588) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 828747003226963980) (lf 11879702695) (lf 11879702695)) (lf 6107603027) (lf 3342681)) (node (node (lf 18143619768329) (lf 918834387595395126) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 7969714100451206758426) (lf 101717107957911) (lf 101717107957911)) (lf 12913288357932668928030) (lf 98964099989515)) (node (node (lf 14966579351) (lf 1053947873974894656) (lf 14966579351) (lf 14966579351)) (lf 9371810785588751548574) (lf 69826438324327) (lf 85769960259608))) (node (node (node (lf 221195) (lf 9371765730346996776988) (lf 221195) (lf 221195)) (node (lf 1515657) (lf 5903633718300100444168) (lf 1515657) (lf 1515657)) (lf 1679437) (lf 3293455)) (node (node (lf 11879587985) (lf 837768492375031860) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 6125039689778361270292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16577667223) (lf 98965106622488)) (node (node (lf 102814874558611) (lf 100063612010550) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565532897460) (lf 7969849211738563002400) (lf 105565532897460) (lf 105565532897460)) (lf 53332622901328) (lf 102263642062906)) (node (node (lf 864779649745649808) (lf 1008926169741606996) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115624272032) (lf 62129789599792) (lf 918834384642424856)))) (node (node (node (node (lf 1597573) (lf 1008918473160097816) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 8634085152666482901082) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 8523800679)) (node (node (lf 7527046286980976582794) (lf 1008892086491807772) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 7453367386077380771848) (lf 26941055131685) (lf 26941055131685)) (lf 6375989323) (lf 3227943)) (node (node (lf 46730922074131) (lf 1008905279289163828) (lf 46730922074131) (lf 46730922074131)) (node (lf 12148170899) (lf 936849887495585812) (lf 12148170899) (lf 12148170899)) (lf 1843417) (lf 810733703893778460)) (node (node (lf 88521223397525) (lf 981886980193992762) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956091) (lf 1071957878195994672) (lf 69823350956091) (lf 69823350956091)) (lf 55531981545509) (lf 119853613269003))) (node (node (node (lf 4630618117) (lf 123152148201496) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1144037459110953056) (lf 1368103) (lf 1368103)) (lf 1712327) (lf 140204310388959)) (node (node (lf 1695889) (lf 9371765739143089799212) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 7969660049559096819724) (lf 1433647) (lf 1433647)) (lf 62128917192781) (lf 3211591)) (node (node (lf 98966516703364) (lf 837769593094619190) (lf 98966516703364) (lf 98966516703364)) (node (lf 99517749035156) (lf 828753600967917590) (lf 99517749035156) (lf 99517749035156)) (lf 1843405) (lf 981879286095626284)) (node (node (lf 6375596059) (lf 105561170018368) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117047) (lf 7969930293024530235454) (lf 140200686117047) (lf 140200686117047)) (lf 131407411962027) (lf 128652189565034))) (node (node (node (lf 1237127) (lf 8043591149838238384156) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 139646433427568) (lf 12416508041) (lf 12416508041)) (lf 113813212455107) (lf 3178761)) (node (node (lf 3288473609) (lf 1008900882584829996) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 7674638245168773726220) (lf 12819226795) (lf 12819226795)) (lf 1728659) (lf 3318163)) (node (node (lf 48929945329673) (lf 100062403919926) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107859607) (lf 828752502127362080) (lf 101717107859607) (lf 101717107859607)) (lf 15101321375) (lf 918834388870463542)) (node (node (lf 35736342732825) (lf 112156897607756) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 110621361578709332567638062) (lf 1008900880973791256))) (node (node (node (lf 1269899) (lf 9371783744745506291740) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 6125039683181291503624) (lf 58827831877675) (lf 58827831877675)) (lf 44535388872717) (lf 3227927)) (node (node (lf 1204243) (lf 8043645206227906461748) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 7305631310497920057364) (lf 12953460911) (lf 12953460911)) (lf 14966907031) (lf 112159246352408)) (node (node (lf 120409073901723) (lf 100063612026934) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820293658) (lf 7969930276531855818784) (lf 34088820293658) (lf 34088820293658)) (lf 15101321377) (lf 105562445381696)) (node (node (lf 1008911880453079184) (lf 123152013983828) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 4765294659) (lf 974899) (lf 100062403674136))))))
set_option maxRecDepth 524288 in
private def p24183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5be03b816e82e701dc0b9442d80b610b222dc07b08b510a602d84288863016c218442f80b610ba125c0590495052e02b814a828f015c0a3414980ae05220a2c0570289022e03a808a890312fc240428580f20a1222ec07b08b905c603b81708ca71b9c32946df8dd2317235dc6bb0dc11b5e35d86d68da71aec36946dd8dbe1b9234cc6df0d311a5e37186dc8d2b1b8c34a46518dd6194232ec6eb0d2d005632e80148cb3196400a46578cae0052329c653002919463288014995701646554c59820e015c62c4c1181023042606c0811819303e0408c0e98070134601446d810611b2050c07d014111be041846e88e7020c239424f80c2093a14dc08105350a4e0408292852b020414a429781020a5a5eec08117b90a660408298829f017c0a7409d80fa027204dc07d0135027e03e809e830b01fc0c2418380fe060a0c4c07f03112f3e0308bce99ab188c3034cd38392311e02f8c4699a316640194339867204ea1bbc37704da0cfa667c0eb00fa027429f81f8999b017c0e4814e98c70b1407183e105e91aa663186a899970cf411e4583839a160c0fc4c3998be1ada34fc4db0a6d0eb61678059037a0eb461c869f0dce1ada366c6bb0d99022603a80db054a00f40444cc9820205440a24cc7805e1092662c07f03a632ea661c06103920d7c0a74cc18392034a627cc4f0509091e02c82468ceb187c31b40b58cea02d265fc0590692092265ec0fb0956034a65dc0fb10f312b4069486b90d60e9443c4cb985fe034a65bc5f1098932d62c1850a9967100c62a4cb180f21952657c6bd0cbd32b634386be8d271a4c0f5434d88060d32124c249016932ae1648c38995303ec3604ca78d7e1b2637586c88d83020416a80d288e3020c238466f80aa02d433786e90cbe01ac0028c3a8ce702d433786730dd21b9c32f86c100d2001c2144ca3816a19bc33986e90dce197c3608ca3085111d60418474994b018416b80d2993f06f403b8c9e9947001c0354ca186921a8a64fc107193b0d2432a46798cf202d264dc6350ab1326631a83b0992f02d433786e90cbe01aa633c05502ae051a1a6c5b308b90d1e1a683470c0d317633780b4987730ec123406780aa019a1d6c37b07591ace33186b280db01540364067806e019a622c15701ba0b0c35142f987c20be2351c05518ba1b7c3518245001e00146224c5d80aa199c3418c668493317412446b98dc61ae264acc5f0d111ab636f86ac98f3042463f46c78d761b1a338c671016931461bd80b518a205b2140c079050122461cf83e28d27317c34942b380fa03b41598c788fab1f54092812b11211f56417812f0fa9324e26b8c918a2e13a233bc6770169323e187832e991b09441b24c8b83e60fe2644c51917a930ce61983fa990f0c541d5837e986703ac6194c8589ae181a641c4af01a5320625d856a8c9f03a43274c7f80be07541ad814e98fb0c3c1964c4f816a313c35446a78dd21a9a2c0c5810a1531ee373869e8cc71b9c33141e782ae079a32ac0570ca919fe06783dc8cab02d433986550cfe052a336c6eb0cd931e6024809a98ef1a7463ac6eb0d51317662e869e98e707cc1fd4c6b80b231aa34dc1b3032219ae05a808b0cde1ba4335465b81b60a9417b464f80fa010c04d442b8d361a8c327865b0cbe1b142154c718ce602d2215c42b00d531be37386c098db1a8c36f86c498d708241234c69880610c2633c06700060512632c66d18c71bac3584c61810612a40694c5f8dce19fa62ec6e70ce51ad632d86b48857001c2154c3380fa06a4619467b8dd219ea625c0571895316e02b803701ba055c61ac067016a30d432f468b8dc61a2a620cc410d3531660dd814498af1ba434d46878dd61a1a35ec6e90d79315605a86730caa1b042144c53816a31463438c4f8dd619c2626c3ef07b1061e03f81869897041c624c0b50ce6195433f8146988f04240a746818d021b8c3504c45828a019c621c67b18831ba432f4bef81062fba61fc65b0d4530f62c985b498771a8c05a865b0ced30e61048244986f0bd405a86af186b1ba43374c33808e026a618c0bd07b930be30c863887af187c31c418b80fe062a1eac6190c59085e1eb80cd07a9085610a82170c2930b60ed83fa985707842bc4c298c3618aa613c169032d309630c863a98470bac1f14c2186320cf260fc4d70a513076310863a983707941f24c1983c60f9260bc38f07220c9c14a4c158c2a304e016802f0b39304610d82e10529303e16f8292981b0b7414a4c0b8c420e941a84c09871e0e4c040820d05be0a52603c3b9071d301627f84f90235300e19b810d02691436205850c9803020c258840b08e92ffe1ba833a97fb1a6c37486ae97f702ec05f856b0c4a142a5fcc0bf019e07e25fbc6c317eb1b8c3404bf386360cea5f8c1cd0c4a15aa108c0c5019600ca107c20f042218525f7c4b308e92fb625d80d297d7182430785088db31ba436c4201821204da0fdc201017607ea5f4c0cd03f92f9e07b830897cb0b6c2f6450d810612c423645078a1a182c2834be3839a15fc0fc4489810610142444be1839a1614256856a89131224254846c8c5f187428c862e97bf115c2934bdd84260a4a5edc4570b712f6622b852c89a3132c26880d297af18743174bd58c5e17fc1964bd385e217e25e8c31507320df25e7c21305ba093a5e6c2f1054d) (q (ReplayFast.packedGroup 6 0x107c5d8427d84fa2b3c23c8aca84fb11ec23e8b50833312fc2bb412d8ee201ce6e7871d07061bf46e587230ece37443b186ed00fa01cc040807f02d234ac29f875f010e115456a8ac50336066413e812d024633e43734707883e168237ec5410f121c1c28b8bd70ecd0e0e1c1876d0dfa15b46db87268dfb15b43918dbb0ec61bf403e807f0e7e076c0d7853d0e791cfe041807d0afa150c29e875f0eca135c6f484e68e7b047437c876487071ce43b18739031a15b418a878d17ae1cf43c381691b7e321c1cb83830f351cf6041807f1b92136c3cd8db90a6d0e0e38e83150706373c061807d005201fc31286490a8e093c2948ad30c020a8c2d147398a2618c238ec7390e7a37ac39f871c83232bec57a819115651cfe30e873d1aaa1d043a481690e7d37ae30e85411aaa1d026f4c47f08f22b926f3c12b065d1d2618a8c8706fe1d246f2c3971a1d378e2e686469bc30c346eb4ddf861a0cba6ebc125065d374629c876495b3089c63e476d9ba21db43164ad3958a2b4c1a48ad88edb187430d876c8e9b144c6a347278e061d8c31787888e43115c2da46f98a2a36c2379c6f30e421be409787028e43049c092874c8de71bcc390812b0e4d37463bc87711bae1cc43cc8dd1062a376e097832e9baf0dd438b87591bae07cc6ed87ac9bbb115c2dd4ddb8a7a1e643d28dd989ae145409584e89baf01f4013801900fe04ec0d74dd5843e31f26e9c07d01020ae26e8c3750eb1373e0608027029d37362a385289b8f020403e8dc69b9718743164dc9810601fc26d85650a6d1cfe39f85390e81371e18082b89b8b164c2d14dc3846e0aea6e0c3151b7936fe28987271b7b05a41bf479d8a9614a23c3c7870a261e726ddc7630a261d9a6dcc547075630926dbc51317ad36d6288862a9b670bac2fb4db189ae13a26d7c4d709cd1496292858f0c0d36b62eb83d69b5709fc1be42198432086c30a4da98c2a086c1c94ca7893a100c2188ca708b9369e07d84d29b4b12846d1c4030b5610c2217c5ab085d3686237853b08e9367e03d849f0dbd3676102822c9b3715bc2ab4d9983a20e240c14d9781ee36560e580d29b2703dc6c8c1cd01a5363e16a82af1b1b08341494d8b94be23b46c089da9b1310cc0194d7d80be35f26c3c5930b49361666780d300fe0e4a6c1c47b08f22ada6c0c2f107c5347e68f84289aff2afc0ad8aa49afb018c2834d7b897219121aac0f901d62af21a7c34f0bfe0d526bcc29f050135de26b8bde999f020416f80d2820304040838aa68cc319443304c4980ae31220b6c1bb199e1a240b64d7580a200ca6b9c20705460a026b8c0bf017a190c2f54d6f860a024c15c46a985820bd435482809adb0b04103829f050535ae0e8838905be0f4a6b4c5b71acf0e5c13d838c9acb0ecc6b1c321071935862c885a28f3f0c041fd478f846e0cea09fc10b030504e609f801b02711cae2e886388e1b1e3c3cf872b00ee01d438681989abf0b7c1ed470d83c21c326aec30d0659356e18d83929ab30c6c19f4d578c52143a6aac5130c55354e18683a506a5354614683929a9f07cc1fb4d4d8a9614aa6a5c07700f634aa6a4c6190c55351e27485fd0c5535160f2857c9a8717ec2d04d4185e20aa23d4c2e70bd11e3e3c787a89a7f04bc0cd4d3d8c4a19223c7c07700f614e43c74d3b851a171269cc5650c9134de146838c8f3f01dc03d853d0f1f1e3c695879e9a6b0c3c1c14d3386ea2fca698c07b00f234b2697c30107e9120e25f84829a5b164c2dd4d2b89ae14b2694c6250c99349e02c86c518de30fc638800b048d349603d84a10dbd2b7e025809c87630dec1d840d781c2035c06f8ade9a4710c4657806a9a43073407c887897ef015c3748bf70295347e65780689a3b14e429f818500360272021c0430139346e0888ccc9a33073c08881829a2f18943234cd1839e053a5e5c1c1069205125e4c59b19a12f1e5e4849909462f1a5e4cbcb092e2f22206c40f081a185268ac6c70851314603c82cb18a1313e03c82cb06f6313a620c20500ce31041224d1386320cea688c05f03aa034a687c6250aba1922686c1d7029d342e02884249a1317843224d0787d60f4a660c05f1981341606681f69a070c841c94d01876e034a67fc2d903b232ea5f6c1d917d907a609b813f021a0cea045c1e9011619b43484cfd897633ea5f6c2e717d933ee3218cf099f32fd432b4cf7861e0df267ac03900d133ce18a837e99e30b9c2f64cef826208cc0194ce199c20f4a676c20918ae1a9c1228285068633ae1bc83d2996f32dc0364ce98cc601aa673c1cb07da33960ff854103ed338e10b83d30c4a3386173864499bf18943224cdd83aa311a66dc64305ce0f6a665c02d0226332a66cc39707c9335e1bc83df07a5333e62f814688131024203861499930f4c10b82e7197b18942ae8644996f197c33d81468673013419c4c9f8d422fd40a54c9b82ae31620d4c0470352333a1b5c62906c90d8e1b1860d06d531b6636843098d3041c0a54c3b80b230ea124c05904911a6e06c869a98cf039c65b442b80b610aa62dc1b518b5317607084c285f30b1417c434d80f60d32622c4a719351bae1678c9e8dd3127c63446e7836a3322372c06319791b8e0da8c668dc306d4622406b80aa01aa034c05500d105b603b816c848b0164122408d80ea0232141c0790505) (ReplayFast.packedGroup 6 0x14d430a4ee3844e397a770c21306e6390a76fcddf12ad3b7632285cd0b693b6e4698a0d1db3089c6e24ed7844e357276ac2271bf618c42728d869da7107c6968485054638b2768c08705550126024809c9d7b0c3475e4ecf85d60ada766c5930e0d3b2e6ef89709d93107c763c12f1ca13b160b38d3e9d8704bc3a64ec1810a0aea75fc39707c53af610f832c980f18346034ebb810a0af275cce6913053ade1e48eb58c4e1922728ce5109d53ace20584b108dd391672286489d63173461e4eaf86420f1c1c64ead871a07440c24eab812e0ae2754c07700ea34fa71fce3f0a0d3a9e31286149d4b078c0ef883c902f205c4414ea3819e0f6a750c37306c53a7e067814e9d3b00b40c54e9b861a0cc2266c4cd01a53a6626e80329d2f04ac6494e958c420e9431c4e938792189c3264e9182d234d2747c12f191d3a3625a82e11d19392e72585ba9d1b0a6c01884749083145c4204e8b8a263522744c60f0c121412743c5d3185d3a161b381cf0222061272dc3b91cb53a0e6fb862c9d03078c0ce4e7f89ae13aa73ec59119ab0c3466a4e7b825e04ac3ec4e7989ae1cf273bc033065239d626f86149ce7137c0a68d569ce3290c2a58a349cdf14442824e6d860a0af2735c301057939a60978dde964b09cc15e4b2396322c9431a8b229ccf180c1974e65915604bc50b4e638ba60f5a730c1c701a5397e0978332902f078440b4e5d83c6065a72dcd230c9539660f189d89caf08e415e4e5586060af2729c4e91ca3181419745eb85c217aa6cec5130a2a1fba677c5190c61332e11d8cee98a306f46284c4f837a313a606c1091995036625a8c0c8077036401d45ad8c3e16b2674c0e119d1366e24c8d9a97ef070c5fb43b185960ec2633c49b18cd023601e808c8e9317443a44ac5837e2b126cbc0371b3910be252842e82db0b646cb4107820e05b268ec5411a390be607182f8869b12741a64c45838a3112374c05b0dd138960e98e249c3b074c70e4cdb83b2336a668c11119a1393e18d838c982316fc6084bdd85ba2f72726c5ab0855392e300852c9c9301dc03c8d349c8f12ec17080d29c8b18341c64e4386420d92720c2eb07f538fe39f8cd29c7b0ee43234e3b877e2b2a339c6730002003468f4e398dbe00342144e3782ae2db271acc4300d138ce18d838e81df03bc04f4c63853e318a691c4b505c217042f4442b9a4610aa718c4bb03b2190c2b5488d84122232717c62509b615942824e2d883e361a715c393055e3022714ca0f083e27ba074c205059e0912021c0e90085389e1c983dc981b17046d0421384263032712c4b30a6615aa711c11118fd179e2cc84630b85082e105824e8bcb179406885e69c430a3415b4c95992a05ca70fc30d0c0d1c1638285130e292b562d58ad48dff068404e408b8a7e1bfa01dc03b0115387629981848b1706d42c54e1b868635aa2c5c0e3189116162c585849c33070c0a34e178a2218c270ac2f107d116162c28d7c811706540454e1386921b82046c2a50119384633c8e0f8d76154a706c2050489382e13f8bd08b5b174c2d64e0980c6017c30786090a1d381e2e98e05874a0f5a701c6130c1a143a700c5471af937fe36f8c490cbe000c0344dfd841230ea6fdc227066531ae1648c6a95471f04178877c8d6319743584a67954611f45334df982f62d425a4c629169137de2ff832e8f4f1e9c6fac61b0c5937ce30786090a151a6e03b869a96db0b3c6504b47968e055c5b64df18c3218da6f7c2051931312e0dd8c4a9bdb1d143aa82270f6137ae06380b903fe36ea691c013000a348a6ddc05f00ba36ea5b0c65f0d7a10a259ec0670cbe090c36f4a8b967a2a2c0ab8b609bd3187c6e8c5d30c6d36fe54b815914f536ee57d8dbb14e6017c02e8dbd82a229ea6ddc05f15f601745414afb95f6055c0ae8af095f72bec0a98b2e993f327c1254db98ef60e943dd4b6f874a3072392c3b907f11c7e38f872496930c841b64a9580c6017c02e8b49152a055c5b74db780c2017c18c836899f3018402f83bf06c533a633286c30852001c0344cc79886052264cc2c3187510ae215824698d3183c309821c96a30c841c74af587fe10a256ac2d1048d2b4e67486d0959f10142364acb8c4e191a562c52302e526a60e282d3193125f60dd8c68882713742098614914b14cc286488d8592092a430c1c102951f0e30d861d1a1e1f0c4d483c912f91f0e30d87c30a8222923e1cd0f0c3614e451783970bfe36f23dcc1df07c91e6e1b983f68f131e243cd87d1025622323cdc125025e20aa3c4c7e910c2049c48447258de21c0409786f68e3f1e2438f812b0e491e2609381250e951e1e043819c8ee318a430a47678c060cc23b2c5930b411d8e31383bf0c911d7e2d185fb0c591d760e58cce8e931cf430085b48e8316442d0473f8c52141239ec54b0a4d1c9e2e785970b691c8e04c82b88e3b006c66346ed874a0f92373c3f505d617d21c1c07300fa0204180823705690c5611b834080e701cc3bc8dcb0eb904b62a3857a80e704b42a080730eda1d1c398853f00fa01fc3c280870a721e940b48ad6825b01cc09683150f320e0c37386ed0f7e1ee437ec6230b2e181a376c083010217242c786070c461ee2373c4d70a761e9222ac315075636aa1c1c0c5016e134c3b680730f5a1f0c3c287990056006425f87b3084a))) (q (ReplayFast.packedGroup 6 0x14f450d8e97107914ae51d853d1436135c41e85170c5617ec30b852b079220ba26cc1dd020e1ce426c452b97ae0c6c29e896909ae13a408e833f1812059c7a3854312a51366677882a83bb041c50581dd125628f429e8a2b1bb221220eeca3d0636077460b83b902f6393c4248a2b1ed6083419f811d0df107765268a3d139e14f451581dd1c66059c7a383178a8627b20eec39707ca07944244107929e0c5c08384d903ba22c4741812b0fbd077608384d9129e0c5c29e8625106e0774491822710822f520eec5931daa245426b81dd0a5520de26c8107079220dc78a8922906f041c18b894f09b20f2476a852b9b9623c226cc94f062e041c26c87df0a2e18c226cc94f062e14f4083862509b238cc0b38bd90a56287a26cc3c90a7a13644b7884117ad13661e4831b0a86136428b883689b313645eb8950906f20dc769881e929f041c50188cf129e3b64483494f820e0c5c29e894f1c66393c0b3827b0a8627724a7c3c91e91077679381dd1e4920be7198e4f03bb059c13d852903ba16da18bc10705df281c29e85431f15041e0838739020e0bbc29e83171166236c6ec87e0862f0c5c08382ef105e253c76988b79db222da4a7c93111df376442848b78a862412417c53d146a345c2e68351146d0c5e29e810705de0f2418b88b311d2236c45e859309ae387c31188e4862f0f2429e810705de20bc18b8f1712610c5e1e48316905f3c3c48e43179da6150c4828ed712ad0bbe18d82ef0e720c5a409c62b0bf6168a26cc41f1f050c5e18b8e4f04f638cc0b3853d0c4a136451a852b89ae373432444d98c4a378c2664317862e1f8418b853d11b63dfc1a9c54311950d1e2b38644862f0e5c1a783170eca107c1f281e5068d0c5e29e831686a337142fa829f09990d3e4eb83e503ca21421a3c54310490c5e4e385431da626d2083c347020e0d3c18b86310a321f7218bc3171e4a09ec56585cd099a2434417822719110d3e1e48317862e372c4b043179b963be447741078636041c177c3b91f1d041e1a386251f26041c727827b0a7a372c4b089591a5a115c2a1894e83bb151c2e6864c820f22dc1cb81dd020e2f5c28c882e83bb250c1f281e50ff1041e29e831b072e20a431283790c3a18bc698862b020e135430284d9102636a41a9835107c60f940b382c30ae2162c22c852a820f164c30e8607062e34c4317818d0c5637d440983e307ca0bbc0ee85710a52149c083845919320d3a414c95917ae1464414434791a2284c1a38ed912210d1e29e89fd1426189479b83471f270f247c8c37104253cde1dc8bd98c8e393c2e68b2984f613321a3c31b068e135456383971e6e191a563cf91137d0d1e46889bf12ca0c6c509859317b20cfc7c88397106638cc0f2834719a206940cf83e9158e0a945944bd994260c6c604816717b2150c4f24f9187ca07944194f8f9c9e3dac1068bfe9f1b361c27283329f17290c51188df1da627aa7c4cd81142d3e1e79780d284270c841098e429f0b3b5c4ad484b945a212c6ec8a0c9da7115c7694f8389da38b408e821f067d3e0625f857c9eff14547b84f7d8a963d82777c54b0b26174431e8eef0c6d3dee28a812b1ca53de62e884cc9bef37dc31d4da99b523c1a7bbc32d0c06168a266c5930b6d131e26384cc9eeb115c61e4f738256377a7b8c41f1b5d3dbe284850b096e15aa7b6c3971c9d3dae1dc8e4f052a0b8468b48b7916e18bc3ee4f6989ba3a9a7b3c4dd086610527b2c4e9023a3d8e1b8833c9ec314547ab4f5f896611c27aec4dd0c293d6e3ce8167072e38ca7acc2f10bed3d5e0f285789eab174474a4d5f8726357c1c74f538b9e3c6a60bc3b9182d3b762a38edc9ea3081c32986ab05013bce28b8ef29e9f2f5c6a489729e9b07941f44f4b8c4a3cd27a4cdcb12b53cb61d98f2c9e8f135c5ec49dd93ba27dc5018f4588ae392a3cec4d70f39257e30e861b12bd3d0e28c88349e83288c26b8a069e7f3a7c1c64f3d8c32187430d8980978b165c2e785b697830e3c1c880811d3d2de603f808107212dd65ba8bc10aea2de25bac5710ade2dd25bbcb77177e15cc5e24e9f864e0ca40194c1787220e3c040860d182d300660084711d3e143a603cc071e693cee1dc83f695472a8c3a24c178772305c1c88f3985c2191a79bc38d1822185279ac3b90c9116ee22b85ba9e67115c3a44d698b2e175c6b483d69e6312fc2f94eef8bfa0e5c2db852904f63bba797c1f107f13cb63148e429e07174c2f945bb8a96353439e81670c0217f42dd863b04f63c0a795c5d10b6a17ec31c4ee1876635943148ee09e53059c793c32107920e3a792c32107920e32791c39716a13c862e985f49d7f3afc6944f1f897e17e278ec5cd0be93c6e17885f49dd70a941994e5b9cb63baa77fc5111dfd3c660cf81849e2f3b5c4c14f15844e35744b74f138a9618ea788c1e1032d3c3e46d8f0d9dae25b2785c96d138e0e9451c4f098a962dba109c21307193c1e1c9838f05be0a52782c27b0b753c0e1cb83909e0318441c64eff9bee18aa77ec321078a0e3277dc3a507c53be64ae8ed9116d3bde1ed838c9deb164c70f88b89de704ac6a344e7883e139a778c41f09d53bbe0b383909ddb00b414a47f1824e1fc2775c3b91c893ba66ef897691e7186c4794ee787d23b9c1564c23872e308a773c19506653b9610f83328a6b) (q (ReplayFast.packedGroup 6 0x2bd62518af490f303d402e81d910f1392e04082dd01a537ce24e8297880610a210dc2970526086c2e14aef8386052a2f5c5c10bd505760ae815715dd378e25f857a97232e441a48baa9b9b037c0354dbd8cca01a26d4c53d0ad5004625282050021354e22985c29a67089c6b04d1f861e0dfa680c5110cd51eae28985788f4f1e9c3d54ced8c4a018c02f84db19d933a63148ce899db15942874ce986e236da64cc6110c120da2330c66100d532262668c85843e320e13d82b698db34ec1468f00876306f41d84a098a8e282206dc5c11d19023606d808c967b016459e4c4f859233b2008c5ab18da2b52001c15719d22fd437180110006347a600ceeb07d10bf618282fd01a52f6618f833c96ff11e45bf4bd581f2320a5e3c64705c207741c8811703090f9e17883e6973b135c5adc12709d12d5e16d8d92966f0f0c1e080d2964307d41fc4a9796422a5c0a98b4a925b02447364907920e24b258cc60b0c1a046a581c15d02a229e2126c24d04391fce1cf87f292df25bc4ed4afb89ba1052579c6291eb92b1e0e58d5e854f09fc1534a8795f62a0c6de8a7294fb0a7c1f14a7580fe02041c94a459d3a0a4a50dc083143528ee2b58e25145b07641c748b5874a0e7c45a4a25873e0dfa50fc31b0679286e2028032941b28345818a7502ae2bca50ac513101528365068a7d02ba2cda506c15102a62a1a504c49f178d25464a888b29407104423648dd8c76307446e45058c2218246f9833d0a0a075c098814e93bb0b9c2f749b796b60f845ab494f929e23b24b9c6211aa525be4d98399130d23c61cf83e486d70c641b5477186321dc245bc8b711e125761878daa92b30da408a861492a702f405d83d892a323f413f8930929f297413f89b2925b18a473a4929826200ca48fc31d063e00ca483c323120d13be27b84ef0c29245605e80bf0bdd241e192803291e3264c1d5894c91df18a426f83250c292386289893891bb187c4bf48d597562e741f08b7090230e6440848d395222c640ae8b6a8ce7016c33948b993120eac4a148b7874a0e7c4a048b1938e152c4e5410d821a043c30a484b8412313a420c39f1cc520de1da8d00905f024418282b89053089c3af47c78a8200fa3e2c50b1a1a14123cec0bd01760f6a39cc8e5044e24ba335cf3d0c5518be16c83da8bb3121419d45bb8792343a2a8c3b91a1d153e7588cbc8a5723ac1138932899f095c1b444c9874a36021a9c3cd02ea0e3a18bc5cf06a107761e58f390719041e26784c901a500fe083803f147a07741ea8a3e85df165c2db403f85de3b840ee803f020e0f5450685130a9d0bbe01f810703ba0c5c190853d05dd0c5e0ee803f020e14f418b83531a92212c496431785de0c5c1a9c5130a3220aa18bcd49141a0c5c51642ef85de14ac30e862b0a260d4c506454f97ae35244bc452b92ba3a2c4bc42ef936e3a2c4e8410785de041c18d852b124623741908f148a5715442a7803f05de041c190853d0a56233c45c88d50c3a135c77a452b8a563e122a8c03f0b260bbc083832106360c2c47889070c3a14f464289148a9f00fc0ee82ef020e0c847a7445b8d9a116a2a6cf5f1801041e1778107007e07741ea8a448a57089c7c6410785de041c01f81dd07aa282476a88e0820f00fc1ea8107007e0bbc0ee8a090a2e211a083c107007e0bbc0ee8a091252135c5eb8f6512e5041e17781070a7a2892177c03f07aa0bba26cc3c90c4e084a242c233047600ca1a9c3a50c323c4c41442ef85de1ce401f42ef85de00fc0ee8a1506a63b6c4894353908220d43178966869f087c5ff42ef807e077439c82ee862f135c7b242ef9382234c1778913044e3d0c5ea42ef85de259c314883503ca0f941cb8f9085df18bc41a403f807e28f40ee8a51149a14f451585bb062d00fe01f82ee85570214242403f83ba14f401f88ed11d2236c2dd8352807f136401f853d055624c44778a348557077426c803f0a7a0aac45b85bb1c5a089c48e42ab9db224da01fc2ef007e210426c803f055607741a7852b146a260c2a58f5b183914ae0ee84d9007e0aac1a7831b0a5634cc60481670f3914ae26c803f055634cc10f8e2d0a8627a21a7ca3910aa3dfc2a189f485570c6c295403f89b2077401f831b05560d3c2a689d7146a3df4428454d863635a4518879d02ce30241b88bf2869f28e448f8f6285570c6c0bd8e3318122fcc1ae84db1b5100fe0ee853d007e23b446d88c91e1222f201fc1dd09b214f401f898312da3b4c2a18956807f00fc52e89d7074a0d3a01fc53d031a22c47198e4f02ce09ec2a686210cd60e94696863b105e1e7403d85510a9e087c3d08e9505560a9c6c38e2d0bb200fa335c79d138d153618d818d0f8a1f1c4ed8a391da6392c22c8c1f0a9a20dc1d0891f067e087c15582a71b0e00fe06d803f0cd5247e08e86f910a922c629e8397106f20bc10f8dc4905f0c6c19f811d105e188441b83e50c7607942a5883a906f206437c89c6905f215460d89da89b3234426c882f12223b5c7708964905f136450381dd143220bc4fe883712ca21061d9836f0c52084a41bca13106e059c2a189e508ae353241bc54b1c660e5c60e482f86361364295c17b18122ffa26cc1dd1432281c26c891111a23b6450944d9942613644fe8eef142d13660bd8e33072e2b1a0eec10709b207744ff852b123e) (ReplayFast.packedGroup 6 0x16ac7df4fc3894e3f0456081d71afd3f0625284a7157213c45604fbf89ea2ae27dec0df1561326e64d8aa69f77019c5554fb984b22aca7dbc0e1192d3ed601b8f9e9f670b141698ab1158603ec2578ca4993f2ac45fec27315650bde1bd81728497070402b834905ee31c432a8c7b001e092a17bc0090016327a073c5f101ce0afc17182df155a2abc5418aab18d62ff417b4fb1857e0b5c16c8aad156a08241a4824b0d0225f27d7cfa703d53eb607d8abd092e12644e88ab89f57125c24c8ab9042a2b027d4c3eb19b53e9e0ab8cd7829e2a92140c2c1053e1acc66b82809f4b00b41718e8d049d3e8e06a8abd06aa03d421e8aa914c22afc7d0c16100d9341e6838ab29f3f2acc1298aaa9f3b13c455f4f9b8b620a6a135c26b155503ce02e80f301a532a616182c9156232a45574d75881235d27cccab306be2a9268dc2050586125c02d80e7097612d45608abb00f6346c55481b91965346e03d849700b637cc3628c6f187e31c412281c3037e0d0c5528d1b154d3e5e14f8aae81e303c41aa8a61006e3e5243cc4a310f22b027cac0e100d53e4e5588f9184e22aca17bc29f05ed3e361af8ab29d1b0d645594dfd80f237f265acaaf1ad62a9a541caeb150532862d584a518de31ec633c431168f004c56a4aeb81ce0b445d34879893a125c55d8abd010621e2541ca6104d709ac55949ff954a274627f8ac0934f388c5594991954a35fc650498f8a8638724c6c171156526061298ab292f32ac416380e7174e25be55686dd84c22aca2efc2e70c863e344ee4171836225e45548ccd005e03fc089811112de2a9c55881bf037a2b0455a8c0507da339c55c8cdb017a02fc1aa879d15860f4c2f886330aba15941bc81fb031a150c2368abb1be61afc3628c6f0d0e1b7436881710bbe115c633497983663344553496f99a22a9c0d981bd15522ad407b8ce692932b5455c494784ee2aca49ec5ab07fe129421847cf996a143a3e6c7cd0f9e144c3eb48c58676308402681368327145c28c89fe8323064c0c848bf932226b41cc8980916b25e44e88399134d22be45789490756263a457c3a5073e24f227ec991074a0e7c49f44f9916a22fc1cc88c4842b13e427e8214903722bc4ce88110a2a145c52448118fe6204440d47f38fe6201a470cb711506056c59748b7916e25ba457c8b7115e0e7c49d83a511c122be45c8513128e0eac4c6485982b6057c0b08aea83cf03740f34857937e221409789008fbf1f7c74648358fe220d23eec5030c291f6e31485088f931f243ed88590256215a3edc125024e22ba3e4c7dd0f9204bc3ed4a93968e2a4a593cf91164e11f455e4f9188fe11e455d4f8f948614545094e7b86f60a12569c0e115a639ea74ece29149539ee23c8e9c90d305fc7194863872607441c647d38fa6223c09588628fe71fcc3fa47f19cf61fc44344f8d8c2216fc713493b873e0e9449d49c1822e060a4cec967133a0e644e045978b2e1c826e1c1e3184d1eb6043827f1a811e460ef81968f1b01f40408dc28e1f1c3c28b87908e131c2428b878c8edb030c06083dd1ab51be61f6876c835f1eb438b80c1016e01f403f81ff035e047437c87989f170efc6874383995a0e0a7c3c5ed0b8d3e165b5815716893e0e0f183e89a07020403f8d029ab71db46ad4f7d87720c040394f6b8186030403983d29ecb020c04085c89ab72de469780728edb020403f837307221db2656c08100fe356a374c6e9195a2b12158c2b105b20e4c0e880d29ec70a347108f5f857603b404e4f5d846e0ada7adc56519bd3d3e1898121065d3d2642284bf10493d0e488841f12093ce61f68cda9e6f0bf47c34f1784ba0fd278ac013048d3c3e12782789e13227c0978a069df3280428c882c9deb1fbc1138848907f144c28b883e9ddf224c09588669087144c28b88429dd7017c031850a9dc32134095892e980f07340e38c069dab3b5467b4edb87322f4476ac3e304f63b3a50dc2eb14353b4e08680329d630efc6974e4d87720fd2483c90700652d5e25d8b569b7f18942b48648945b074c51646b186220cba17ac0df0582081c01b829f05ea1ac41164b6781c203745b34c3b80aa037c16080b48d671acc0334ad78ba216da29ac535072516561468391071a184408b8e1d0b91064e61d819315ad08be1528013000e1a74336865d011a08bc2ca841b0b41349e1b88d1297ab02041708bd49877065456b49d59cc621524c8c9d513220eac4a54ba7894a39325aac5e50bd212ec3244b4385c20a6a56dcb370c912b5e56d818f15ad064e0c98b548e8f1ecc3a382270eb12a3e6df816102ae2d2a53cca7902c2055c5a14a7994f205645474b8d84320a4a5bbc52103092c0e10c8c0e8d671acc17a4a71810e1f820aec15d160629c2354c207053e1aa20a2c1b502891a4e0da8b75028b1a4c0a24b7582a22aca4e6cb8d06922e9a450cb7516ed00366938431001a211e0098c3a8fb31f644e6881b03c2221a3ecc7d91142077c42347d983ca078c3ec46c1906e393c36083f49d3b12542624e97896611b2467c6130c1a14223efc8cf0fbe144c3ee4e8d91a2237c28a87e0919f146428b88ce9d170c047104225844a31f273ac36f184132261b78d12986f039c24c8c369437164c64485a280a3014450d4e6d851e0a1c01f46578802010432b4c4d8396313264bc055192d)))) (q (q (ReplayFast.packedGroup 6 0xe2455340ab958a2aea052c2bf155a0b4456180a50bd22ab41648aaf059e2ad40558389005e009c010801b1d3e0b44561802d0b7e0abc56084df1cee140408d42af955a0b2455782d11586170455d82cf156a02ac1c48aa706f20b0c5588027014a00840b68aa908862af405980af01fe15cc2918ac51c1e1a32055caad05862ac40728027057e02941678ab50042034c1648aaf05a22b0c016829b181e16fc18288ef07a502960108aad08862af41648aaf05862ac41678ab505a22b0c05282bf01fe00b407284bb15820abc05583dd189a0f6414d8343064a2aa41ef83eb0b7e15cc4ac83610d262a92055c2d1158612d455d84b91572100c25d8ac100420b2455782c315620b3c55a80b3015a02ac07f802f0036009c1bc8e9f07122a9c2918ac50d121a34366845d0b6238ac55582050ca600dc34842af85a22b0c25a8abb09722ae420184bb15820b2455782c315620b3c55a80ad01560afc07f802d0bc20a5414d82af06f20e245558aa7040a2b143448653006e3f1a221c2d1158603942578ca881b30afc24c80e51c460d6c63f8aa701fe044c26f84f509ee2ae430a80d91576148c6f986bf0d861a1c34b8ac50ab20de431983dc81b331fc01780d9156210ac56182d104b22ab2215c4b5058f16f46d040d9858e0b0456180d9155d0ebe02a8499085e039455f8d7f02c2269c5598aa9154e0d6c1f68c7f00ee00bc07f8ce7017a03dc3ce83d3156218cc1bc8d9b0db61a5c34380b518762b141638aaf1576036456141eb8ade126421786d30d76130c23b850d0a4207ac2a942d394c215bc24c842f08722adc67a81eb0cbe19a436c86d30aa6317429084770a1907ae0e181bf038a2a9455389a71569073602a856f093210bc36f86cf18ba073423b850d0a4238420ebc49b094a128455e8ab91576020c37240658c662aa40da834301aa02dc55880e500ca055c07e8ab306b22ad47d983e1075e1adc33182531f75073e24d82d318e1073621784bd15762c9c24a84c2828b30fc44640e58d1e2af421781cf09322b040728e3714c103963478abd039e126456080e515723e7436e8aad0d1e2af40e784991582076455a81d7154a0d240e68aa903a60404217857502b2310c0a241cf8d1e2af421786dd155a06c421586af155219bc53081cf03d62ad40ea81d103b22a940808ac10ae62b3c2218abf1892051c16886850dae1aec28e8c2f1b35110e3378a6101ca110c55c4acf81ca2ae40ac8443157d07ae3478abd085e10ac3378a61039e1abc55480e515721b74556805903620b3c05a8695159e2a940eb8ac10ae6310c0f584f51795310e1f08f9297973f0c55f4acf8dba2ab43478abd085e073c0d882cf197d073e3478abd085e1b74556807701562a9c0e781d1154a092c55a466f8d5e2aa43478abd085e1b74556866f00ee00040048aa7039e07445528ab502ae38d45e5466f8d5e2aa43478abd085e10ac36e8aad036238dc3378ac1059e0b0c2b98ab51f9a01b4332869507c607aa357c68f157a10bc21586dd155a06c44a381c7039629845538ab500ee0b3c337442f81c23f1a215cfc708561b7455682cf04862ad47e68c43193510ae0728ab9085610bc2aac439156d10be01c8fca885703942208ab881cb1b7455686af154a075455a82cf0d1e2af40e48aa901ca10bc5308497085616ac561868f157a1abc55281c91552039424b81cf154e01dc0d886dd155a01640ea8ab5059e1b7c36781d7158215cc2178a61098611dc05a8697019e03342f686330aaa14842918abb192e2b3c01c8ab6885f1a3c55e84970d5e2a940e78aa700ee06c436e8aad00b2072455480e503aa2ad416780b50d2e31c463781d71582033c066844f157e366c21786330bda2b0a62cc27716e91abe3478abd0d5e2aa424b80e500063f1a357c68f157a125c36e8aad128e071c0e58a61154e2ad407086ea8d233e44530468f9f8e1a3c55a81d915823f340ea8aa503a204040e58aa901ba111c55b80391c6a3862347cc9f0d5e316455281c9155203740eb8ac103620f8434781eb0ae2113455f468f98b22a940e48aa901ba073c553807703ae2b0436e8aad059e01640d886910d1e31d436f8fc109462b0c73d8ab88d5f316455281c9155203740e78aa700ee075c56086dd155a0b3c25e805903623c547de8ab309ea2ae425186df0d5e09cc55882f98be60be262ccc59089a3ef262cc6dd155a0d241678fd118b22aa406e8e1318823f3a7e8c683187e1b74556834903622db407480df1f9f2aac1348ab09887310c0364fcd83960754554815715493f2e7de86dd155a01640d88c3500ee2a9c0e781d11f95086610c829a9c6f1b7455681b103ae07640e68aa51c6e2ad27e0c0a701661b7455681b1094e3f0456081d703b23f2e4c88ab49c6f38dc5544e7b814e02cc36e8aad0362033c24f8abb081610f44c881cf154e368406c85b1155e082473d4fc981be3f1a62cc1c9038e2a9462c8aa69937072c0ea81d11552326c5524e8d9d1a2ad27e3c94714c13f0e0e48fc315513f1634b86c29f872acc0b0827714c13c5678a8fbd957e35fc0b081c915513c567e18f15155207240e381cb154a2a9c55a86dd15662ab41398fbd0dd53c565598f151f7f09845564f159f86055c55284f5157203740d8805503aa2ad416981cf154e01dc6388c7b18de3efc78a84309f7f) (q (ReplayFast.packedGroup 6 0x13c42228a611afe0d8405881b5038206ec5548ab5154e05b45588439156e33d433486d30856131423b88a5164d10ae2f88cfd15850ec601c842f15a6131455d847711490d861358ac109e202d42228a611afe10bc55280ff196d09ae21780b5154a070c24c826b088a2982135c0b5154a029407f8361028e09ac6244361816a0d821d7c0b5154a029407f8493096e12c42558ac115762af40e1807b085e31241b0c94714c211046bf434b9f9201b217bc2f700d50d166e682f7800a0912163c681111909ae5fa80011b7907367dc8aac837b093c1a1897c82e31a2463d8209022b0d2412240b5814a03fc0178111022604545538077016a05c40de8ac305b60b9c17082e515622ad45578aad1f920dec02c81cd157213fc560842b15762b1424f8c52839b02d40de8ac305ca2ab40e682e1155e02f416d8ab105ce2ad46558ab306860444553837b1f92044c1ca80e504da2aac15a829f0d5213e41ef83e11a1e07fc55441cd816a06f456182e5155a01640888aa705ce2ad41708aaf06f6082416d8ab11f9205c40688077014a03fc017869d18f631d43438c71050a05cc24e85b1039906f6135869d016a06f455882d7155a0b545578209129202d40de8ab105ae2ab402c817102222a9c03b80a504d6110c338842f055f10fc55e426b82222a9c05a81bd15620b6455a82d5155e0dec16b8aad041205c406880a501fe00bc63a8687050a05cc2d885b3039b148423a8aba837b0abc55c81bd155a251c530805502222a9c05a82e3156a0b74557837b1f9205c405e8077014a03fc072844318e2314427a8663031a2afc03681cd02c20f7c13542af837a2ab44a38a6100aa044455380b505c62ad416e8aaf06f63f2405e80ff01ca1294628818d039a0f7c1f0826b83ee2aa20e6cfc90d523e7a0decfc902e204445538077037a2b0425381cd14c209ac2228ab884d73f242d58def04d507360b8805902222a9c03b80a518e231bc33b8c3f039a2ae42d58c66839b05c40888aa700ee029464b80390aa906f62218fc902e201640888aa700ee029463884ff19422ae20b8c0b5017a044455380a50042009c05181bf037a2b0455a8bed128e0b8c5618a61155a13fc5d38ab8816b044455380b5157205c40df89d082e302d455c8111154e01dc08980a509ea301421c843f088a2afc5608ab7157a073453040b5816a2b0c013802101ca05c406982af155a029406a82bf928e2e9c53040b5816a05c42f640b5804e0084072817101a6035417b8ab5055e2ab402c8111154e01dc08a8113014a00bc31986410c86185456081bf058e2aec24f8523016a1a5c2ac4171855e2ab415f8171155e124c17b8ab500b204445538077014a0d2c55c84b7096212e45608abb158606fc2918d250b6619e432f86cd06890d2e1578aad057e05c4557849300b204445538077014a0d2c56184bb096a2b0455d81bf19650d2e104849302222a9c0528ad50b561a946fe86c7037e0d84560840309662aea15fc94714c2037c64f417189260bdc55a80a5057e2acc1ad8170857f124c1578aad00b204445538077014a02d433b8c710cf21a2c61f8c6f0d9a0afc561834b09622ae42d58b4706c3124c218434b82222a9c03b80a509260abc5568059016a1a2c33c86cd057e2b0c6388c6f05ee2ad407f802d15760d8414d8379158a0d2a1b0cabb1586124c03b80a500b219e43668c710cc631bc2d883450a460d2e56084b71b462ae21a2c49308ba100c2008ab9156e12dc2558ac1157a10ec21b8a61075e01b215fc49301fe00b425c84bb096a2ae45608abb0a462b1420182be85ef0abc556805902222a9c03b8113014a03fc0168397037a128428e85750d160bdc24984b9097612d433c8ab915822aec3668523158a100c1bd855308b90bde2ba868b094214740888aa7037a0e5c1578aad022a044c07f802f005a18d4281834515761a141b08bef155e148417b4345805e1284281851d02222a9c0de82af155a044c08a86350aea1ae4345839701fe00b428083610bde2abc319863f06f60ec430a817306960d14292450180b216c428086150b7e19ba281c4a10a3a04445538077014a06f41578aad00b200bc08981150c6a19e436685750d160e5c07f802d15821a3455d8523158a0dec55783610b7e16c430a845d0806140c55c468d954e3684342c0590b621704337c84b155d18d631a8ac10946127c55c8abb085710ac3ee463589fe18d22bac4a10a3a044455381bd055e2ab402c8077014a008401380e50cca02d424980d30aea2b04337849709fe2ae2337c113022a12843328111154e06f403b80a5055e2ab402c851d016a009c01080e50926034c2ba8ac11f4618d655c849d157617a42f685bd0c7e18522bac49909463e8c55c451d8042009c07280d5085e034c2578abc8943044455382af155a008401380e51586128406a842f01a62af425584ad09522ae45608abb0a4614722a9c5b106c22aba28ecda51f8a3112250cac302222a9c0de82af155a016403b80a5088602d4638869718de128455c85ab108e10c2250c111154e06f4010802701ca13fc27a8ac1157e18d46228d9b0a42148c55e8abb098e1432221c1130222129c2528ac1180a2ae21b0c38f05350abe7c682ae864b09744bc42bf88ba0de47cd42af805a093a052c2bf005a029412780a51f722ac41628e8c8237) (ReplayFast.packedGroup 6 0x2b0405180e7158605c425d80d300062af41aa8cc501ea2aa45588a6102ae162a001c0a301ba2b040738ac302e203cc0b68ab9016a2a9405280ff00ae2aa40da80031892316453040578146039c561817101ba2b040798173155a05b455c80b5154a015c0528021004e251c5ab8a611562328c0a286c50d8e30fc3348345028601b20a2c16d1572039c56180dd158212ec0558aa7005e37cc2148abb07fe14cc236848d156d039e05180dd158205b455c8173155a03cc05282be814705cc556816d157202d455280a502f2028c1248ac30b56092c55a82d905be2ac455780e718d62af435286c71b4a24f455d8489156d028e0688173155a0374560816d157202d455280ff014610bc7e48abd156209ac16d82d502962b0c55786830b560512124c173155a02d455280a501fe0b9c1708ab5155e07041a48cb082f305cc55680dd158202ac55380b5154a029407f8533157601ec0bc824915860b9c55a81c1193909260bc80ab154e03745608533157614840b98aad02da2ae405a8aa5014a16ac1258ca7156a16cc16f8aae82f3034406e8ac1016a2a9407f80a3085e3f2455e8ab104d60b6c16a814b15862abc33e86c9049105ce0b982dd155e01e405282d715623f2405a8aa500ae0b8c55a81c118e2317c07f8179155231243718b7504be2982124c0ab154e05b455c85210a660d3455d4179928e29840b982d715623f2405a8aa505c62ad40e082dd155e01e41728ac3017a037456080ab154e05b455c80a501fe31246bf858312f205e455e8d1717c105ce06e8ac1016a2a9405280ff005a03cc0b98ac302e2093c1a1865503823e9455a417382e6098c530816d064a2ae20b9c0dd158203cc05a8aa50042009c0728abd1a4212b455480d3036a03d4530815702da2ae4052867281e7008401380e501aa10bc06984ad157903764b78271155203cc558816d1572092456185ab016a2a940528ab3052e03740b9429783860032138c0f3156205b455c8249158616ac14d80b5154a039414b827108620d0c1a48d0715690a6e05a8aa501fe0b5416c8aaf156a0d241638aee852f092456180f3156202ac55380b5154a03fc1bc8177052e0b6455a8349135230e4577429781e62ac407b816d1572092456185ab016a2a94072827108620d2455a8ab307d607da138c16d1572092456185ab016a2a940e180a5001909260798ab1016a2a940e180ab154e029407f80e505b614740b8865504920d0c1a48aa9156a0fbc07b83d302ee07da0b8c0ab154e00bc016807900f62abc0b88aba849303cc55882db0a3a02d455281c3014a03fc624815716ea05ce1388a6081e73f1c7e480b5154a070c0b68ab901562a9c052802f005a00342d58ac301e601e403d8aaf15760b840b8c4b50b820a6c0c0847481e702d455280a503862acc0558aa7022e03fc624865502ae0d0c1a48aa9156a0fb41bb40ab8156092456180b5154a01dc0b68ab9014a008401380e505b614740b880d301e603dc07d8a6115522af40ab8497189505c61248ac3016a2a940dd807702da2ae402b80a5092612d433c8abb0d8e0a5a055c249158602d455281bb00ee05b455c8057014a2ac47e4837b0cf21b1c05584b5052e2aea055cab11f9202d455281bb014a01dc02b837b0cf21aec3388c750dba2ab40b98ab306922ad41a1817104922b0c0b38b19005e006c010802701ca0ebc56080ab155e0d8436e8aad041202d455281bb014a00bc07286330ab2155c2908523157611d423685b1050a0de41e983ed155215cc2458abc815702d455280e502ce2c641248ac3156205c40b983430dba2ab41a48ab5075e2b04013802101a63f240dd80a500ee015c1bd86790d7619c434380ff005e02ac31985590a42148c55d85c108e902ae072891507ba17041bc80aa875f009c010802f003600b432185df1cee0f721bdc0b5154a1b74556817306922ad41a18ab102e20924561816702da2ae4017801b0042009c0728493094612740698ac11576190c6b885c106c30f7474f8e2682e72ac40b886dd155a05b455c80b5154a008401380e502e62ad41b08493092e21e4069835514c21b84554436195623f241d7417382e23f2436e8aad016a2a94375816d157202d45528021004e0394249849701a62af407a835514c2384c55441719f92092456186dd155a02d40b38b19154a06ec0b68ab9014a03fc01780e501a20b9c1708ab5155e0d241bd8171075e05cc251849d092e14845608abb157a11d42f18c8109be1602124c6dd155a02d455281bb02da2ae405285ab094a10ec2218ab11f9209241a483611569110e21d816d15721b7455685ab016a2a9416a8fb1155d10ee0b68ab90dba2ab42d580b5154a03fc010802701ca10ec22180d5085e3f2421880d3157a2ac41a484ad09522ad45598ac115760fac67586e8888705b455c84a50dba2ab42d580b5154a06ec03b8057014a19dc33c8c3f0d8e319a124c16d1572129405a8aa50376029403b86dd155a16ac124443b82da2ae425286dd155a16ac05a8aa5037601dc0528343049210c60b68ab9016a2a9407f8021004e039406a842f01a62af425684a915822fdc55d43af816a2a9403b81bb01fe029432a436185b20b7c5588aaf1f9237f2135c0b5154a008401380e519fe03ec55a8ca506922ab20b6c2af075e02d45528021004e12f4217826b1582))) (q (ReplayFast.packedGroup 6 0x155a009c0e50006053a006c007039a197c02d800701ee2aa407d8abd01aa251c5308fa1157e13d42798ab91582125c0dc800d059e2acc06c8ab4800f001c55c84ff158213d455f894714c22ac40368aad00b6035407986d100262af424c856f098610e46c18ab7157602cc0d140138146001e558806d155a0b0c003865f0d7a315c03280ab048e004c2164065800e197c35e8ab100da2ab4161894700b6315c0018abd01fa125c2148013048a0d0c6664007800603940a7894714c22ac40368aad00b6035405c80b700060d0c3148007158213ec083806b155600e4073820f1aea2ada003c2c3128e298402d84a3001a06e455483551f2a0d140038d150d49003602d80d5128e298402a800d0156019455e406d800603947c6814e80cb328c0008f9480b705c455a817902d62af402d8ab9128e298464f86dd155a3f240328aa503862b042788abf1afe01b421c80dc80cb05c455a816b157a019402d8ab90dba2ab464f8fc9128e298427a84ff157e2b0407a856f05a603cc55d86d1098610e46c1417182f2016c0b88ab882f305ac55e806500b62ae40318c9f0dba2ab4161894714c23f2400180e5037a2abc0df8ab70072068c64b865f00f6002c62b8abb048a12c41a18ccf02f22ad20dfc05b08722ae20dec065193e1b7455682c3128e29847e4805500f231c44a38a61193e1b74556816b157a198c0d18ab700b62ae421b80f2834700e47ca41798692335a0b8c1c1038a27fa0b5c05b0145039e00180e5029e0d5c559406580b62ae4157816b1582327c36e8aad05863f244a38a6100ca039c0538ab500b62ae4031849b092a2b0c55d808317d905ae64f86dd155a0b0c7e4894714c2019407380a7156a016c55c806301ca1264253849f157a2b0c55d82e718c1039e02d8ab901ce2b0424c843d1579039e02d80e680cb016c55c84ff1582126425380651579052e1a1800301ca050c66b40ab8b56019202dc05b157a327c36e8aad0586251c5308fc9174e01960328ac280b7109c64f86dd155a0b0c4a38a611f920394575805b092e2b0c0a58aaf01020b84069805f154a05e40b6807b0155052e36e8aad128e298464f82c3092e2bac561842700b608240a58ab505ce05c40bc8aa51a2201fc0418aa7157606fc2018ac10c8613cc4ee80f30b621aac365828502d611720bcc00301ca06ec0e181b5154e2b0455481a302e714bc0c241718dba2ab403c8497128e298464f82c31f9205b602a8ca282971b74556820900f2125c4a38a61193e0b0c7e480551946125c4a38a61193e1b7455682c3029609143528c570cbe37340038d14829707045528c9f0dba2ab41618343131905267d38aa8828f1a6433340e789e22ae202dcab9155a016c5558d1b15862bac7e3405b8586016c217849315062b0c25a84bb15762b0403d840318aa000c07281c3154a251c5308df30d8a1b1c61f866901ce0bda052cfb909e22afc25b806100aa039455884ff042a2a946bf834b0cbe198c33d8147037a2a9c03f80a501a5051e21782e305ba0b9455a8aaf1586070403c81ce828b055c7cc40a5828a144400180e515622acc0528d7f06be053a052c2531556199c35a865f0d4e000c0a38ab502922a941af8cc3014a06dc55441498cbe1a9c0a38ab504a62aac33386b50cf6070405283430291029606a80bd014a093c5e78fab155e0d546318aa8828f02f41298aab01aa03941ac824f179e080c1408aae828b3e7c083c0370203035403540f58a22000c6bf8c7f156503ce1618fc9000603943318c7b00da0d146bf80e78686053a06ecab7007210ac5698abb016719a4369865f0cf614441618fc9000610e455b81eb158213fc5528d7f014e2ad421580b3028e04044c788a4816702c40dd83b1154d029e55281c1132101965598fbf17fa2ac455980a715523f242e684bd01ca0164161827704da29845558205089a2afc0b08c4100ce0d0c32f86670d4e1ad405982f9156a33f41408ac1155e019405540b59b322a9a059c5cd05ce0be455a40a781f23f2425780b301ba2abc32f86a7016a2ab417280a681bb251c530806b0072111c55b40b58006039462b8cab068633345528349156a0b9c1f685e90b62313a059c94714c203e425780e501020b845ea8cc100c62ae42268d7f00da32bc6f980ab9a462aea053c0e500c2392c12b85e9155e2aac2d88d6c814b01545e7820b155e2aac03c82cb006e30d2032c1b91b3d015e5548a6102ae029c05880b300ca018402b8aad15622acc0528ab51f520d0c35140a5814e02c40308b6d1559019605280e500ca0b6c65d40a581062aec24e80a3887e2ae202bc05702ae029c058800301ca01840318aad15721b84709849d06862ad455d806d19b6190c33283df01460f7434a8101154e0de47d7856d014901965548a611562015c24980e501a602ac55680b501ce01945548a6100ae0372073cab507c229840ab80a70166260455586b3179e3e5a06ec4930bd902d62498cfa8157384c67e8ab4814b02c47188521192a1b8a051ce250a82387202bc2e505ce2ab47098ab4800703940138021005e02d4552816d157202ac55381170232000c24984a50946127424b8ac315822aec55e853308ea11b42de86150c7e2f847128aa9020e0b9416d82e7155a2ac455a89471c262982001c0ab154e02d455280a501fe008401380e501ba) (q (ReplayFast.packedGroup 6 0xb4443542e3846208e401942d185a2221c1d5886c85bb0b7415f87e285bb049409388f685b705a4092819685af309c4fe42d585aa3bbc093812512210b5641987d7025e1fba033c06710a50b4e1cc8cf285a30e7c1cc887685970c3c6f342c7948e145450b42bf857e21ec09587ca857f04bc092880a855f291c72c88aa831f063c47842a1915e22d214dc39f1a3d08663068613043106262b38d7a822f045c0c4429783ca23c2078c10901e10a167be8d5a850315b403c427186e63ac2135c0df16cd098e16c8c4c84bf12d42f540d5833e0352129c3cb178d092e2598a3a8493309446e42478036303211fc0eb0dfd08be6868d2882e7074c08581a702e508b617685d50be9075e3f6893103ae33bc491421d86e6046a10ac30703e20fea107c54b0aed0836322820b8b9a3cc2102c38b1d563a7a101c6271e4e0c841e48e8483d705a429441d783ae1fb20f3cd0f001232f20ebc90d0a72246426b854110ca049c6488930839f04bc0cb41cd97322ba41508b9e838f070452b85d714b507062e885d314a5022652c8a5f0b9e297203acf85152101665b98b4d02ae2a6201ec20500b20a9401e80750d3a08bc336865d0ca202247a7822c837f021c15641bd8b92170c17085ec836f142c08487c4836b0a4410e41b396c62cfc0ab8a8c834709e40c5c2e3049d060e0ef8c2682f3164438340a7877e029a08dc11b0c9105c61dc811b1e6905ae1cb8cf282c3381c45e412d8b9a17c4096864c82bf2e045c283491675052e18383fa8293055c0ac8a68828b1f6c39f814d1b11046e1fb83f516ae191a08acaa108f62a7a083c27d169d040600e802d026d03ee05e8d0481ef1f4c07b8127025e1faa07bc82d024a242a07ac0eb013d03ce670864881d31434074845081e331e46df814e81d312a423640e79f2a125c5b040e584fe2f1206ec10f1d310366085818481ab042c0e38184816f011c04e40b593de27d4703895681670a3415d40b182663562057c91f067d02ae644804d1ce901e603c86190c3628ca054c2371a4d029e18c8c89014b0dbc64683f48147147c28340798c3618742ff8a2f12d628742ae8d0f0ec63adc4fc8397138a267c1be827b07c6186c2ff82eb05e223642a08f5d1132376c48b407791d6237c25f88ca80db20fc77c4069810612cc6c84067915604944994065952e0194578815f14f501960ad815514e5016e40e881f0a26209202bc1c5186d015654788e080a3173c2f94013851a1722007c4650b9100360e38a45143e042c78c400b8c2218241b2400985ce3652003c7f310220e941d58808800717942f684b50b9100064b78ab300020b0c1398ab08003001c02d80d5128e298400080031572002c00683550932126c0048ac115862ab427880a715663ce455a400d8002251c006805b01fa000c051400d801600040588007154a016c06a80bd128e298407280fb01ee075c55e8aa915861264004815715822ab45598fa916da2ad2005c0010686002c556800d09322b040018ab90162001c552805b01aa251c53086a309e235fa006c007154a016c4a38a61157a0d5407d8aa90dc22ac2005c3430162001c552805b01aa251c5308981155600241aa8aa902ae331c033400980062ae44a38a61093202945604003800e2a9402d8947092e12942518abd06aa2b0c02b8ac0800325bc0008007154a016c06a80bd128e298400180e5001e2aac10280130cbe19943538c570d2a09141a18ab3001600245588281155e00341ef83ed155206d40f38c5b031a01dc05a400d928e2984072800f1556081402d80d5017a0004009865f18ae09141a1800b0d4e00245588281155e091c0038aa5001a35ac59e81bb154d002e0038aa5001e2aac10280130cbe315c1228ab30002016c06a894714c201540ab814b15521b7c1f6800a8027003c555894714c200dc080805a801f09b4559400b80f201dc0058aaf154e386c122400d800e2a9402d80d5128e298403c807701522abc5538e1b0d4500260008007154a016c06a894714c203dc55481b50d462acc1a183eb001201e403b8cb48013001c552805b01ee2aa40da80d5128e298402a8dfe8003016c06a894714c201540038aa5156a07040008c7118f6317c0048aad0692045400788608013251c5308fb5001a001c5528ab50382251c530805500b6035400086df0cbe000c0728c351f4e2aa4559825300262aaa000c00d156a001c552805b0172000c03c807b0002002c5578abb00122aac1068051156e019432f8c57022a2604556406580b603544a38a61000603940d1806906aa0522004c009000e2a9455a86dd155a0d2407486a117ea2182006c00d12dd004e078805a801b016c0038aa5047e2ad406a800301ca18a4375836d154e0c840c1853d0315001e02d80d5128e298402a800301ca001c07b8aa9001a1af405580131f4e05840a28ab3157e2ab41ad84f5156a2ae40db82cf1c71004e02d8007017e02f4009806d155a0c1c03280af05a20b3c5618ab5079217b2057c06d155a003462b8013068632ac557805b000e0c1c0328629015603dc55480d5128e298402a8c41048a2aac00582650dbe390c0d9811a8157016c7d6800680cb01b4556800d18ae004c1a18cab155e1b6402d800701ee2aa407d8abd01aa251c5308d8f155631040748fad015e0b4455a8ac312a6190c3198ac10ae6) (ReplayFast.packedGroup 6 0x1c545eb80b880cb005c010813b01960bac031805f00ba114403284bd0bf21c4205cc6fb19f20562045c0cb04d2014c04583750042005c09b83408117005c010813500a6022c38a87550f2a02e41b98f730edd02e606380b900be01740328dbb0a3e07e2045c13d0196014c18086f10486005c01081350172026c380871f0e9a00043d38087011504f609e871f0e96145c6a48c930eb633b43a7413d8196014c00b8021026a017c02e871f1dfe019409e83f10285090e00b8021026a032c02983010e8a1cd437a871b024a090c09e851f0f4e1d3439d42438a2e1cea0acc05300c2017c750839702b109061ff8010827b014c02f805d00ca0fc450640df9b6a142a065c241089a037c1208541019602e42a184d281bf090c029805f00ba008400b80df0e5a1d5409a871500ca0dcc6f0876e81bf014c030805d01be087c13c83730841037e1218017004204f412084bd00c6018402f805d04d609b438f8a6f160e2c145858b0f15da037c161815b174e17cc388426b802e008409e805f00ba019438f86f709161c02121c24100a60dd4121858507f5090e12082430f4e12f4226826b1c0215da135c7a70a32144c380424184d60be4029806300be0dd41fd824108ea0cf2135c2f904d6014c031806100ba0e8c228841706ea09e410f83390f4e35542d3878a8673185c6db83388747144413583a305f1108619c862c874733a41d0c62b0673187430d876a85f309ac17c8df50ea10be613582f90672014c030805d09260dcc1388279043e1d7c1ea87b48673014c19c83730e6e20a43b4433980c2017400b8023047a09e217ccdcb04d7014c121875504d60dcc3b787b10f6e16443ca87070f06150c734872c84d7018402e8279043e1ec46b087b684871ec43db805306ea018402e844304f109060298021002e31cc09b41598e2a1c4438c8e870e150556031805f1c05050e42c815902a904a618d83ae80a71284029403980720d5a08fc52108d9014e22e82f90f6e1c5421e80c9018e02e4030805d02861e5408e812b0252047c3aa83710ede090c19c81ff00a6054c53f8349150a09b46ac83d280a71bbc030805f00ba014c5958a77048209cc226844904d61ec4599841d0cc10ce628f82f88287050c17c843d0e2a090e0f2824282870be40a182438a3e1e9a0a1c2f90a221e542be80c7017215b40ff843d08ba018c030805f00ba014c01080170e2a1bbc1218b6516562bdc53f8497027603841b8876f0286328c1d083e48487031c05c856d03fe10f422e806300be008400b8243166a2bfc09d83710ede0d241f24243818e02e42b681ff08ba008400b85ab0b52126419c813b06e21dbc12183a3092e1bbc06380b90ada07fc210845d00ba014c13987b10f821c1c2608783194612545518a8087471dbc38a80c7017207fc210845d087a032c064805f004a0e8c0a18b3116720f6c66d83d304e633b47048543165a17a4551846d00251266210845d04e609b457c87b115461c1c24c442185f210f406380b900c60174010801703ee147c09b87a70946078c25087150f2a049c5368aff089a11243d88b0115fa107421080e689470be439684a30e5112961368d588947144461444a19c2e0be617c87b70e1610f46be854709421eec2ae87a700da3d5a250c43d00c2017c3198c25072e36e41cf876b16921dca17ccdf508ba1c5413987c105f212843a242f99bea117413682730f620be43c185910e0e1e520aac05f00ba216453b815514d90be638a843d018e02e40108017092a07dc396813700be01745068795024e0be2250c43d00be01741788a791c29127e1cc8a7d17a1126e2e781d689331e0c24ac0990579123610f8d5888bb11742468700892737d43b5448d88ba10f424687150e0a18ac30d870a891b147c030805f0e2a35f42ae85470e3230941cb83a506c61bea245cd7d0a8e0cac3a687a70aba018c0308021002e04ec38c8b1d16221c2c2d58df088bb117402f805d0042005c09d80650a3e37aa244cb91169511d6309860d0f9d117602e845d00be0154288863108ba36ec08e805f00ba01542888061036610f406480c70f2a11d419b84890f4e07945978f610a8e382424587711d4e1dbc1ed834900e9122e26a84e88913017c02e845d0a3e015223ac45d087a0324063805f00ba344c5f9876f07a61ddc1cc807488bb031c05c8ce4888b017c02e8a928887087c6b0443d8efa37d43bd443b85220e4a0b8c3b916f205c2170cb3702350b7e2e185c905c22e3210cc2df043110e6017802106de332c693443780fe3982218c087000110be32283dc87b314c42598a028183030465683d8885b2bcc483442b947a29445278a4d0e9228aa214c615084f138c270803284fb26144ec83991361041e13e8107159a11fc5a942c9802612d469d420984120b24141440382b632da1f5c28d05710e1e0408e4685db07441c389c085a30bb4168887e876311e42da43af87720e321d5c05d008a3b4a1c5c8eb11da398c472437b89c604da1bbca190a2a29220e3c64716ae1922044c1c701110dbe1b88c20849b0a2c2cd824c86db187c7894361824a0784613435f8a2a2e721acc12b1b6102360468c650cb50d5e1ff80e686ab072c6df434d857e23da1a5c169190d0d161cc8dc082b3056453543258fe220d444a812512250be60ef885914d90bde03c862c85db))))) (q (q (q (ReplayFast.packedGroup 6 0x35606a8e328cdb36342e44073995a01ca1d0c295053202f406680d107410ace1598c3283f307e41f94147828e365a001c0030b8919a62e285c701060172333c04f0219199619d831d0345198e017801f026d07a60f4834083f302f406681f88347068c1fa4661826e0c7c0878c148cbf0fec25183f48cbb184420a44d3914626944bb8dc114550806068867e81f303e4269404d86760cf402682008c17022430545d78bae0d020c7c29b031e323a32dc5cd1e35195e79e862c85cb0b94323402589b6189401246558c0213aa166cd31187a34b41668f50843318345a182190c8d19061c9886301b118fe318863f1b96200428b89608c7f18c46e5863f09c20f5431688070bf632f429c85cd0a7e1fec2da84570fed18fe6e586310a2e18fc4a1886f09c2077c1ea83e51bca259a31fc6311b9615042704445888a04da072c8c7137a26e407289888c6b1834297460b8bca2ed22f8c60d0a5e10cc19c44858ad212122f7cbcf04f117ae5b885d98bb23a9440b89c88487009c121445d877211720c4c625031108661c282188bd30c6446242b180fa0ac21d0ccad0741094e06682528a0b183c28245df80f6195a1d6cb790759176644187d103ca22722ebc04f03d117560498e548b83218c77b4297933a22e41d2893b052e24e2060c0c3018116fe11d804f068116ce1788890869f163c308834f0b4504566a4862b0bfa18744038967022a21da1e5c3cd079606ca2d5cdcb09c1140e68b85670745132e28f855d0b0a132c28145a992c6145c40144e189c2144c28c87f88997132c2c2cd0f0f5232f22c1c9250a26243a0adcb4502b62a422c0ce331c9e05d473680d28aeb075432445598ad2337a2abc61d0c3625d2121c02f00360eb4121828702fa034a27ec4fd117d155631280d31a2215a428444e78c5617f430e861b12be139c4aa45538c3a23ca273c4e712e913863fe851712b50bb628f858c83a3284428b884e8327064c270413f85da074409f833c8a67149411d82330a3914c601784dd0f8914be309831f0f89149619d834102660ce228ec02306720cf2216c31d0859012602482b68a1704e4000450383ee1632280c5e108d90436086813689ff0bf459044fb9086281428c883089f302f406884d289eb008c1b744f383b215aa024c049057113c605f80cf03f91116609810c87a3189c1e8844489c70c644628c1311dd138641e85131055134618c8e731189131e10d85c6898b14f468c869e879f0f3c06944c3808e0af2260c3c5078e034a01dc03b055912de3b184bb1c7512c60fa8373060e0fca109c4bb07fd080e31383c90426080a0a5c1f5029512b618d8bff06ea08ec6048a1f0957042c09b44a983be1bb2251c1cb186207e2250c301191512660f18786892f189469c438796aa191a006c3870019084e0298212892702f45f441f7817e033c0fb448b82ea0bf2242c56701a511fe180872488fb12bc24841c787de071a23dcb7b16fe2df223ac47508fa11ec23c8ae288fb2ebc23f8ae480430084533847908fe299223acae7176611f45d8445d877e3dac1d144458ac6192221eca7916d110de0ea850e885b040419f400d87720dd40068e4d1e7621a418381f887e30c1c1f843878a7200361dc8e3302520c6c1ba8e4d1e761e3c17f800c802f005c1c34429802e10da170c01705c1109e00b842682e3005c0b84421802e10b20e3c017038d0b8e00b82e283cf005c0f3411b802e046a102c017040902be00b80ae80d3005c03440dd802e03720a2c0170289002600b80088563005c15843ff802e3cda1f8c01719710f6600b8ada875b005c79f42fd802e0bf21d1c017166d0e8600b86c08693005c41b4339802e247a17cc017098d0a8e00b848484d7005c74f4243802e2f02120c0170eb9087600b8d928367005c6c241a9802e2fb2069c01701a5057e00b84d08067005c01941598b323da20abc05d1a7505560f18f8082870bc47c140cb8c4e032a09ec41f1a86355209dc5650ec5045628b8b5a81bf025c0f440cb802e0efc10e40a78c4e029a064ca1b0be9031e6a1862c81733a0c27286308117044c63f40658c16280c1ec8d0880c707c42a240618c220c8466d85c480bf0a34780801280bb005c5e44059802e1762029c017046612142cc84288073158468440258aca1422011c017026624a2010c11514c5005e0458021002e00942a184248043032c13980cb004200e402c826900a6022c065830107be0324030805f00ba008c1a08bf316762e04544829302ae2e0c5af83ef033e2e140af83ad16b1016601080cb04d202e201cc02100a6087c1a080c700460324065830117e60a4c02c81a907de076c5ff80df027605542a387a700c2017422686130c1a01946448063027a05644e6814306922a345c780391715056606580530602017c5a0863115920a8c3a2414395222e9401c8ba8827b1dbc3d5876080b3014c010821f17fe0554030805d0172017c22280590366090454a405980ba04f402f8058827b014c67e83f68277150404540df80a6008410f8bff0c261834775406580c6017c03240b980a62ffc306861300c6017c38a833901bd0196288850a8043019428880b900ca032c1348511002e008409d80530602018402f8dbb07de0d8c09e83a11bd904f602f806100a6032c00b8021027636ec1f7836302be124c3b740b980a6) (q (ReplayFast.packedGroup 6 0x22ea0e6c6250bc20d1a0e1c5e1085d04fe1ba80090706189408d839702e2068c11982370476303c0e1813f03da0a3c10d81cd067a04341a784d2851f15947ad84270d3e11ac2de83391d4d086e0d181c30a8908062bc845503f3358451e41ed8d2a18c20e6c61109660ce20e1c23706ea002431281710706046c1198c0f04760f0c299802f086613740a7850f0c8619a20ddc69509cd041e34c85f081ff29442e88a4c80e713e40e0400986ea01cc0048e7506820cf41c1823b0149035e51c81ed14310026039854100e614fc1ba80090bd2009c03981f9066e013407f83bb077a057c0a580d30e3a086c06b40ff87ea09441b1400983f20dd4039800904d231ca004c1f904de01cc0fc8383046e0024256823b026e042c1ba814b066e0e3c1a4853f0e3a0e4c14783b702be09a41fd858701af10d4282400980e614e41ba807302960a641fd8be304360dd40fc8337009a0024010c43f0a0d00261ba829900e60fd40fc823b04660e0c09b810b066e08dc60783fb02960804004839701fe00bc159804d043e14fc38e846d0b8e198430b8021039a0e2a010c2e90c56008441088271cc6208a010c021020e035c20181bb03862d72174c4750c56145c3398dc513c50a6613481f88437147c03941f980e62ffc30686110a82043403781f91a4e0dd433241f980e60dd45f98d270eda0bfc0db41ed973a22b20dbcbff0c1a184c69383750296147c0db843501a619ec2af81ef0b19029628f85f080e70dd4052833d063e068c11b8e7500e608ec19c8a1f046617c421981f903da080410881d98c1a184c0ec843683db0dd40d18233046e08ec0528e75067a287c0398339063e17c40fc860d08661844309821b053217940f682ff04ae0ba20f6c26908660fcc22481ed03e22bec22f80d2843718440e080cd01a208460a7867683f3144430881f90946303c1008cf10cd219ac1ee80891c8217d20fcc51103f219ac1ee80890dcd07e60e082ff03f10706149800281ab28e44fa8a511ee22862052c1c103460dd424180a5076637e406a825106d5029610d81a3046608ec0e080a507760ef43148337043e0844279860f0b3a00ac2198409028a151c28284bd05f20d44341869306ee022433a435186a2172c2bb86788b97087c409450584de1142279c21103460294119823b03820e5c19b842109e61414163869306ee1efc30f872a8a0b13ec03685051cc61eba279c23304760cdc08e84f28423068c0528233047607042418131077608dc60783370422133a282c5190a261c0a267cf650841086e0d18233047607042418131014a0eec11b8629066e0dd410d84ce89e71dc421084d509e613a43cc44f3985235243de421b8a22303c1cb84ef0422150c279868f0112086c1c544f38c5617fc30c861b11ce26b46d58a54814b070431481a3066e0292108c5990cd208442f644b388c61722241c1c103460cdc1ba866e885712cc2e343518aee1a9210ec5990b95070632f853d0cbe07040d1823700e61a0419b8233004600fc2cc81310cfe053c219837501aa08742838c810496170a10ec03f0b3210cc288844915f6114c23184690cd60d2403881f1089a1a3c07e86a5010a120c35341c18cbe14f40e0421b84360d44338421b843a27c20e0c1a3047608dc039823301ba197c011843302621a041ba842b0a0a1f1430b869709e60fcc0f68e3f0a8e2fc43048c8101a212cc1638377043617140e086368c13182430544f399ba080427946098c1219b406881bc8c1311a435481db07e63374279c4f30a0d10ae0d1823b046e01cc11980dd0cbe008c2198681043e0dd468083f519ba303c1008cf10d5e10ac279850f0c121a82215c453085637146b08a528d5f16642e246a988a6118c3548a47142e28dc73c8a5e8d531a947c086a793ea27a473c89e48d4b281c4f58a3d02f22902351cd6110911a862248afa8d3b261c4b2896d1cf225c234cc51109cd035606a83f28cbf068c19b82370476197c09b810b072638cc13d8397043e1a5c1c5868d058e0ddc7318693909a283c28a8a4086ef0ddc42a42c7858e214a346c6990d1a14ec3498a39115a21545ce8a188d1b1a3452c8a51143205e44fa46998d1e14ec1b646978cd61a566fa806c8d27398c348c8a7109a283c5ce8a3086db295c51b8a5f06da291a346ce630d191a3e4f98a4f14ae05e450b468d93de3b444534687883e285a32fc68106ea197a342c4fb10a5073604481cc8d07064c6b0806c8d0309a40d1467f82ea0eda292ca311b62283a1dbc3b71c65119e4558a17146e214c1af8a4683470dd419d8c890706068c037844f0be108765098a5302f229320d1c3750676322418e821d034511562bc8a40843b0dd464482ff06820cec1c18bf3063a0c04149821d0a4a04cc183860d0c22184c21985f10892115408d8cdd0acd115620a800308aa117e22f846708e5115629e854308e10f764758a5b1362261422a8a5e843b0dd419d82ff19120e0c1a083dd17f2334c10e83f78c1a184c33e43dd86ea0bfc1838c8907060cec3068613068232241fb8cdd0ace0f740ec867d8a121104287456785c210d42b3850e8cf71834226843f0a5d19e651e8d49147d19de30686131b52143a339c47513bd19c65258dad14a119be314804d099d15366698bd9029d11ce2a6802f08e50f766448bf307b90526568814915b9) (ReplayFast.packedGroup 6 0x25dc5288e95139d04fe04382a8821b21f440787b9132503fe27480fd912625944df84a91065039e47180e7139e25dc1d28a5081cf293c6c089ce81c321245058a2b173a228a06bc0970065035607f8a4e81a3214442985d110a902965458149087a0a9445e885b119212a4476407b84021f5a03ac1e31089001e4d2827f11c5001600385410009015603d8994805721342e98854802303447514005800a2fcc656831b000e287c299878f007e166400885e704de095c1348009014e10cc26e853d0c2a185c015821d02e639b42838a2d17f607fc1ed8055021a086c342862d1e923c0c42a402b863600fc2cc84dd0c2a185c29e8433014e0474234824b0a0e14442268075072e00ac31580d4805718ac01586a480eb0c6c656838f0b0206940cf80fc802300140038a1f0636002400881a7071d004667882e71d4500160038009000a004429980810032009c2a1878d0cd218fc00c8081042e022445b842500ea1eca03dc9b512ae232c70589f080eb2edc5cd8e2907ae253a008c0070a8610cc00480110c7e001410b813e80e7184c32e40318a7a11ca008c0050b3200442e1402b85423c4c51b4011800e1014002800908d211ac22983fd042e00ac11b831501f62f3c0d682bd04ea369c22885110cd622dc34786a50d4e12fc5dc8b93170e00445e1402b8062101400f802b00ea14142f8833a80631664018807280eb002403d851108d6166419d84ef09ce01d40ed86a880f711a42cc802f0062001c0e080cd04210016003800500f614cc06184b90bd901ee00280070bca103c03d84b9037901ee041840b0a6500160028543000d01be05e80bf0bd900160d180050c6a1e3a002c0d7000e1794002806f089609bc19d86130c220c7420a8f650a39001600481a301ae17340be84170e3a16fc2128407088e0ff40db826904ae001440d87c50c2e18b431c8376800b087c10b80a517762ef45df8a9b17422e5416180e100f612746f9816d01ce1b140d88005187e070c2448244836f18d419d417d88a212bc0be41a3800e06dc0d18532836f030c06285ec835f06bc3d241a381ae17940b9c5990d41035e06b8007062a08dc12f80fb835a0aea06bc007010614cc0b984130676002406b84b50bda1794066846b0386320428340d789ee12d42f680bd019a07fc03ac511042e09bc07d84e700ea035a0bec4f90bd905ce0b98007010614cc25a85ed0bca03342358c8082e7183400380830a66104401784b50a1e053c06685ec82b728b40b98d5e825311ac20a4115940e285c25f89e481d33d7c15b405b808617ba010c9a5149e273c5288841149500366b08d8714a5001e004800d000e0c6c5f98a1f047612ac0e4838f145a072c50f831b014e147c010858c800f003400480070f1e08dc18a85d703d2198c03780e900b6203c40288550fae0d2c29c883a80b714fc02d40e9801a001c11b81e900de1e3c004821701d222dc18f851f022a068c686867b0b1903a60068007046e175c18a81e90a7e01bc331878f0012016e31f86110c1a147c2978435037a14e407440078012016c003865701af214c4ea884c80b7035c11d8009042e003428f805b01f609bc08ac15b175503ee45b8df509f9035e00480d7000e0cec0f4806f0682003428f8129119e151c12488551bea213a06bc00d03d201bc21683410012147c094805501f62f9c787409b83c2077c4e5405b809a373c2f8400d801a08ec11b821f001209bc02d831b143e0724053813702fa0e3c1c9839704f6035c0db811501361a1410d8e631b960dda04dc1fb0136204c2f541158a22085404d40d783f60154288811501371a341c5405b843e016c04d80d71ac2086e036884c81af168c08a85911099026e003821a80b7085c0fd805b067a2a1c18f8cd1029e02ec04d88d303f60644168405b83f6047419b804d00aa1444123400d83d20d0419d842d001a01bc00480d700b61a5c14c405b868207a40238bf3042e0cec18f81fb00aa343433d82bd05d6016c5d588a10b560f8c4e5405b916e016c28b829681af002406b8d010531035e19d834103d2011c216800d057a0bac288800901ae14ec33586a50d1e17e425f80b51369035e0048bf306820474288805b0cd6119c06b82a19cc6149210dc21703f6086a02dc66b116d0036037804717e6002410b860d0c2604740fd800d188e0a8402a800717561f7c7b7853b0f9a016c0438ae0854307ec2888247042a0a664268805103221547038852848f085c03a88b71a8e0a5a10dc5d916d508566a48bd7100d080642281e31031072618d8a1f0956357a0e1c247029d06de40187ff1cc6201a0d1c1c90a9904fe45b80891759046e23a811b111504a60808009009a311c19b800d81760334006411b932a27a40c189b4821b235424487f4814f334466e838e814b169c150400d86123c3a004c009014e04a42a0800906ea0e0c094814b001a04fc11d80a505460ce419e862502360b8408683c1078615840e18c12827f00241ba838302520d045ff860d02360f040db40a586ea0e0c094802f003e04dc052833c8253002431280090706068c09f8233047604a4019833909be304c753412980120dd41c1811b07860e5c0d18237027e08cc1d081290476087c017843309ba053c3e2850f0ace14442a38307042a0fec09b81db067a0c2c100862b0c3a186c49f897b1b56))) (q (ReplayFast.packedGroup 6 0x614516864b0b9a02940738f1b0e82232c20f88d080b7360402d83e480cb0dc401b80230012041c0578137023a0cd4099813101e2017430a80650d1d03c61b88037004600247b58d0f035d019626a854101e2173403285c281e3051c2f980e701e21f7a0a3c1d11e3613a44684137815e0dc401b810700460024136833f0c26184418f8137028e150442989d904fa306c5234137803e080409b414780460c7c308861306e200dc004854105be076433485cd032617ca078c17d022902be1b88037020e008c136800903ee047419a81c1036e05640c1842d042232f42ae851f01e202bc5f58146842307446c08203840607220dbc8ab1362214c0db89d8840703fc06f41f786e200dc083826d067e184c18f81f7026f04dc33e42019d2e0b7a0fbc55d0a89076658180db0c8d07464e7814913a507261f28e1511860e6445e41838e621c5c3bc877f03061e920e1c885136a03343c341c19192230c3f0885b0306236a0dbc183146d064e03b811501ce05f678d80a6829326d40bc89be828f007c00e85e30bc20a4c23685c8826f31fc324410786e2189401b40df901e0e64402405b82921f82011c17d01be0bec0118543046e016c19d831f0c1a184c18a8bf3015200dc2ea878d03d2175c29d80970576041c24281b70a11041e2268441090a124428780db19ba08ba06fc0230a8605f411b805b062a037c15e40af80660374084850880b705f400480a90c7e00dc01182370baa1e341398495057a3d7404b828b0512189402d813701ba0424242867c80b70cfc057861108c6108c7b3402382fa02a402d823700460cec3c683150266041a02dc00902fa02a411b80370c7e1e34011805b05f60c0c0c98146837b19f40dbcc4719ba36fa0c9c33b0c26054a02dc02302fa02a411b82bd00b63d72011c1b702fa0024054863f0f1a00dc11b8193066a04cc098815900ba008c753828b18d209647ae41bb815e06ec069843303b236fa0ddc4690bc2170a0dbc17d001202a431f8237032606dc7b18047016506de0be80a9028e064c0be8009015218fc01b8237197a343c2f183d3017602dc592419382fa08dc19f831f015200dc0c981ba8363159433e81a7829e31fc6df41939a1e157463f8e17119d03a607485c90b8a007c280415d83ee03ac5f182410c91054e687851f039a15520a6c15d15f22a040a98b2c8183095c11d82330632002431484cf06d20d942cc814d01820a8a094c427025105f631881b1033e0c640be81930032006c00f8058832718c40cf831902fa069c19d821f036e067c318831902fa0cec119821f0c4e14442998421081a163c744855d0b46064a0d3c19f0c4e069c0be84451841069e31881a7036337d41ea81d0834f18c40cf831902fa069c10f8159036214cc0dbc70f1ac21c220d8c19f02fa06c401385e88363067c31882330476189c288831908420a8c307814d0a12157434a41a79a4e067a0d2c15909b1068e5f98cad0632080a072c0e51375067e0a3853f033e155c316419f9b9618b42fd861b12be168420f895481e7159431280250aea03ca0bec371001200dc0be8631033e372c2d4419f8c5a186c30e8cbd0b9a252c78d88ba82fb0dc40a3416182b2008a0a3c5ab0c6103fe0f281df113d036604d80cd03ca227a06acdb109da107c4f440b59e0e02d406c40cd9032026c44240b5819a0a5443140a5909a23940b088a680d7266c76d8964806f0024052863f0112035445b803714ae0f5c52f40378012029431f80050112035410b88b70bca02d411b8b89053a0cac07f827304c209dc5d18b97153a0bcc01b814700d503fe004832b13ae273c266827304ee2e8c17a8a9c816b18fc05a40d58012029431f808901aa05f413d80ff14b6133452740ff8012029406a817d04f618fc04480ff14ba133452840ff8012029406a817d04f60c6c31f808901fe067c0d180090c7e381c266898283471334529419f949a3d544bb417d846e0c6c00485c105f60ada07fc63f13ae35a44e940d58c7e022406a8a5713b226147028a5e81ab035431f80ff14ba29644768f5313b503fe31f808901fd05860ef8e1481ff18fc07f815b1e3605820adc9d7062e2322052c0a50012056c11b865702e605f44d989db1db6261a0bec8b71cc627644c28edb136105ce4e9897f1db626aa0adc0a50012195c05ac8b7016a362a073c8e31e36273a05ac8b701ce03fc73188eb13b226144d8849f1ac1029632b80b514b2286452885910b46029424640ff93a6295c4bf84c911c902d6004800501fe195c0ad84a5014b002407f80a50cae039c08e85430169056e4688a1712ca13244df40a38866028a07fc31b001208dc1468e2105f6170207ec6930d210296002800904e609b413b8d59023a0c6c052853f01fa195c50c80b514a103f629f811d0cae03f407380b5816a295c0bc89f2816b029c05a841f0caa1c1a053c9d302f226d2052c0a50fb2195c4768a5f1c2a276a052c11d014a195c07e8173014e0b1c3ef86930ba63c6c40c85151395029e34784ed1d3a107c2e988cb1e3626d2052c53b02b6029c08e865701fa0294283851102fa3c2c26b80fe82fb0a841b640a5888210d45f581bd08a6123c05282c70fbe1a4c2e98de91e3622c2052c1fb0d3a029442688531c0e20620b9c5d912ee294437689ce82db0abc1f2414983be216a06ac63f01aa) (q (ReplayFast.packedGroup 6 0xdc4006c00500460024006853b01e222144c980cd138e001c613400d8a7e0012003c8851032049c4df4005800e012c0068bf3047608cc18d878f195a14cc0108005084216643e34021800e012c0068a1f02622fcc11d823306361e3c656853306a606940a7862501ba0564206803f0aba143a006c04b001a0014693821f06de047401180090041003602a80070096003411b878f062a0c7410c80fa801b01540118031001a349a018c02300aa00c4006c21f001900c60298055000e012c1a0833b0266184c30680650a6617c42198449006201ca032c023001237240d740558096015400280598182349a02ac00700960154054878f062a0474099878d000e012c299831d0c22014c01180090be210cc288844902521a940868149029a07942be80d50229015600380530046002402a83191a4e056429e8233035e13d202ac0070096014c011800900b20cec29e821f00a9016600380590266047429e80070012008c02981af029217c40a68511015e056a02cc04b000e0d0429e821f1842014c011800900ab05240a0814680a71504003c04b000e0c6c5f98a1f0f1e08ec02984ab1811014e003804b00a600140608bf2805700ac42940538096001c5f9823b00aa287c31284450c4a08ec119831b195a014c0c0828e80ab012c0038a1f06361e3c5f98233016a0154060800480ab012c0038bf3046632b450f823b01ba0c6c3c786411d4e304465e8544809b095c026400780aa012c00384e3000901360028319009a0da202ac04b000e001406080070096349c0024021804205840b140078096001c054878f062a184c02a85650c4a06f202ac0090046001c054805500ca012c18a811d0f1e18443098625088a199c23981b7008e19ec072811b02b90156003878d0152012c3c78611046e03a45e782890012189418a8023023a0c7c18e86130cc606dc1d5827905d60c0c242867d19ba3c74117400780b2008c006821f1a4e008c02c8009000e037c08b8055083e028c08e84ed0a2203cc3a081728147008c02c800d043e012c1a040598146016401180ff023a00240258101026e029c0738dc91a4e17a411d810b051d039e233814d01fa039c2c88bd3015e045428a870713d503fe0258c20815f0354057811517a5028e02580590012189401180a31b92136c08781d1023a029c07f8146821f0cf41a08611063e0b7c23582a2814703c40a44059809600242ae805900ca16140c484d080b3012c2ae80590632147c61085e9009a043c3ed40599a1e32f4173855d009600247b58cc90176075428f80a302a6233c26f805882e726ac4538a31068a25fa0b2c68713e5058e2d286010b2213ac507400d800e00340b0cd611d39001e5268a4f14962f140038a4c80e301c4228415d904a21340bc883282b727cc50b82c71ee228da0a6c8491456282c0678db08137036c05b809b07d105264e78819136a26fc4e38f7f139505060a081e503f229020a3c3e5039209f20a0c6a3109903c60788466822f259450988d11c16266a086c825109a041e4198179109102c6127818b05c9029e40c87e1104a1f5c24c88448097029c02581ad016103964f68a4d149628f42e78f30816302c41368b248097029c02580b104da0dc401b862504e6130c22240cf9416145451e40b180960dc4011800901ca150401f868f01be02c40e481e5019e0152072c371006e012c0538023066a09b4004842d0cc6132c2ce868f1d4e037c26d80b501e1037e4ec89cf02b6274a05bc8450fae037c60c40a786e209b4053833f006e35640258273063a08647ae40a784da35640258371006e008c004833f063e01940d380b10c1a184c13b8273016e053433e854700aa041c16387df05e2273c05380e4820f033c2bc819903ca2762067ca3d14863b3450340b78c1a184c666867d0ad207fc05e83d3070d02c640787e1100a2064705885080cb1614687855d019e338a025c27306e200dc0328dd31eba0a2c02580b1066a0582058c27304da01941b88037067e012c7ae82891ba60af40488611012a06ea025c371009609cc1368065057a02dc05d8c47008e00dc083837b0c4a02c2083c02304da01941398f5d00960dc415e80b701763884144800907a6047404280371a1e029403ac0db033a03fc03a40db90fa3b6c43a40a5910a264c4e380cd184d012e136833f06e200dc025831f0c1a184c0d8404b84da019419f86110c1a0c2c1398f5d04f60af47108dd306e200dc0118009022e041c0b9867b01b617c4297804b0a1a170c2e680a50213221440c89c7137e0d7c4e540a588ce07ec05285f301be045407f810d0a2a0422086c47b136e222c4ca816913d1036e233860d061609ec288844101c216440a480a5021a1d042d1839701be151c0e2804101fe0fdc326822d0282173406d816302ca17cc50481151f6e049c397410d814a037c07f85790213268c1cc8970820f0dc401b827300ca09b415e833f0c1a3d74004815d0cf6157417640a586fa0432032c065014a041c1b8803709b615940d881090cf904de0e188c881e3080c02d40b18aca19f2052c26d06e200dc19f831f0c1a184c0d8806584c209b41b8803700ca32b418d8d59014a02c4098805d036a0582057c8cb015e2392052c26d00ca356418d8371006e008c00480a50d1d039e46580af91a205e447140a583a2016c1cb838f0216) (ReplayFast.packedGroup 6 0x1504029411d8a06337a034c61b00d1045627d82c681ef0e7c08a40f185aa37d407b403183c60fa40188e80819b04d45078a4b019a001449780f11ca214fc71440cd800a24bc09a80f1023a274c4538a4103c6283c06689ab1832377c0e7839712fe059c5a8413783be30040ce413388ae3caa066c137023a274c066897f000a24bc63e821f1db503360668005026624ba066c543023a274c09b8005125e31f410f8ed5019a29641cb8d0f019a29644f7811d13a6295c3138a41097e051e1cb86490c8e151c2e6857b07c217da0a0cc7d043e3b5209bc005125e292c39c8c7c819b033463e811d13a60e7c67b821f026e0bac13d829f056e239209bc11d1122274a03acd37051a31b402f8595014618341c88d6f096a0f645f2807480df0a34636805f0b2a396c25a806f17ca012208ec005125e04d4453811d12fe37844264135819a150429e8a0f148228c46ec884c809f152c73c804f0c6d0476066811d0236323c4d5411d823a39d47708a0e82670c3c453832f024a2132098cc2d033904a610f80d386020ada067ce670b6d0336002892e81830ecc058c3731a5d01a6311861f130d009e43a812f12c900662a082d4801700140eb40018236002c1df83bb077a0064000826307e2156c0af82ec80030dcc639801900160ef41dd8001019e1e7c0a580d30b1210d428f853f019a02c472b400182360dcc00583bf07760ef400c800518e6009c03480d3027203040948bdd000209e2060c0c105a904a62ad84350a3e3a24001406981a6156c0af84350a3e141429f873f080e342a013c373029500660058005023600640138541026a01a46e9811b00160eec1df80c5010617b4263406980fa01fc1df837304c6064439983d50e6100a623a878480171e6c0f783731a5e00a409480051a9e04e47c584b102360fd417f83f100d2118425a800b00a60b545918b09126e23b41138a50801709446c7800b000500a6002802906e634bc00c823d004e353c37981350a7e2c240298746825318a41b98d2f023604a4309861105bd04a61b986291e2e0d92093c0e51165046e1b983b307ea09747964109821213844b2851512e101661dc805900d5045e6a88611002504562e88f2b0c7a148c14d41138b9e0322087c227000a23d2084c4e1100900f6563838e80030dcc58a8b110c9e0004161834304de2c2401e8e0c82033bd43f040ff94463d045ef8a4281fb0b8c15a40fb8fc2209409c82d5013e10c43eb40f3915204bc50940f1941e04bc45340e9864234dc06a8d51078a0154073c59902ee017417180950165039642d81250fc103860b4891c81bf05a468f40cf8646033a06dc3211a6d035619083c91a6d033e118824c80af0b3c02b40cd8a3e034c2ad8435028a3a2430984208067118c01940b987d609a405940b78ece168a057c3b906a6077479a82130c8d016602c83ea801b20bc1a44009801a00244cc40ad851a02cc04b8093014601f413583ad10c60f2c01084610b8d01b6185821f00d902a6017818480a7001402980ae80f30f4431380210c8a2b2c2b083ce80a7001402980c700f202a4741812f1bea2782054cdf5120501e642e80b9111101b669b805b98463882029c005014e014c02d85bb03d9016e054805a80a7014c053875f019a02b474180c70b3e18b46fa87d500da17f4313856d0a7201e422b8edd17bd02b602980b7018e107c20d8e830ebe088c115829d0b62033c31686311bea39244478125024202b4036c06d0c6102b62b685390a3601e436a816918ea194469a80ad0505033e1a68e82819b02a402940c187aa0c9205bc05310521f247414053818e18b430d805280b70f5402d80c6816b37d449040a987aa02a2058c04315be1142057c7891d0624243f485171a8d02a61928e82814f0014053862d0bfe186c30e895f1bb621ca053c5530c59029618382ff050a034a051c599096501861c280608137063416e407580fe0812039c0ed056101ae14685951c89019671080b3125a01f404a805906920b24308805d02ee354202dc41f12250166146805f072231b425a848a80ab0a3400140539206107c485404f8b9a354a026c3bf1c7612dc1e884ff0041012e2b28f4a808b044c7534037995631dc10440239076115c41240218bc61784069400d8a322852004c5171019001e503841f13d500160038cad063600240548d27046608ec2108005087201743e34005800e0024693823306360dc461080a9000a003429d80b4801b001c00480211a4e08ec1b880a90636189c1e48f27034604441b34009800a150c01b8625000e0c6c6568005001208dc2ea8d59001a111404b804f057a0aec17d8485070e19141e681b31a4611f2006c53b051a1902004c0230012001429f853b0212001c01b80450046001429f8009001a001c1368a1e808b008c00280070a7e00246ac800d801a14ec719810b1b7e0612006c39700b605b2003c0050a86001c006803706e218a4026402186e20162006cd27006d001e003800d000a1e3c18a8237015207a42eb8097057619ec2488d2300890036002853b000a008c006821f0a7e0082006cd27001900860108d6101f901160808625001202c42ac864703d20f4c16c804504f1008642480cf01c1001e002853b00120084002853f046e0dc4011804b000e02dc06d812700d5012e052809b00ea00c61758eba8043)))) (q (q (ReplayFast.packedGroup 6 0xf624984f1085207f401e83c7071d038e74a8b6f094e0e9418683e307ca357460580e303720402086c167039d041e4df805380a607b2025c1070096285c4df813505e23d3400c404b9a1e0e5c0838f89137d00763128f4b182e0ee4025803f04a615a40c28eed0039041e0028911020e069c1138a0a820f0014488811b12ca3b5c5054075835a01d2081c1ad186d04060d68dee81f706b42c54015835a0052076c1ad0cb1031e0d6865281432a1c00c407b88ea0362037c06f00f328dc03c800500f6246a03cc059145228844f3813d13f501be03c806e80f700142a180f11d0501e617b86310a2637d44fc406f814200ac046807900de2684312807b0772031c5118f350c8e151c2e6854313d2034625f857b03b617dc1758724815f189c19080ae818f01ec5118005113602643b185470032053c615409982da006203dc3b90b7625b418684a100f501be037808c80f705cc00c406f861e0cbc4fe812b0031015e1dc805700dd01e601580a1011a031c068821f01da2684187832f138e034410f80ed134203ec13d8101057a01e404c889b025e27f203cc0d1043e271c51580ed134203ec13d8101057a088c11589e902823b6c69a839d12da040c03c807b113501e60d680850f421e940c6809102de01e43448a230ca612fc20d848682031e94175830317a225b403c8a231f06226c2a18f1f13d103ee07689a10f4a0adc15d82eb060603ec51180791db625b207dcf1f1f0627a404c889a81db28ac06680ad13d205e44fe40d198fa03b414689a0818f028404680c701a103b663e8d5d13423c944b640d1946a28ac4fe8e2d1cbe27a42a1889a80f7049403d40c7946a031c13d8bc50199031e10f8a35019a173c76785f481533a3c4fe40a1805602a405088db138e031c0468a2b1e1a0f24565865b11b5028601580a9018e0234050882901a2173478d89c281a303441e48aca81a320a406840c7811a031c46d80bd817a28aa063c08d018e20a407640c791ae230418780c7065e18c427288cc8153023401580a9145603b66fa8a2681a3372c4b440a98152067c46d80bd844e358406640a986e6189c0b880a911b62b644d040a9905202866fa88d8811b001448e808d0c36245a046c0050c5a2472015c02b14710166140862c805737d45194023831a057c15c8087036d00760c38185003602a200cc019000a053400e82d51dca043403d88190056214438b88490602175415b827b099a173408e80d0803b007401585430a7a008a00ec01d04f600ac4288d2d1091007603d8819003204a403d881900322124180802b10a220cc002814d1c5a2094199872305a900660028101000a05340d9802b000a0534004803f036900260158005003214fc2a08539004600243f0816305aa04e407d815f017a02fc05080ed08e2007458b8b0d052a0a7c58940098a821f5c03d8819000a053441982d5191e00240608e691009006602c80050031016610f800506660532015c849019a00140a6802b10aa01ec40c87171a6635843f0821f1cd60114419809302f2209202bc3b900b20a347228c6d01220e440e98020805706b44298005029a18cc03d8713019a00ac73185910c3e3c0c2d78de91a66015c2fa407b820e070c2a18849000a05343eb807b104a3b24419407b8a7e0f7c002814d020e1f5c0e4807b07d20b140e18477108a076441982d51cbe023474041d9820e2144002814d109207643f0810105e2064415387d70f8e00220ecc849020e214408980cc83a32b5c6b3872a820f03340e88107104907460e880090a861f5c002814d1d1e20ca0e8c54310661f5c002814d10923b8c3f0806d9bb601b472f41c9903201ec1f241c3904a21244288ecd106507064828867010e22ca0d6c1ad0c5a186c38641bd9aa20a341948391079a055a006c2c9051a00320d6c1ad0f46352c3cb41ad835a14f439741ad835a00143ab41ad9d521e5a062c2d71125022e668808a818706b405a40818102020c06180c51f0d06ee76580b481530eb4054839081c3038447e41b18e821eca019c083006503660d8888a80f7036403d41b79186216c45980e5184e236a0dac2d50665069e4888c7d133503fe07f89ea829f06d44fe413b860e3cba022c1a70c4a0f6408e85e30909009631284db027615940128f5b1c5e3cd432481d5086610d4262853b029e11bc2de8044836b20ec28a8a22836731f4004408b8726022c1c841b1904a24144f482db132906be0028152835b323c0c44147897e051c1f141a7817e03142f0811c81370b041038d788013203c002809b0c621504004409b8f96053404d8e82834b152c31e4075874a3bec1f282f300e9058653a816082a7054c49941a3824a3c4203ac30d1d2a2dbc6ae8c0b094e06e46f7406f80ea01ba0cac4c101b502d605a8926832730f42f984790b41064611382f1055a0ccc0ca8e1483170abc1f489d88313268c00288fb026a3bcc40641838fc222cc09588d082fb126c49941739bae226a0abc02102ad05b648e889b1bc225b2087c10f117905360a680530fdd049e45988d1024e3942011c02310a1058e4128a710fad05861a4838c821f043c4bb415f85aa142a0aec5610745054e0a983d50c5a1f0c49a415b850e0ed41c8415982ce3c8a0a9c5830c6105363f287e71b3a18c43f74149812a0ae209aca070c5a186c50040538a7e) (q (ReplayFast.packedGroup 6 0x49a013c053004d019e0298066819b014c066420980a62542103c0530a55039602980e4840b014c732420380a63d0a003c053000d059602981648113014c044407780a601da100c05310ad07fe029875883fb014c3a941fb80a61d0a0fcc053132507de02989ca83eb014c4ec41f380a627920f8c05312ad07be02988ca83db014c48241e980a626d20f3c05313e5077602989ea83b3014c3c041d380a6222a0e7c053113d073602988aa8397014c42d41c980a622a20e3c0531201070e02988fc837b014c47a41b980a624420dbc05313ad06d602989828367014c4a641b180a625920d6c05311a1069e02988ea8343014c46f419f80a623220cbc05311d906560298a468327014c4b8418d80a6276a0c3c05314bd061602989f482e7014c4d9417180a629220b7c053130d05b60298a1882c7014c4d7415b80a626520abc0531185054602989b0829f014c4a0414d80a6266a0a2c0530ef104f602987748273014c49b412980a622f208bc05313090416029888481ff014c43e40fb80a622b207cc053116503ce0298a5c81d7014c43340e380a621d206ec053112503160298a168157014c3c9401d80a601c452e80eb0012038c4d780f31152284c00e834b13050076029801d018a290c07189af01d6002407988a902d21efc60f85471d1e147c0eb8c89015639d411a80dd0289031602980eb001203cc45480e3018a26ba079c05301d61504521807114ba39c452d854313e206647c7801881d7002c029801d01d614f400c88a9024a377c060898281d7014c29e80ea803b014c00281d711d201e411380e3003903ae00281d701e6323c4d740e3800a014c08d80f880e3014c03880e300a603ac2a889d680e3014c068807100f103ae029800503ae03ac07d83c906420e3c0b380d1115203fc52181e3039e284a07fc0fb0b7603aa07ec3c90a72189c129838681f7014c00280f983ae034445489831cd2284a075c05301c726bc00281d701a222a47478a1281b3376404640d18a82014c521800503ae284c7bd8018818b00140eb8361003100b60298937005a054a05ec5650011004e30a82c90026280c009828d0a6902a634f8008814f26144c18f3312ad01e605e8019000a24ac05488a3024a03144e781df00f202a400c80051256228c09280a6817b001449580a9114602f400c4017802e11fa062c0c50152228a062c005003224ac09280bd000a24ac08d80a6817b0494774407980f20f92054c541147a02a442440b781ce004a054ca0b000a3dec49540a7991e269204cc5390011024668180db051a06540d4842a811b14f4004406f8a96016629d8008805b17440eb400980a600244f48a2b005a28ac3a080cc805b107c4fe402b8ba60332004c543005a00ac0048059005500b603783d5000a2474037802d138e226c09281df11e226846f0896d00fb1ee40ac879080f305640cb40638122038a015c02d00560014031898b110223fc03c8c8e80c701bc03e800500c6217c0f1802b11e223e2031c07d0056018c03781e311e22684761899680fb001405a802b03120c3c44b8ddb13ed01e60928814805701e4015802d00fa271c6e5894480fb01bc03e83a51b963064511407d814e25b203cc02b10e2372c44d402b8056018e029889a805700b402989c700a6288c046805300c601e404c88db03c600ac190807d14560f941cb838f071a059c13d81a31ef220e204cc02d138e050c511407d83c6336406d40638c6601ba016c053000a247444d802d01522682016c063005a01f4138802a80fb018c01683b301b628d4002891d146e174403e406391b6001405e891c805b00140298098801f166c0168291064e018c0078eac815f26cc4d885d1135d02561cf81408123187c2c88e1f1d2a377c1d2897307ca3bec08285dd0bb6054407d40838b26064a03ace0700e901f66b2827b05aa033a038c00503ae014c07988a900e2006405b822711d209c46f0898280e301c403dc053142501c600281d700a6290c4eb88a901e6078c75c800503ae014c64781cf1e5226ba031c327087500d6146806305760fac1818239006a045c04181bc806b0a3403182bb04720fac181807f0069018e03e8091012a06f401ac17702ea055a014c0b519ee0622012c0170e49007663e89ae802f15441dc84970a8a3d2c2a380230772125c68b8b790c4a071c094801d180e076c029863303e202bc1ff8017048603fc0ad8167034203f4219853100de144460f8a171f022792011c02300a600641f686f906e6076c0028625008a345c24b8d0f0c9207c42e68547004a00a401a8edf00a63b2c06889851bc222aa01ac153016a378c482402980a6001416a40258032076c00280251446062405a82db113d009600281db01b2006416a80250a2a03144cd402585aa3e044d888ab184e28da011c1db00a6001431281cd06aa05c4012853903e607d40008d0f03ce036439880a5048201f40114025839a014c06680f9006a00a420b81b1039a03e401a802500c60112014c0250052020c2868071008900a6312817103b6014c0028029008a07c4075807a805301f4014403580a6113c2248441006a011403e8083005100d6029800503e203ac09c82d502be29cc58e8b1b163e00d41ab413b934a089c47e41298c9212ec323411d85fa0c142b183d8804304ec010403b80760cca080c1cb0c5d) (ReplayFast.packedGroup 6 0x150c006806502ba06540f3845700fe045c1908f05072501fe0f3845700f2164c31081a90c0a1cf2006c54302ba019403c800d0016174403f8f7503b901fe00585d100f22ca42a5839107260e5c190863b0c42029a006c15d00f201941468d5101020e44015861106360c841cb800d01060694077406580fe059c0ba8177016e03a4180854303ba05a4005828d00ca039c1f5882f02920b8c16485c9001a08fc205823102c20fcc0458e0281d3057c05b854303ba01e40b3815d01de0614074800a8353181c26b80c4816f06a40b3807f02ba35340c28453016e002a0d4c16702ba150c2a5818b983e07ca0c2c4571a9a05a67a3813482bf0014041415d82e205b40028083029f3dec00c411d9aee031207ac4850b2e17342e78ebf03e903be0b881f700c6064a057c12b03121454729409f83ae08340588541029e14fc077809f072e02bc1fc81db02ba0672057c1d706e6046c1f981db0475027e0778541029e02c400c81d70002046c6f0816a8003027c0778001015d027e077853f013e08340eb80250ec608da077c005016214fc2a0809f041a057c07a818b07f1000629f80010a8202c40eb811d01de057c0b4816b821e0cca0b4c0b10a8203bc122815f8a8202c40028216823b02c42a08019041a027c0a7811d01ea076c000800503ae057c0b4815d9bbe04a404381f0823b000400281d70b1a14441fc8397023a378472981b0829f001407581d7029603fc08d823c8297075c64740b1841a052c0a7800101620ecc1cb8005026202be0eb8c8f065e05cc05785ff0c71053e106814b000a04c40eb80719bbe0cbc1998237022e05bc301830b0bfe087c0e880708297001409881d70a7e09c401282368263150401b409f800a04c42a08037041a027c1b982450a8e075c2bf83f9191e0e5c0a787251bee05ba098c55d000a027c1b9854702960e5c098814b072e01e42a381d71bee37ec0cb414b841a15fc1fc4131827230740de409f8a7e052c1068c730a8e00141fa8397026207fc0d4815d000a04e4064809f03822ba431d802d0c4205aa098c20d07ea0e5c639854703ae090c1208df7032e061407d80870261090e2bf879e8483158422e423b991e055c0ad878701fd08de0db832e841b08342a0823b0a7e09041808541060e027c11b800506020c1c04f8f8b048609160eb8dde848707c4043815e848300140eb80eb1f1608f66ef80e2847708341808541000a03e40e581ad1d1e15440ab4237860200142a082178382057a10acddf022d083618082eb000a03341068079042a34cc0cb421580f234cc79081a6841b04e4790815283af00142a080f083170e5c08e417d85d60c040c5416b800206f20b4c037007303ac29f8038823b01340e3811d0272085c0a9411d8ec606f404c80eb1a7a0ee46e081c2809b00dc07c81531b0200dc07c815305e201340e082a904f60e5c69e8139073e0e940e18d630379013629f803701f203ac05a81e31c2a054a01cc1c101e2067201bc0eb053a020c06481c302a608d40f68039038e013408e8037016a12fc10c81b8806f16c404c8169019a0b4c0de86271d6a19141cb85cd06fe0e0401b86030bfe16ba08ec0c902a608d40f680eb0072071c2a381030aba02d2026c1d702a608d40f680cd02fa165c04c8214807308d401c81ed0192054c04c80b50c4a02f41064039819208d40f68083038603ac0b48237037218947a381d7007207fc064804d037a020c0e180230c4a04740b583f8846f08cc11ac08303860324075823500b206e43128169183e151c3b1864902d606f211ac53f00b2071c05a8083038603ac0788dc2846714842a242318a4215aa004c537001108be232800882ff05fc004422988d600220c0c181001105ee0bd80088443136c00440fd81aa03f2045cd65011503a668180e882030fbc08040e780fe039a10cc0191b3a3512041c0830a76020c29f80b50372367410c405180a2033210cc0090372135c10c80f109d108662a180828207078c6f1408382a607b4081800b010601e2081c10303fb033403c82030e81040e06480cd015a110c03c40c982a601e4081800b005a0322081c13900f20a740fe80cd0c3e16442e98f030b5e37a41eb81030be9085679880b4838b04e4091c54b1bd20332081c2cf038a085408140e180b2033403c81b9043202d46b087410452088420e8d9d0372135c0e185210b6211dc0fe8db10a8603ac07081eb024634ac2a4845b002908660a9800b043208762e780cc84330a7410482190015086e25f81ec84330bbc06642179cc6033210ac397073e3a540e180db0379020e06685cf010506ee0dd80530169056672e81591831084e6ef81f08423001407541c9800a04e204ac09501fd067e0e581e3033d06de187830d029d06d62e685b6833707b411381ee82c70cb409c40f3872e0c841c983e302ce0414100819a81a304d40838c1901b901ee0f981ed1ef60772038ce21001500766ef81b0801701ec06881c9003a002c0da401d800a01c400e80d1036e072407981d70faa063c0b1807d0031002e734800a80a7014c78440a780a6029a03cc05300f100ae029802a815f014c057413b80a604ea025c0530095070602981c08143014c050401980a600620ddc0530375038602980e0821f014c087417d80a605f20c1c0530305062e029818a82bf014c0af412780a6))) (q (q (ReplayFast.packedGroup 6 0x35441468efd0102042c023801380ba000a007c06300220c846a8828d1dfa0204006800f003600bc0c08013013a02fc073401380c60204008800f0642354408c80db06b60a3404984c1012211842e384b91aad003e146800d0026003c05180d680270034190828d01b60d74009805d011e09cc0244011802201a4066401180c601e40088e21043e03d2008c05f006600441cb800d00c60a340028073010618442e285cd014a18e4053816c80bf00cc0068063051a02cc1f581010c5e218c0ea826704ca300c0504033801a018c05c801f851a0e34193832918da017c25a8391010202ec072817f003e025c019401f813a007c08f40e5851a0e341948c6d00be12d41c88b7717ca08bc02440bb851a0e34194839100be02ec0478b77045209aa031c06301c3002c03c811301990326078832e80c701e400681cd03ea018c0028083040a03140ac8e51032a14fc0b2406380f207d40c3811700c606ba055c0050191029e09780a6814b02ac0e64015804a005403b8117007208146ef4077802a00e41958067002a046c0d38015007207340fa8137003100560528015023601da00ac1ad039601dc01c80150b7606840cf810d1e4e01da00ac03901ca06b40fd832b032e049c19783330082180c188831300f2107400a80cd0d8e37a457a85ac815703ec0718075020900d629f803480ef01dc01c8ddf02d5029e6ef816e814b01dc01c8333044e01e2046c1f3025e074a03bc039065603c2035c603061617fc18681d102dd00e6002803901d601ac04480b480d702640eb81b91cfe14fc0354039807202340538139015602d405280e10afa016403b40e18272054c2b78f030199029605281b8815702d40918152814f06e42a88f4b016a151c052cd9d0af102360e3804d0a8e06e4075801901e2077c7b0819d016a14fc0e0408b9eee01e2038c30100e102260f0801880ff03140468019022a0d6201fc03f019901ee03681ed019a05e40dc406d81f20de429f80e080d7080c03c4061838e03ac0268547020500d60028029013201ac07581ed038e00dc02680f9006a151c178852903d62f7c09f81670386002c13d839100c20e4a035c079061a00a4035806d1bb6074a036c06b0ada357411380071d9a002a035c30d013215b4002802901ba041c05581f30322357419780070f92087c115812100163b6c2c984571bba0b3413d841b05560aea027c0c5000a054c01481cd03ce3b1c20f8078800f013c03c8029000e081406281651ca1001e014800703a607cc0f78e8f00da056a003c02900b6001c07a405b83963b240d64007844608ac10f80290b6203343a08179045a106c00380dd015602647a780c70d560a0c748814d00b601aa027c1e90052041403c8ec9020d00a604685430a8200940148005009e0064044807f00f602d2044c107026a03140f28de280f7006403f82cb031101de07780b4809f1504002854300f60062014c0050a82023403b804f0a9600940c481f7073e02d401483e3028231f414f81a080ef151c3128649072e0014046854300ee006403f8c1b020d01fe00c80051bb2071c077821880ef150401281f7031202d40ca8d8102820682027c541011a05c40b6800500fe04e201fc00b01120bba012c00d000a02340108541007e01dc03c808b014a029c02780250b49013e301804f021d029e04580050a8601e40538202821f04e4113816281eb358406640a58a8201e403b80a5016903be10d8152804b089c01240e9800a071a073c11f1f0d01de2a080e7001a150c03b40e7801a00840cb808d0342083c00687de814f0034195808d09ae02940f781831de1013e2c785fb009d0296113833302560062045c0cd018a00840b6861f0a8204d4046802102da152c6e8407f9bb20062032c1931ee60062012c08d000a054c05a81c50043023400680350a82019401f808b08a6008430885c904f603a40068541007e114c30885c30bc218940328f350a8600942b480a4804300840458453001a00d40668541000a019401f85c9075e0e341c980790b1e0e5c0b380a70a8607f407385288043003401a80650042150c13d807e80430d4c53a8625001a150401f83b9004238f2045c08b001a00d42a080050c4a019429385471e6a14b40b38391072e150c0fe80cd00f2164405380e79cfa039c0d940e98a8601fa045c5430115039e03c80cd01d23584073810f19aa03e2074c11702a6081c6ae40e787ce15cc5e940a7834234cc05a408b801a00d429385470c4a3cd413d806500ff0334002807903fa39f4094810f022e2f340d9403589ae00d2032c00d1e4e05ec0b38eb70a8e307c01ac04b03590036006803500ca3c9c0b3817b1e4a09ec2a1807f0b9a3a4c2a3808a80cb150c2a0800d00ca0ee41cb8035000a020c0468079014e07c40f9830d09ae1bf406640a788ae029c0fa81f7020e107c24040a7814e02de0038764814f115c61e821d023a059406283e50ae236ba032c00d00ca150c00b408b983e3d140f94065801a345c03c80350b26019413d81b480ff01e4266803480cb01e401a8593001a0e441c6816702f6183403287230c92191c2a385cd0e42062a032c00d05d60e440bd8b7900f200d417d8303019a150c07a811303cd00d60068035001500362a0808d02ba0194006807f051a35441c88611072e34ec0ca85cd034901fe03c800b0b26) (ReplayFast.packedGroup 6 0x540a840098012003c0198029005d003e019832b00520024100802d191e07e400180d5002100260148033006a003c0048003003900260078035001200cc01480311cbe03ea018c029001e00cc63e800900ea397c199802700ee03fa007c035001200a4019821f001e005419580311d1e04ec0ab403181f603fc2d981ca801f00d401980290006003c04a80fa801f00cc01a80030012003c0978ddb1d1e181401f815a801f00cc01a80090a7e04bc0018029065600c40074035800e00ca004c02d001200d410f8037000202b400a4037801200cc01480dd000606b40c88078806b00d4004803300520374016803702da000c0d6833307c6050c0df8125075200ec1f440379aba06c406a8ee7035900d60048033005a0bac17881ad000603547108ebd03610026019832b005203740a6804518fa05b410f803505d60bc40d6800919063a4201ac3e31f060e5c6878134806700a410880e9000a00a401b80f91c2a077c00c402d805200b40028001006600dc01e8039038500ce003802d805200b400281c7040200cc64781f8805b00a402180490066010401a8005005900d60e4803500520e7c31e8547000a0132020c00b0096013c2e88040809f3a3c0b94041825e0ccc027839f074e04f46ed8ec71e9e1ac40678603008216d420085df01da1a2c3568d730bfe34fc5628636809f18e42ff8dda8097002c07d80ff03a603dc02c4043808601260b68033029a0014022c107005203740c781b88087002c01480430ba20114019813d01fe00140e18ddb057e397c7638f4f0c0a0c4402480cf0082106406385f70d56026a024c4eb065e180c1d840458052010c02281051d1e03a2022c00b0ba20e7c3958f2b026618f42ff84530a8e28940b380a88087002c0c680fb008605cc3d681971d1e02aa021c18d0006065c1788087027e09ec021816f1cd236047b6813880870c846c083971c9e0e547628138807b00140364035800a070a019c003002900be08381051d1e00540fc40238182000a00ecc7d057e0cca007c0530185002602c8000800f001c00c8009003a0094007401d803a0064004812b1ca63dcc28a8109002a073c03e80c103ed007600c8009001f0b2c05740098032001409a800901e20374647814d0346059c793801c8013150c00040078a7e0006002800702a600042b6807f000e0314002815300123a3c0e64007801e001c004802f01c2008c6e38045060a0fe41cb8c7d190a33da017c005037207b4000802f0002001401a81ec801f0014000800f02a607b401980358416337a019c00502a607b40dc8001005f151c6ce8198802f00cc062400f801200f40234007805e003c0148007001200141008c8e801f00042b68625009e00a400780dd01a23e0c0f18397025a3cc2007c007029e0002003c0010052005a000c001032a343c1cb8099000a054c004854101be0732000c001000e02c40074007800e002c007809900f200d4017c029000a07b4004808d191d003e003800b016e01e2000c00700160014000802f001e01e2017c009005e010c023cc8f000a060a021c02f0132002c004827f1a6a257410e8bdb0b7207640f484590736350470a82250d3500be0028099001607b422b800906f2082410e85b8801f02d476c81a0800f001400780070169003e0078541000a00dc003c00f005e0a74003402f800a003c0178131016900be004814b001e371c0118045026a0c141fd837300c9003e0078001805e00040d0803d8012012c019c2cb003100066f2800906f20002017c005013e02d2007c00f00120014010c07b00f1003e0148009000a01e463e819b044e016a004c009002a003a00bc00502a601840f6400f800a070c00b8189001e00646ec814c802f00242a08005029a03fc0e181570276397a007c15b0012055c00281c3001e06dc09d832c801f02640a88189097e051431380cb03f236047ac839700650026010800902b6002c007818902a212fc028400f82a2026422b800e8013005c0068005001600bc00480f11e4a09ec1e480050106189406780338b9a02f43264009801a0014041800b005e02643128033007a00242298eb3008608f46ef81170366055411080bd1cdd010e006800500ce003e39380cc8013003404c803d000a020c312800f00ce080401380bd1aba087c1108009028e19241758389056d003e312800d000a020c00e800f020a06cc1868221017a0cc4004821f0c92059c1c48ec11a7d003e6ef80e31cba088405e800e805f00bc0068232807b00140dd403588ae153a019c08d042500be00680fd001600bc22b8cbd0b9a30f403c402f83ce00d40f84021853a001401e8083005e00842b6800680430084019403f9de201e201ec14d02b601e40bc80cc8067001406a808300f23ddc10f8e2105d605f40198ddf03e23c7c0c9403380a63c7c046402f9b8e015a00dc0671d35004e0018e8b000600fc13d80d28023377c0d9400f82ce0022001c06300060fac059826500c6000c1f5828d00223bf4059800f00aa094464c400f80c6000c05980110642354408882390025000e0318011051a036c0068085001e006c6108003012e023c02482eb01e5000e00680630022006c00783211aa20a3477e8eaf002604440018c99005e024c01980a11a3a00f2019c25b04aa3882017c043047e0282009c28d1dfa0204009401b8642)) (q (ReplayFast.packedGroup 3 0x9c01586210c6e18e40378397011a007c25f8db307d5006e0038003002a0304038400b800e0034001801501820cac004800b00d6032200bc29d002a005c00cc013029a003472f80fe802f0cac09d8013801a0cac0788c8e801b0064009800d002e05342a080d90311005e6ea801300060c0473582b704f633dc1cb81ab07f1004e045802500f2089c0238156802302240ce400f813e000a004c009030e00140038152801318cc00480150046045c0128013043e001400d8152801306bc00b8150800700240d7800f005200240e681f5040a323c0a88003000214fc0ca8e5d02ce3c9c10a400f805200240d78205191e) (ReplayFast.packedGroup 2 0x140018001002a00840e14001800602ac00180050002150c11a4003802e004c00381570006003c0c4800d01fe0afc00c821f1cd60214008400780060054060800f001a001c09a81cf1cd2064a003c00d00060054060832b0012001c005801b064a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24183 : (runProg 6 (evenMask 217) (s24183,get4 s24183 0) p24183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h100 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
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
  have good : Claims4 f s24183 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4809 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R (R Z5769 u106 106) u115 115),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u1 Z1666 1),(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4983,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z6782,Z1044,Z1044⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3427⟩,⟨⟨(R u1 Z389 1),(R Z5350 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),Z7077,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u107 Z2234 107),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z644,(R Z5502 u115 115),Z644,Z644⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7491 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2485,(R Z4545 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4854 u76 76) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,(R Z5820 u120 120),Z871,Z871⟩,Z1732,(R u57 Z3031 57)⟩,⟨⟨Z298,Z5041,Z298,Z298⟩,⟨Z1079,Z6858,Z1079,Z1079⟩,(R u7 Z1993 7),Z3503⟩,⟨⟨Z446,(R Z5398 u115 115),Z446,Z446⟩,⟨(R u121 Z1274 121),(R Z7133 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2295,Z4060⟩,⟨⟨Z680,(R Z5564 u124 124),Z680,Z680⟩,⟨Z1558,Z7701,Z1558,Z1558⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4641 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4885 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R (R Z5845 u115 115) u124 124),Z932,Z932⟩,(R u116 (R u100 Z1852 100) 116),Z3255⟩,⟨⟨(R u71 Z324 71),Z5227,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z6898,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2050,Z3645⟩,⟨⟨Z493,(R Z5429 u124 124),Z493,Z493⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7228 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u126 (R u110 Z2390 110) 126),Z4228⟩,⟨⟨(R u7 Z722 7),(R Z5616 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1588,Z7788,Z1588,Z1588⟩,Z2761,(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6713,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z1900,Z3352⟩,⟨⟨(R u7 Z341 7),Z5297,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z6992 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2126 121),Z3757⟩,⟨⟨Z564,(R Z5469 u106 106),Z564,Z564⟩,⟨Z1386,Z7407,Z1386,Z1386⟩,Z2435,(R Z4330 u106 106)⟩,⟨⟨Z771,(R (R Z5712 u106 106) u115 115),Z771,Z771⟩,Z1614,Z2865,(R (R Z4782 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4813 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5773 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u65 Z1695 65),(R u121 Z2955 121)⟩,⟨⟨Z268,(R Z5002 u106 106),Z268,Z268⟩,⟨Z1053,(R Z6796 u28 28),Z1053,Z1053⟩,Z1951,Z3445⟩,⟨⟨(R u65 Z415 65),(R (R Z5376 u106 106) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R Z7085 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u107 Z2238 107),(R (R Z4028 u76 76) u114 114)⟩,⟨⟨Z650,(R Z5511 u106 106),Z650,Z650⟩,⟨Z1487,Z7538,Z1487,Z1487⟩,(R u110 Z2495 110),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4860 u76 76) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,(R (R Z5825 u114 114) u120 120),Z883,Z883⟩,(R (R Z1787 u36 36) u43 43),(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z308 7),(R Z5052 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6886,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u71 Z2007 71),Z3519⟩,⟨⟨Z455,Z5402,Z455,Z455⟩,⟨(R u121 Z1280 121),Z7188,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4102 u115 115)⟩,⟨⟨Z689,(R (R Z5578 u115 115) u120 120),Z689,Z689⟩,⟨Z1563,(R Z7736 u28 28),Z1563,Z1563⟩,Z2629,(R Z4655 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z5852 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u116 (R u100 Z1858 100) 116),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z5245 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z6907 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2058,Z3663⟩,⟨⟨(R Z518 u43 43),(R Z5437 u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1358,(R Z7250 u28 28),Z1358,Z1358⟩,Z2403,Z4252⟩,⟨⟨(R u71 Z736 71),(R Z5632 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1592,Z7820,Z1592,Z1592⟩,(R (R Z2770 u118 118) u125 125),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4951,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6727,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z1909,Z3359⟩,⟨⟨(R u71 Z361 71),(R Z5308 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R Z7000 u28 28),Z1177,Z1177⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3866⟩,⟨⟨Z609,(R Z5482 u114 114),Z609,Z609⟩,⟨Z1391,Z7440,Z1391,Z1391⟩,(R u107 Z2446 107),(R Z4346 u114 114)⟩,⟨⟨Z780,(R Z5730 u124 124),Z780,Z780⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2874 u115 115) u120 120),(R (R Z4793 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4825 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5782 u106 106) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u65 Z1703 65),(R u121 Z2962 121)⟩,⟨⟨Z287,(R Z5017 u106 106),Z287,Z287⟩,⟨Z1067,(R Z6839 u28 28),Z1067,Z1067⟩,(R Z1973 u118 118),Z3470⟩,⟨⟨(R u65 Z424 65),(R (R Z5380 u106 106) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R Z7097 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2242,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨Z654,(R Z5516 u115 115),Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7593 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2509 57),(R (R Z4572 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4865 u76 76) u106 106) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R (R Z5830 u115 115) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1791 u43 43),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z315 7),Z5201,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,Z6890,Z1105,Z1105⟩,(R u71 Z2016 71),Z3546⟩,⟨⟨Z472,(R Z5413 u124 124),Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7193,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2332,(R Z4116 u124 124)⟩,⟨⟨Z705,(R (R Z5584 u120 120) u124 124),Z705,Z705⟩,⟨Z1579,(R Z7743 u28 28),Z1579,Z1579⟩,Z2719,(R (R Z4686 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4899 u76 76) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R Z5862 u114 114) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u100 Z1866 100),Z3319⟩,⟨⟨(R u71 Z332 71),(R (R Z5275 u106 106) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z6913,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u100 Z2074 100),Z3691⟩,⟨⟨Z547,Z5457,Z547,Z547⟩,⟨(R (R Z1363 u28 28) u155 155),Z7267,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2411,(R Z4294 u115 115)⟩,⟨⟨(R u71 Z745 71),(R Z5642 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1598,Z2827,(R (R Z4745 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4958,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1013 84),Z6737,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1921,Z3384⟩,⟨⟨(R u71 Z365 71),Z5320,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,(R Z7043 u28 28),Z1197,Z1197⟩,(R u107 Z2220 107),(R Z3974 u76 76)⟩,⟨⟨Z624,(R Z5492 u124 124),Z624,Z624⟩,⟨(R u84 Z1422 84),(R Z7449 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2461,(R Z4364 u124 124)⟩,⟨⟨Z798,(R Z5748 u124 124),Z798,Z798⟩,Z1649,Z2888,(R Z4798 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4836 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5788 u106 106) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1717,(R u57 Z3019 57)⟩,⟨⟨Z293,(R Z5031 u115 115),Z293,Z293⟩,⟨Z1074,(R Z6847 u28 28),Z1074,Z1074⟩,(R u7 Z1986 7),Z3495⟩,⟨⟨(R u65 Z431 65),Z5393,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z7128 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2261,(R Z4046 u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5544 u106 106),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1554,(R Z7651 u28 28),Z1554,Z1554⟩,(R u121 Z2550 121),(R (R Z4584 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4879 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z5837 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u116 (R u100 Z1847 100) 116),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z319 71),Z5215,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6894,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u71 Z2022 71),Z3610⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z5421 u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1328,Z7201,Z1328,Z1328⟩,(R u126 (R u110 Z2377 110) 126),Z4196⟩,⟨⟨(R u7 Z714 7),(R (R Z5612 u106 106) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1583,Z7777,Z1583,Z1583⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4704 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4927 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5868 u115 115) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1885,Z3325⟩,⟨⟨(R u7 Z336 7),(R Z5287 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z6923,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2102 57),Z3750⟩,⟨⟨Z553,(R Z5465 u106 106),Z553,Z553⟩,⟨Z1372,(R Z7310 u28 28),Z1372,Z1372⟩,(R Z2427 u43 43),(R Z4308 u124 124)⟩,⟨⟨(R u71 Z751 71),(R (R Z5650 u120 120) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1603,Z2840,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4966,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1017 84),Z6753,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1925,Z3390⟩,⟨⟨(R u71 Z369 71),Z5332,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),Z7071,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u107 Z2226 107),(R Z3988 u76 76)⟩,⟨⟨Z632,(R Z5498 u114 114),Z632,Z632⟩,⟨Z1447,Z7458,Z1447,Z1447⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4416 u124 124)⟩,⟨⟨(R Z806 u76 76),(R (R Z5763 u106 106) u115 115),(R Z806 u76 76),(R Z806 u76 76)⟩,(R (R Z1656 u94 94) u128 128),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z4803 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4810 u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5770 u106 106),Z811,Z811⟩,(R u1 Z1672 1),(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4985 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z6783 u28 28),Z1046,Z1046⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3428⟩,⟨⟨(R u1 Z392 1),(R Z5368 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),Z7078,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u107 Z2235 107),(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z646,(R Z5504 u124 124),Z646,Z646⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7502 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2487,(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4856 u76 76) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R Z5821 u124 124),Z873,Z873⟩,(R u100 Z1739 100),(R u57 Z3033 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z5045 u114 114) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z6869,Z1082,Z1082⟩,(R u7 Z1995 7),Z3505⟩,⟨⟨Z447,Z5399,Z447,Z447⟩,⟨(R u121 Z1276 121),(R Z7134 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2310,Z4064⟩,⟨⟨(R u110 Z682 110),(R Z5570 u124 124),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1559,Z7704,Z1559,Z1559⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4886 u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z5848 u124 124),Z935,Z935⟩,(R u100 Z1853 100),Z3257⟩,⟨⟨(R u71 Z325 71),(R Z5233 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z6900,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2052 u36 36),Z3647⟩,⟨⟨Z499,(R Z5433 u106 106),Z499,Z499⟩,⟨Z1341,Z7244,Z1341,Z1341⟩,(R u126 (R u110 Z2394 110) 126),(R Z4245 u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z5626 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1589,Z7790,Z1589,Z1589⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4947 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6723,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z1903,Z3353⟩,⟨⟨(R u7 Z342 7),(R (R Z5301 u114 114) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z6993 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2128 121),Z3823⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z5470 u106 106) u120 120),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1388,(R Z7413 u28 28),Z1388,Z1388⟩,Z2437,(R Z4332 u106 106)⟩,⟨⟨Z774,(R Z5713 u106 106),Z774,Z774⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2866,(R Z4785 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4816 u76 76) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u65 Z1698 65),(R u121 Z2956 121)⟩,⟨⟨Z269,(R Z5010 u124 124),Z269,Z269⟩,⟨Z1056,Z6802,Z1056,Z1056⟩,(R u110 Z1952 110),Z3446⟩,⟨⟨(R u65 Z418 65),(R (R Z5377 u106 106) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z7088,Z1235,Z1235⟩,(R u107 Z2239 107),(R (R Z4030 u76 76) u115 115)⟩,⟨⟨Z651,Z5513,Z651,Z651⟩,⟨Z1490,(R Z7589 u28 28),Z1490,Z1490⟩,Z2498,(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,(R (R Z5826 u114 114) u124 124),Z884,Z884⟩,(R Z1788 u36 36),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z309 7),(R (R Z5054 u120 120) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6887,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u71 Z2010 71),Z3521⟩,⟨⟨Z456,(R (R Z5406 u114 114) u124 124),Z456,Z456⟩,⟨Z1288,Z7189,Z1288,Z1288⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4103 u115 115)⟩,⟨⟨(R u110 Z693 110),(R (R Z5579 u115 115) u124 124),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1566,(R Z7737 u28 28),Z1566,Z1566⟩,Z2632,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4893 u76 76) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R (R Z5855 u114 114) u115 115) u124 124),Z943,Z943⟩,(R u116 (R u100 Z1860 100) 116),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z5266 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z6909,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u100 Z2061 100),Z3665⟩,⟨⟨(R Z519 u43 43),(R Z5438 u115 115),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1359,(R Z7253 u28 28),Z1359,Z1359⟩,Z2404,(R Z4274 u106 106)⟩,⟨⟨(R u71 Z739 71),(R Z5636 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1594,Z7834,Z1594,Z1594⟩,(R Z2771 u125 125),(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4952,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),Z6731,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1914,Z3372⟩,⟨⟨(R u71 Z362 71),(R (R Z5310 u120 120) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z7038,Z1182,Z1182⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3868⟩,⟨⟨Z615,(R Z5483 u115 115),Z615,Z615⟩,⟨Z1392,(R Z7444 u28 28),Z1392,Z1392⟩,Z2451,(R Z4350 u115 115)⟩,⟨⟨Z783,(R Z5736 u124 124),Z783,Z783⟩,Z1637,(R Z2875 u120 120),(R (R Z4794 u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4828 u76 76) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5784 u106 106) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u65 Z1704 65),(R u121 Z2963 121)⟩,⟨⟨Z289,(R (R Z5019 u106 106) u124 124),Z289,Z289⟩,⟨Z1070,(R Z6840 u28 28),Z1070,Z1070⟩,Z1977,Z3471⟩,⟨⟨(R u65 Z427 65),(R Z5381 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z7112,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2254,(R (R Z4041 u76 76) u124 124)⟩,⟨⟨Z657,(R Z5519 u124 124),Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),Z7600,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2512 57),(R (R Z4581 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R Z5831 u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u107 (R u100 Z1793 100) 107),Z3211⟩,⟨⟨(R u7 Z316 7),(R Z5206 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z6891 u28 28),Z1114,Z1114⟩,(R u71 Z2018 71),Z3547⟩,⟨⟨Z483,(R (R Z5415 u120 120) u124 124),Z483,Z483⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7194,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2336,Z4120⟩,⟨⟨(R u7 Z707 7),(R Z5586 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,(R Z7754 u28 28),Z1580,Z1580⟩,Z2735,(R (R Z4688 u114 114) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4901 u76 76) u120 120) u124 124),Z88,Z88⟩,⟨(R u84 Z998 84),(R (R Z5864 u115 115) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1871,Z3321⟩,⟨⟨(R u71 Z333 71),(R Z5276 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z6919,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2080 u120 120),Z3696⟩,⟨⟨Z548,(R Z5458 u114 114),Z548,Z548⟩,⟨(R (R Z1364 u28 28) u155 155),Z7278,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R Z2423 u43 43),(R Z4305 u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5645 u115 115) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1600,Z2830,(R (R Z4746 u76 76) u115 115)⟩⟩,⟨⟨⟨Z194,(R Z4961 u115 115),Z194,Z194⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z6738 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z1922,Z3385⟩,⟨⟨(R u71 Z366 71),(R Z5322 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,Z7049,Z1202,Z1202⟩,(R u107 Z2222 107),(R Z3976 u76 76)⟩,⟨⟨Z625,Z5493,Z625,Z625⟩,⟨(R u84 Z1425 84),(R Z7452 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2463,(R Z4402 u115 115)⟩,⟨⟨Z800,(R (R Z5750 u120 120) u124 124),Z800,Z800⟩,(R Z1653 u94 94),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z4799 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4837 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5817 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1718,(R u57 Z3020 57)⟩,⟨⟨Z294,(R Z5034 u124 124),Z294,Z294⟩,⟨Z1075,Z6852,Z1075,Z1075⟩,(R u7 Z1987 7),Z3498⟩,⟨⟨Z436,(R Z5394 u120 120),Z436,Z436⟩,⟨(R u121 Z1268 121),(R Z7129 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2264 u36 36) u43 43),Z4054⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5549 u106 106) u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1555,Z7659,Z1555,Z1555⟩,(R u121 Z2551 121),(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4881 u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z5839 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u100 Z1848 100),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z320 71),(R Z5217 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6895,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u71 Z2023 71),Z3613⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5424,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7205 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u126 (R u110 Z2382 110) 126),(R Z4214 u106 106)⟩,⟨⟨(R u7 Z716 7),(R Z5613 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,Z7778,Z1584,Z1584⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4706 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5869 u120 120) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1894,Z3326⟩,⟨⟨(R u7 Z337 7),(R Z5290 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z6936 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3752⟩,⟨⟨Z555,(R Z5466 u106 106),Z555,Z555⟩,⟨Z1373,Z7349,Z1373,Z1373⟩,(R u107 Z2432 107),Z4310⟩,⟨⟨Z758,(R Z5652 u124 124),Z758,Z758⟩,Z1604,Z2842,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4969 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z6754 u28 28),Z1023,Z1023⟩,Z1928,Z3422⟩,⟨⟨(R u71 Z370 71),Z5333,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R Z7072 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u107 Z2228 107),(R Z3990 u76 76)⟩,⟨⟨Z635,(R Z5499 u115 115),Z635,Z635⟩,⟨Z1461,Z7464,Z1461,Z1461⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4450 u115 115)⟩,⟨⟨(R Z807 u76 76),(R (R Z5765 u106 106) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,(R (R Z1658 u94 94) u128 128),(R u57 Z2939 57),(R Z4805 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4811 u76 76) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z5771 u106 106) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u65 Z1692 65),(R u57 Z2947 57)⟩,⟨⟨Z247,(R Z4989 u124 124),Z247,Z247⟩,⟨Z1049,Z6784,Z1049,Z1049⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3430⟩,⟨⟨(R u1 Z396 1),(R Z5371 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,Z7082,Z1222,Z1222⟩,(R u107 Z2236 107),(R Z4022 u76 76)⟩,⟨⟨Z647,(R (R Z5506 u120 120) u124 124),Z647,Z647⟩,⟨Z1484,(R Z7522 u28 28),Z1484,Z1484⟩,Z2489,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4857 u76 76) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z881,Z5822,Z881,Z881⟩,(R (R Z1763 u106 106) u114 114),(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u7 Z305 7),(R (R Z5048 u115 115) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,Z6884,Z1088,Z1088⟩,(R u7 Z1996 7),Z3506⟩,⟨⟨Z452,(R Z5400 u120 120),Z452,Z452⟩,⟨(R u121 Z1277 121),(R Z7136 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2313,(R Z4082 u106 106)⟩,⟨⟨Z683,(R (R Z5575 u114 114) u124 124),Z683,Z683⟩,⟨Z1560,(R Z7733 u28 28),Z1560,Z1560⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4887 u76 76) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z5849,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u116 (R u100 Z1854 100) 116),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z326 71),Z5234,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z6901,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2053 u36 36),Z3649⟩,⟨⟨Z514,Z5435,Z514,Z514⟩,⟨Z1352,(R Z7248 u28 28),Z1352,Z1352⟩,(R u110 (R Z2396 u106 106) 110),(R Z4246 u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z5627 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,Z7791,Z1590,Z1590⟩,(R (R Z2767 u118 118) u125 125),(R Z4729 u124 124)⟩⟩,⟨⟨⟨Z141,Z4948,Z141,Z141⟩,⟨(R u84 Z1007 84),Z6725,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1905,Z3355⟩,⟨⟨(R u7 Z343 7),(R (R Z5305 u115 115) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z6995 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2151,Z3824⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R (R Z5471 u106 106) u124 124),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨Z1389,Z7416,Z1389,Z1389⟩,(R u107 Z2439 107),Z4340⟩,⟨⟨Z777,(R (R Z5715 u106 106) u124 124),Z777,Z777⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2872 u115 115) u120 120),(R (R Z4789 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4819 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5778 u106 106) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u65 Z1700 65),(R u121 Z2957 121)⟩,⟨⟨Z270,(R (R Z5015 u106 106) u114 114),Z270,Z270⟩,⟨Z1058,(R Z6808 u28 28),Z1058,Z1058⟩,(R u110 Z1955 110),Z3449⟩,⟨⟨(R u65 Z421 65),(R Z5378 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z7089,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2240 107),(R (R Z4031 u76 76) u115 115)⟩,⟨⟨Z652,Z5514,Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7590 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2505 u128 128),(R (R Z4568 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4863 u76 76) u106 106) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R Z5827 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z1789 u36 36) u43 43),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z312 7),(R Z5056 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6888,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u71 Z2012 71),Z3524⟩,⟨⟨Z458,(R Z5407 u114 114),Z458,Z458⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7191,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4114 u124 124)⟩,⟨⟨(R u110 Z696 110),(R Z5580 u115 115),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1574,(R Z7740 u28 28),Z1574,Z1574⟩,(R (R Z2634 u52 52) u179 179),(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4896 u76 76) u115 115) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R (R Z5858 u114 114) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u116 (R u100 Z1861 100) 116),(R Z3263 u125 125)⟩,⟨⟨(R u71 Z330 71),(R Z5269 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z6911,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u100 Z2069 100),Z3670⟩,⟨⟨(R u107 Z535 107),(R Z5441 u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1360,(R Z7256 u28 28),Z1360,Z1360⟩,Z2405,(R Z4276 u106 106)⟩,⟨⟨(R u71 Z740 71),Z5637,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1595,Z2825,(R (R Z4741 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4953,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6733,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z1919,Z3373⟩,⟨⟨(R u71 Z363 71),(R Z5312 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,Z7039,Z1191,Z1191⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3914⟩,⟨⟨Z620,(R Z5486 u124 124),Z620,Z620⟩,⟨Z1393,(R Z7445 u28 28),Z1393,Z1393⟩,Z2454,(R Z4352 u115 115)⟩,⟨⟨Z787,(R (R Z5741 u114 114) u124 124),Z787,Z787⟩,Z1638,(R (R Z2876 u115 115) u120 120),(R Z4795 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4830 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5785 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1706,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z290,(R Z5020 u106 106),Z290,Z290⟩,⟨Z1072,(R Z6841 u28 28),Z1072,Z1072⟩,(R u7 Z1981 7),Z3472⟩,⟨⟨(R u65 Z428 65),Z5390,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z7118 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2255,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z663,(R Z5540 u124 124),Z663,Z663⟩,⟨(R Z1499 u125 125),Z7601,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2515 57),(R (R Z4582 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4867 u76 76) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,(R Z5833 u124 124),Z895,Z895⟩,(R u107 (R u100 Z1796 100) 107),Z3231⟩,⟨⟨(R u7 Z317 7),Z5208,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),Z6892,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u71 Z2019 71),Z3550⟩,⟨⟨(R Z487 u76 76),(R Z5416 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1317,Z7195,Z1317,Z1317⟩,Z2339,Z4190⟩,⟨⟨(R u7 Z710 7),(R Z5606 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,(R Z7765 u28 28),Z1581,Z1581⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4690 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4903 u76 76) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R Z5865 u115 115),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1876,Z3322⟩,⟨⟨Z334,Z5285,Z334,Z334⟩,⟨(R u71 Z1158 71),Z6920,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2083,Z3726⟩,⟨⟨Z550,(R Z5459 u115 115),Z550,Z550⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z7297 u28 28),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,Z2425,(R Z4306 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5646 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1601,Z2832,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4964 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6744,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z1923,Z3386⟩,⟨⟨(R u71 Z367 71),(R Z5325 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),(R Z7058 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u107 Z2224 107),(R Z3982 u76 76)⟩,⟨⟨Z628,(R (R Z5494 u114 114) u115 115),Z628,Z628⟩,⟨(R u84 Z1431 84),Z7456,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2472,(R Z4413 u124 124)⟩,⟨⟨Z804,(R Z5752 u124 124),Z804,Z804⟩,(R (R Z1654 u94 94) u128 128),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4800 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4849 u76 76) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5818 u115 115),Z859,Z859⟩,Z1720,(R u57 Z3022 57)⟩,⟨⟨Z295,(R Z5036 u114 114),Z295,Z295⟩,⟨Z1076,Z6855,Z1076,Z1076⟩,(R u7 Z1990 7),Z3500⟩,⟨⟨Z440,(R Z5395 u124 124),Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z7130 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2267 u36 36) u43 43),Z4056⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5550 u106 106),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1556,(R Z7693 u28 28),Z1556,Z1556⟩,(R (R Z2556 u114 114) u115 115),Z4624⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4883 u76 76) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z915 u114 114),(R (R Z5841 u114 114) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,(R u100 Z1849 100),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z321 71),(R Z5220 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6896,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2030,Z3642⟩,⟨⟨(R Z491 u106 106),(R Z5425 u114 114),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1337 u94 94) u122 122),Z7211,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u126 (R u110 Z2384 110) 126),(R Z4216 u106 106)⟩,⟨⟨(R u7 Z719 7),(R (R Z5614 u106 106) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1585,Z7783,Z1585,Z1585⟩,Z2757,(R Z4708 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5871 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1897,Z3327⟩,⟨⟨(R u7 Z339 7),Z5294,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z6942,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3754⟩,⟨⟨Z557,(R (R Z5467 u106 106) u114 114),Z557,Z557⟩,⟨Z1374,(R Z7359 u28 28),Z1374,Z1374⟩,(R u107 Z2433 107),Z4316⟩,⟨⟨Z768,(R Z5710 u106 106),Z768,Z768⟩,Z1605,Z2843,(R (R Z4774 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4977 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,Z6760,Z1028,Z1028⟩,Z1931,Z3424⟩,⟨⟨Z386,(R Z5338 u124 124),Z386,Z386⟩,⟨Z1210,Z7074,Z1210,Z1210⟩,(R u107 Z2232 107),(R Z3992 u76 76)⟩,⟨⟨Z637,(R (R Z5500 u115 115) u120 120),Z637,Z637⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7475,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4462 u124 124)⟩,⟨⟨Z808,(R (R Z5766 u106 106) u124 124),Z808,Z808⟩,Z1659,(R u57 Z2940 57),(R Z4806 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4812 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z5772 u106 106) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u65 Z1694 65),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z267,Z4990,Z267,Z267⟩,⟨Z1051,Z6789,Z1051,Z1051⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3443⟩,⟨⟨(R u1 Z398 1),(R Z5375 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z7084,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u107 Z2237 107),(R Z4024 u76 76)⟩,⟨⟨Z649,(R Z5508 u124 124),Z649,Z649⟩,⟨Z1485,Z7534,Z1485,Z1485⟩,(R u110 Z2493 110),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4858 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R (R Z5823 u114 114) u115 115),Z882,Z882⟩,Z1765,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z5049 u115 115) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6885,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u7 Z1997 7),Z3517⟩,⟨⟨Z453,(R Z5401 u124 124),Z453,Z453⟩,⟨(R u121 Z1279 121),Z7158,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4084 u106 106)⟩,⟨⟨(R u110 Z685 110),(R Z5576 u114 114),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1562,(R Z7734 u28 28),Z1562,Z1562⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4888 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R Z5850 u120 120) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u116 (R u100 Z1856 100) 116),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z327 71),(R Z5237 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z6902,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u100 Z2057 100),Z3651⟩,⟨⟨(R Z515 u43 43),Z5436,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1353,(R Z7249 u28 28),Z1353,Z1353⟩,Z2401,(R Z4248 u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z5630 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,Z7818,Z1591,Z1591⟩,(R (R Z2769 u118 118) u125 125),(R Z4731 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4950 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),Z6726,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1908,Z3357⟩,⟨⟨(R u7 Z344 7),(R Z5306 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z6996 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3854⟩,⟨⟨Z599,(R Z5472 u106 106),Z599,Z599⟩,⟨Z1390,Z7439,Z1390,Z1390⟩,(R u107 Z2444 107),Z4344⟩,⟨⟨Z779,(R Z5729 u120 120),Z779,Z779⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2873 u115 115) u120 120),(R Z4792 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4824 u76 76) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5781 u106 106) u115 115) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u65 Z1701 65),(R u121 Z2961 121)⟩,⟨⟨Z285,(R (R Z5016 u106 106) u115 115),Z285,Z285⟩,⟨Z1064,Z6835,Z1064,Z1064⟩,(R u110 Z1959 110),Z3469⟩,⟨⟨(R u65 Z422 65),(R (R Z5379 u106 106) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z7091,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2241 107),(R (R Z4032 u76 76) u115 115)⟩,⟨⟨Z653,(R Z5515 u114 114),Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7592 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2507,(R (R Z4571 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4864 u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R (R Z5829 u115 115) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z1790 u36 36) u43 43),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z314 7),(R Z5198 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z6889,Z1103,Z1103⟩,(R u71 Z2013 71),Z3545⟩,⟨⟨Z459,(R (R Z5410 u115 115) u124 124),Z459,Z459⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7192 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u110 Z2325 110),(R Z4115 u124 124)⟩,⟨⟨(R Z699 u94 94),(R Z5582 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1578,(R Z7742 u28 28),Z1578,Z1578⟩,(R (R Z2635 u52 52) u179 179),Z4672⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4897 u76 76) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z969 u115 115),(R (R (R Z5860 u114 114) u120 120) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u116 (R u100 Z1864 100) 116),Z3318⟩,⟨⟨(R u71 Z331 71),(R Z5270 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z6912,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2071,Z3689⟩,⟨⟨(R Z540 u76 76),(R Z5454 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1362 u28 28) u155 155),Z7266,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,Z2409,Z4282⟩,⟨⟨(R u71 Z742 71),(R (R Z5641 u114 114) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1597,Z2826,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4956 u106 106),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6734,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z1920,Z3382⟩,⟨⟨(R u71 Z364 71),(R Z5317 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1196,Z7042,Z1196,Z1196⟩,(R u107 Z2219 107),(R Z3967 u124 124)⟩,⟨⟨Z621,Z5490,Z621,Z621⟩,⟨Z1421,(R Z7446 u28 28),Z1421,Z1421⟩,Z2459,(R Z4362 u124 124)⟩,⟨⟨Z794,(R (R Z5745 u115 115) u124 124),Z794,Z794⟩,Z1640,(R Z2877 u115 115),(R (R Z4797 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4832 u76 76) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1712,Z3018⟩,⟨⟨Z292,Z5029,Z292,Z292⟩,⟨Z1073,(R Z6844 u28 28),Z1073,Z1073⟩,(R u7 Z1984 7),Z3489⟩,⟨⟨(R u65 Z430 65),(R Z5392 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),Z7122,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2258,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5543 u106 106),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1553,Z7604,Z1553,Z1553⟩,(R u57 Z2518 57),(R (R Z4583 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4876 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R (R Z5835 u120 120) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u100 Z1846 100),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z318 71),(R Z5212 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6893,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u71 Z2021 71),Z3609⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5417 u124 124),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1322,Z7198,Z1322,Z1322⟩,(R Z2347 u125 125),Z4194⟩,⟨⟨(R u7 Z713 7),(R (R Z5611 u106 106) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,Z7775,Z1582,Z1582⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4921,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z1879,Z3323⟩,⟨⟨(R u7 Z335 7),(R Z5286 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z6922 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2089 57),Z3732⟩,⟨⟨Z551,(R Z5462 u124 124),Z551,Z551⟩,⟨Z1370,Z7303,Z1370,Z1370⟩,(R Z2426 u43 43),(R Z4307 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5648 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1602,Z2836,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4965,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6749,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z1924,Z3388⟩,⟨⟨(R u71 Z368 71),(R Z5330 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),Z7069,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u107 Z2225 107),(R Z3986 u76 76)⟩,⟨⟨Z631,(R (R Z5497 u114 114) u124 124),Z631,Z631⟩,⟨(R (R Z1443 u76 76) u124 124),Z7457,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4414 u124 124)⟩,⟨⟨(R Z805 u76 76),(R Z5761 u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,(R (R Z1655 u94 94) u128 128),(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4802 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4852 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5819,Z864,Z864⟩,Z1729,(R u57 Z3029 57)⟩,⟨⟨Z297,(R Z5040 u124 124),Z297,Z297⟩,⟨Z1077,Z6857,Z1077,Z1077⟩,(R u7 Z1992 7),Z3501⟩,⟨⟨Z444,(R Z5397 u114 114),Z444,Z444⟩,⟨(R u121 Z1271 121),(R Z7132 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u107 (R u100 Z2273 100) 107),Z4058⟩,⟨⟨Z679,(R Z5561 u115 115),Z679,Z679⟩,⟨Z1557,(R Z7696 u28 28),Z1557,Z1557⟩,Z2570,(R Z4631 u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4884 u76 76) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z5842 u114 114),Z917,Z917⟩,(R u116 (R u100 Z1850 100) 116),Z3254⟩,⟨⟨(R u71 Z322 71),Z5221,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z6897,Z1129,Z1129⟩,Z2044,Z3644⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5426 u115 115),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7217 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u126 (R u110 Z2388 110) 126),Z4224⟩,⟨⟨(R u7 Z720 7),(R (R Z5615 u106 106) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1586,Z7787,Z1586,Z1586⟩,Z2758,(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4944,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z5872 u120 120) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1898,Z3351⟩,⟨⟨(R u7 Z340 7),(R Z5296 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z6987,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3756⟩,⟨⟨Z561,(R (R Z5468 u106 106) u115 115),Z561,Z561⟩,⟨Z1375,(R Z7401 u28 28),Z1375,Z1375⟩,(R u107 Z2434 107),Z4328⟩,⟨⟨Z770,(R (R Z5711 u106 106) u114 114),Z770,Z770⟩,Z1606,Z2849,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4978,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z6780,Z1032,Z1032⟩,Z1937,Z3425⟩,⟨⟨Z387,Z5344,Z387,Z387⟩,⟨(R u84 Z1213 84),Z7075,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u107 Z2233 107),(R Z4006 u76 76)⟩,⟨⟨Z641,(R (R Z5501 u115 115) u124 124),Z641,Z641⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7479,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u110 Z2484 110),(R Z4464 u124 124)⟩,⟨⟨(R Z809 u76 76),(R (R Z5768 u106 106) u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u1 Z1663 1),(R u57 Z2941 57),(R (R Z4808 u76 76) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24183 ok24183)
