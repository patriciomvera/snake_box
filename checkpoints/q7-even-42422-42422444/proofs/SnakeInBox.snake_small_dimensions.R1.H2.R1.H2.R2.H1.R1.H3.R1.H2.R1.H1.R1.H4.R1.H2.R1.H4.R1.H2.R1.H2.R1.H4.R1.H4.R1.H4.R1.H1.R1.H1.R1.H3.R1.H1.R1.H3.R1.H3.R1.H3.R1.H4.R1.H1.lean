import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s33371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 7822257256844736544822) (lf 10671579287) (lf 10671579287)) (node (lf 12953518240) (lf 6494019600652427411464) (lf 12953518240) (lf 12953518240)) (node (lf 6376087583) (lf 936849888703545382) (lf 6376087583) (lf 6376087583))) (node (node (lf 106507) (lf 136352864206859) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 1117019163908161594) (lf 12282355879) (lf 12282355879)) (node (lf 8486430125394151096454) (lf 7231844329804901122060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 972885277557686334) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 8043645193033766928412) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 1117019164847685704) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 7305793440084505690132) (lf 936861435992506508) (lf 936861435992506508)) (lf 131407411994799)) (node (node (lf 10805747849) (lf 8634058105779951190060) (lf 10805747849) (lf 10805747849)) (node (lf 531454995955236886) (lf 1117021365884239974) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 48384216547396) (lf 936849887898239002) (lf 48384216547396) (lf 48384216547396)) (lf 3162371))) (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 9371846809433940754486) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 936823494652968968) (lf 15235375299) (lf 15235375299)) (node (lf 6308954144) (lf 882798990016888874) (lf 6308954144) (lf 6308954144))) (node (node (lf 95118293082253) (lf 136354072313867) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515685) (lf 1117004870659440704) (lf 1515685) (lf 1515685)) (node (lf 14564270279) (lf 882806691430170636) (lf 14564270279) (lf 14564270279)) (node (lf 2040037) (lf 7969930297422576746566) (lf 2040037) (lf 2040037))) (node (node (lf 12013756563) (lf 1117009266290098204) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1117019165116121164) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 7231844335302459260950) (lf 13893198023) (lf 13893198023)) (lf 7583957040)) (node (node (lf 50031738724379) (lf 7822257255745224917044) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515703) (lf 7969624018563054534664) (lf 1515703) (lf 1515703)) (node (lf 14564253847) (lf 101165807681568) (lf 14564253847) (lf 14564253847)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 136349911056395) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1117019163639726134) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 5534689831825006821388) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 7969885249331675054128) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187979) (lf 136355548889099) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 8855491103254022799424) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416455883) (lf 828747003763834900) (lf 120410416455883) (lf 120410416455883)) (lf 131407411962027)) (node (node (lf 10537312389) (lf 8855491083462813499420) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 8855473099850629562452) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 7305703369191469744150) (lf 5436416017) (lf 5436416017)) (lf 1859795)) (node (node (lf 1286173) (lf 8486421107193269551156) (lf 1286173) (lf 1286173)) (node (lf 34088820293658) (lf 828744803935240200) (lf 34088820293658) (lf 34088820293658)) (node (lf 16711885013) (lf 7969885240535582031904) (lf 16711885013) (lf 16711885013)) (lf 3211543))) (node (node (node (lf 319495) (lf 136351656099851) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 1117002671233499194) (lf 11611185285) (lf 11611185285)) (node (lf 56629748359235) (lf 7231799293808627335180) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808365607) (lf 909835988728627270) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1140957193) (lf 8486313007608072929308) (lf 1140957193) (lf 1140957193)) (node (lf 26391299260428) (lf 8634031099575349706824) (lf 26391299260428) (lf 26391299260428)) (node (lf 42336231399437) (lf 7231871355800711905300) (lf 42336231399437) (lf 42336231399437)) (lf 69826438324303)) (node (node (lf 12282224791) (lf 7527172396562072010796) (lf 12282224791) (lf 12282224791)) (node (lf 6863008549520194945170) (lf 9371981937213971415130) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933443) (lf 8781532967083465801750) (lf 5704933443) (lf 5704933443)) (lf 2023607)) (node (node (lf 10537312397) (lf 8486529193584326639668) (lf 10537312397) (lf 10537312397)) (node (lf 34638576148527) (lf 720650711330979848) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698569931) (lf 891802890870964260) (lf 14698569931) (lf 14698569931)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 35736342749213) (lf 7379562420672666271798) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 7231916385199915925512) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451359) (lf 972868784883220518) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1155211) (lf 136353133158476) (lf 1155211) (lf 1155211)) (node (lf 11879637157) (lf 1117024661466382394) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 8191075021639542636556) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999717) (lf 972886377069330494) (lf 16711999717) (lf 16711999717))) (node (node (lf 7674638256168252833928) (lf 8412616103305648078876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 9371999941716876279880) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 8781532965983954173972) (lf 6376005711) (lf 6376005711)) (lf 140203773452463)) (node (node (lf 14564139157) (lf 8634103141776224976940) (lf 14564139157) (lf 14564139157)) (node (lf 828762948696850582) (lf 9372026982006338224234) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14295916741) (lf 6493992592248802672672) (lf 14295916741) (lf 14295916741)) (lf 3252619))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 1117004869988352054) (lf 2885984291) (lf 2885984291)) (node (lf 46734143692867) (lf 7453367386077380771848) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859683) (lf 8781541985277836836906) (lf 1859683) (lf 1859683))) (node (node (lf 112711552966797) (lf 136354743804004) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450121) (lf 1117009268706017344) (lf 1450121) (lf 1450121)) (node (lf 14564335817) (lf 972878683977744396) (lf 14564335817) (lf 14564335817)) (lf 1974473)) (node (node (lf 29139004465171) (lf 8855419025868775440412) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 1144050658485190732) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714439) (lf 7305649325995941199894) (lf 16040714439) (lf 16040714439)) (lf 16174948529)) (node (node (lf 85232590957989897410068490) (lf 7379562419573154644020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 6124985639985762959368) (lf 12953526453) (lf 12953526453)) (node (lf 16577716423) (lf 972878685319921696) (lf 16577716423) (lf 16577716423)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 136350984929287) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 1144050657008795702) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377215173) (lf 6124985642184786214924) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 108863999754302) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695889) (lf 139654620758027) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 1144050657679884352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 7674539170375017906196) (lf 129207314784459) (lf 129207314784459)) (lf 130857655943338)) (node (node (lf 14295408773) (lf 9372026939125384740892) (lf 14295408773) (lf 14295408773)) (node (lf 3557187603) (lf 1117021364676280404) (lf 3557187603) (lf 3557187603)) (node (lf 132505178595533) (lf 882806692101259286) (lf 132505178595533) (lf 132505178595533)) (lf 2023543)) (node (node (lf 18143888187405) (lf 8043735278220454035508) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550815914) (lf 7674521149379438624776) (lf 12550815914) (lf 12550815914)) (node (lf 2040025) (lf 8781587015776552484896) (lf 2040025) (lf 2040025)) (lf 3162395))) (node (node (node (lf 1368199) (lf 1080966174479351866) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 8412670162993851039802) (lf 15369281669) (lf 15369281669)) (node (lf 12027736542807803314182) (lf 6051225687487578062860) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 495452590436827174) (lf 1071965575314260038) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 2214731785) (lf 9371756723147742019612) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 8412697192288196706376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336164282380) (lf 7231889370199221420052) (lf 42336164282380) (lf 42336164282380)) (lf 110620845065368920025317422)) (node (node (lf 12282159251) (lf 1117002670293975084) (lf 12282159251) (lf 12282159251)) (node (lf 29140413874196) (lf 1117024663613866074) (lf 29140413874196) (lf 29140413874196)) (node (lf 1745107) (lf 7674755344256643710998) (lf 1745107) (lf 1745107)) (lf 69826975096895)) (node (node (lf 2214846487) (lf 9371972909123995729972) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 7674566185375712411656) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120410684874907) (lf 7674737337554715590692) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 2214830097) (lf 1116998272918487094) (lf 2214830097) (lf 2214830097)) (node (lf 13356277955) (lf 882806691161735176) (lf 13356277955) (lf 13356277955)) (node (lf 17114587343) (lf 7674737338654227218470) (lf 17114587343) (lf 17114587343))) (node (node (lf 1155085) (lf 1053958868151468039) (lf 1155085) (lf 1155085)) (node (lf 12416589991) (lf 7822320312737077985344) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852101) (lf 828753600296828940) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175128777) (lf 999913472794427454) (lf 16175128777) (lf 16175128777))) (node (node (lf 5570207763) (lf 9371846795140289593372) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 8634031101774372962380) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 8781541973183208931348) (lf 7449731147) (lf 7449731147)) (lf 9372026984762365821102)) (node (node (lf 828750302433935496) (lf 1117021361991925804) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1107986675685179542) (lf 5534653800828964536328) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14295802005) (lf 8781388857392947822624) (lf 14295802005) (lf 14295802005)) (lf 3326211))) (node (node (node (lf 1597603) (lf 112159246352395) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1117009268034928694) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 7453376393276635529224) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 936849889374634032) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980775231620) (lf 136354877988966) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 32438747504683) (lf 8855419045659984740416) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829174317131) (lf 1071933684510605324) (lf 58829174317131) (lf 58829174317131)) (lf 61030076801099)) (node (node (lf 46732801187861) (lf 8634103132980131954716) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 1117012568583127124) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465229) (lf 7231871356900223533078) (lf 5436465229) (lf 5436465229)) (lf 974899)) (node (node (lf 102815008776339) (lf 1116998272784269364) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581241) (lf 7305577260705321746440) (lf 1581241) (lf 1581241)) (node (lf 999917878626533526) (lf 936836688792502304) (lf 999917878626533526) (lf 999917878626533526)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 819754097288069172) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 8412580091001303466042) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182341) (lf 666609714825691148) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778798148) (lf 122058139484222) (lf 6778798148) (lf 6778798148))) (node (node (lf 1302663) (lf 7822194192156302082076) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 8486421118188385828936) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 828750302298767380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856929895)) (node (node (lf 7822230220957683957892) (lf 8633886968994110799916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 1144050659022061652) (lf 12550840499) (lf 12550840499)) (node (lf 1080978823360118984) (lf 1071957876451164182) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114800375)) (node (node (lf 17594132365324) (lf 1117009267900710964) (lf 17594132365324) (lf 17594132365324)) (node (lf 102816283967642) (lf 828747002958528520) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909840411) (lf 792723698531827748) (lf 52232909840411) (lf 52232909840411)) (lf 3293467))) (node (node (node (lf 9740205138888510980100) (lf 900825487650652224) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 8412697184591615311930) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512067) (lf 7305604284502109274124) (lf 13490512067) (lf 13490512067)) (node (lf 16040911047) (lf 999913478834339920) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436088337) (lf 8633895967397272535068) (lf 5436088337) (lf 5436088337)) (node (lf 96768634421388) (lf 9371927884122838220872) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082829) (lf 8781442893991406600212) (lf 114912724082829) (lf 114912724082829)) (lf 140203907735787)) (node (node (lf 12416376981) (lf 1117004869317263404) (lf 12416376981) (lf 12416376981)) (node (lf 101167217918100) (lf 1117019166726733924) (lf 101167217918100) (lf 101167217918100)) (node (lf 1728707) (lf 6272613645666841002010) (lf 1728707) (lf 1728707)) (lf 69826907979838)) (node (node (lf 4228112411) (lf 9371981916323250487348) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 8781388844198808289288) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794205) (lf 8191291207615796346916) (lf 1794205) (lf 1794205)) (lf 3309867)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 10805829789) (lf 8412616117599299239990) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 972878683709308936) (lf 13624729795) (lf 13624729795)) (node (lf 6376071201) (lf 8781587019075087368230) (lf 6376071201) (lf 6376071201))) (node (node (lf 80999653353768227677749252) (lf 136353670062164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 8633977051981774651456) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 828759097855049740) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892553) (lf 7969885260326791331908) (lf 1892553) (lf 1892553))) (node (node (lf 12013707411) (lf 9371864809538799108124) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 9371927886321861476428) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448523) (lf 693636810148102166) (lf 14027448523) (lf 14027448523)) (lf 62129856716849)) (node (node (lf 972878685320429704) (lf 7379517383576880857140) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12416639157) (lf 6493884492663606050824) (lf 12416639157) (lf 12416639157)) (node (lf 14967054535) (lf 8781397864592202580000) (lf 14967054535) (lf 14967054535)) (lf 3260681))) (node (node (node (lf 2483101701) (lf 1026906486007955484) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 8634103147273783115830) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 7674755336560062316552) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 972874282441359408) (lf 15504023779) (lf 15504023779))) (node (node (lf 385055) (lf 136355146186759) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 1117018064799170624) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 8781587004781436207116) (lf 58829979639883) (lf 58829979639883)) (lf 60480320782378)) (node (node (lf 12147925139) (lf 8634112140179386712092) (lf 12147925139) (lf 12147925139)) (node (lf 16174817457) (lf 8855464092651374805076) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418185) (lf 8781397859094644441110) (lf 62127843418185) (lf 62127843418185)) (lf 64877763379250)) (node (node (lf 8043492070650799079562) (lf 8633977045384704884788) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 8781316786604770230280) (lf 1531963) (lf 1531963)) (node (lf 1108007568218308758) (lf 7674728328156437577760) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3227925))) (node (node (node (lf 13221798021) (lf 136351521865739) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 8043681238323460374586) (lf 15369281699) (lf 15369281699)) (node (lf 8412670170696942895236) (lf 7674512144379207122956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789637) (lf 936856486981271620) (lf 15369789637) (lf 15369789637))) (node (node (lf 1695903) (lf 1116987276057215004) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 9371864833728054919240) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478159274122) (lf 7674566191972782178324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856897071)) (node (node (lf 1252030384766599174) (lf 1116992774689177644) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12282388643) (lf 1117018066544001114) (lf 12282388643) (lf 12282388643)) (node (lf 1080978823360086160) (lf 7305793441184017317910) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2089207)) (node (node (lf 10537361557) (lf 8634058110177997701172) (lf 10537361557) (lf 10537361557)) (node (lf 69823350956091) (lf 7969687068957837836296) (lf 69823350956091) (lf 69823350956091)) (node (lf 51683154018330) (lf 936849888569327652) (lf 51683154018330) (lf 51683154018330)) (lf 3195173))) (node (node (node (lf 1122437) (lf 136352327884864) (lf 1122437) (lf 1122437)) (node (lf 10847144907794593103878) (lf 8855464078357723643962) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165251) (lf 6272613637970259607564) (lf 13893165251) (lf 13893165251)) (node (lf 131407143526567) (lf 1071978769453793374) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 8633913981795782049820) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 1117018065336041544) (lf 4228259887) (lf 4228259887)) (node (lf 14027432133) (lf 972878684514615316) (lf 14027432133) (lf 14027432133)) (lf 140203907735759)) (node (node (lf 14563942551) (lf 1117009267363840044) (lf 14563942551) (lf 14563942551)) (node (lf 1499191) (lf 9371999957110039068772) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7674566195271317061658) (lf 1744981) (lf 1744981)) (lf 17114775790)) (node (node (lf 6375858207) (lf 1117024661063729204) (lf 6375858207) (lf 6375858207)) (node (lf 4362469408) (lf 7453232278088559411208) (lf 4362469408) (lf 4362469408)) (node (lf 119860996178076) (lf 7305703377987562766374) (lf 119860996178076) (lf 119860996178076)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 8412553067204515938358) (lf 14966579355) (lf 14966579355)) (node (lf 12953452704) (lf 828755799051681800) (lf 12953452704) (lf 12953452704)) (node (lf 8523604047) (lf 972878685722574886) (lf 8523604047) (lf 8523604047))) (node (node (lf 221195) (lf 136352864755784) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 9371981919621785370682) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 7305631306099873546252) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 999906875724562494) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 8633941003393546321948) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 9371981927318366765128) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 7453367392674450538516) (lf 1695823) (lf 1695823)) (lf 140203773485263)) (node (node (lf 12416458901) (lf 8855419034664868462636) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 1117024664419172454) (lf 101717107957927) (lf 101717107957927)) (node (lf 48384216547348) (lf 936833390257618970) (lf 48384216547348) (lf 48384216547348)) (lf 3187075))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 7822338321638029361206) (lf 12953329809) (lf 12953329809)) (node (lf 8338874188302428700867) (lf 972852292208803848) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6308888608) (lf 909820588183765034) (lf 6308888608) (lf 6308888608))) (node (node (lf 112711552868493) (lf 136354072715354) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351817) (lf 8412670166292385923136) (lf 1351817) (lf 1351817)) (node (lf 13490512009) (lf 891813890684928012) (lf 13490512009) (lf 13490512009)) (node (lf 1876169) (lf 8191327255104513048646) (lf 1876169) (lf 1876169))) (node (node (lf 14161240211) (lf 9371900838335818137628) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 1117021364139409484) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 7305631311597431685142) (lf 14966972619) (lf 14966972619)) (lf 16175194321)) (node (node (lf 50031738740763) (lf 8412553066105004310580) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 5534689829625983565832) (lf 16711622839) (lf 16711622839)) (node (lf 16577667223) (lf 882806692772347936) (lf 16577667223) (lf 16577667223)) (lf 3244301))) (node (node (node (lf 2483200005) (lf 136349911965724) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 9371981917422762115126) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 5682263784414951669772) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 7969930285327948841008) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187975) (lf 136355549110384) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 1117021363334103104) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 693635710636474388) (lf 129206509478091) (lf 129206509478091)) (lf 131407411765419)) (node (node (lf 12147990677) (lf 1117021360918183964) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 1117019165652992084) (lf 3691421747) (lf 3691421747)) (node (lf 7583965201) (lf 7674638250666331865110) (lf 7583965201) (lf 7583965201)) (lf 1859763)) (node (node (lf 18143888236565) (lf 8633995059783214399540) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820228122) (lf 7231799291609604079624) (lf 34088820228122) (lf 34088820228122)) (node (lf 1777877) (lf 7674755349754201849888) (lf 1777877) (lf 1777877)) (lf 3227927))) (node (node (node (lf 581639) (lf 136351656796214) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 9371846811632964010042) (lf 15369347237) (lf 15369347237)) (node (lf 56630151028807) (lf 7305586270103599759372) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 936857586492899398) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 8633886960198017777692) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 8855392028460266979400) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 7305658332095684329492) (lf 44535388872717) (lf 44535388872717)) (lf 69826438324271)) (node (node (lf 1302679) (lf 7822320301741961707564) (lf 1302679) (lf 1302679)) (node (lf 1482805) (lf 8855491117547673960538) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 7674737329858134196246) (lf 5704933395) (lf 5704933395)) (lf 16712130777)) (node (node (lf 720662262378037388) (lf 8634103146174271488052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705591) (lf 7231844327605877866504) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698504347) (lf 936838887815757860) (lf 14698504347) (lf 14698504347)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 2214846493) (lf 7822284278442500816950) (lf 2214846493) (lf 2214846493)) (node (lf 5033730115) (lf 7305703361494888349704) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357382577569822) (lf 1071947978161766438) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 1269899) (lf 136353132675083) (lf 1269899) (lf 1269899)) (node (lf 12416508069) (lf 9372026955618059157562) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852103) (lf 828752500785184780) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504023753) (lf 1071965570347876414) (lf 15504023753) (lf 15504023753))) (node (node (lf 1204243) (lf 8486403079600620503068) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 1117024662405906504) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 7453376399873705295892) (lf 7449747535) (lf 7449747535)) (lf 9372026984762366017742)) (node (node (lf 14563942537) (lf 8855464070661142249516) (lf 14563942537) (lf 14563942537)) (node (lf 1107986675685277862) (lf 1144050660498456682) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564368581) (lf 738678303980027936) (lf 14564368581) (lf 14564368581)) (lf 3260675))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 8412670160794827784246) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128323) (lf 7674728314962298044424) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913040483) (lf 101166881423408) (lf 6913040483) (lf 6913040483))) (node (node (lf 6346382602072256233604) (lf 1053968763756265483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515657) (lf 9371900858127027437632) (lf 1515657) (lf 1515657)) (node (lf 7969930299079227113608) (lf 1071957875780075532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2040009)) (node (node (lf 46731190509587) (lf 1117012564825030684) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953460909) (lf 8412697198885266473044) (lf 12953460909) (lf 12953460909)) (node (lf 16040845519) (lf 7674584207470803320854) (lf 16040845519) (lf 16040845519)) (lf 132507124760752)) (node (node (lf 102815008792731) (lf 7822284277342989189172) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515701) (lf 6493920521460625080328) (lf 1515701) (lf 1515701)) (node (lf 14966907031) (lf 1071957877122252832) (lf 14966907031) (lf 14966907031)) (lf 3211535))) (node (node (node (lf 11074084997) (lf 136350985674796) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 7379562422871689527354) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 6272559594774731063308) (lf 117111478853765) (lf 117111478853765)) (node (lf 8634112179769926238370) (lf 111063023042622) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302667) (lf 139654620864638) (lf 1302667) (lf 1302667)) (node (lf 8633913991695816810634) (lf 7822338331533634011208) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206509461699) (lf 6051252713483388846100) (lf 129206509461699) (lf 129206509461699)) (lf 129207784521898)) (node (node (lf 14295670933) (lf 1144050655263965212) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 9371999948313946046548) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595529) (lf 891813891356016662) (lf 132505178595529) (lf 132505178595529)) (lf 8523800679)) (node (node (lf 17594132414484) (lf 8412670159695316156468) (lf 17594132414484) (lf 17594132414484)) (node (lf 12550815898) (lf 7969669054559328321544) (lf 12550815898) (lf 12550815898)) (node (lf 14564368585) (lf 8781650066171335786528) (lf 14564368585) (lf 14564368585)) (lf 3195163))) (node (node (node (lf 1630343) (lf 136351924568071) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 8634031091878768312378) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106405347334) (lf 6272586616372495335436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 531481387455791142) (lf 936859785516154954) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 3288473609) (lf 6863008536317934354460) (lf 3288473609) (lf 3288473609)) (node (lf 96768634470564) (lf 8486484168583169130568) (lf 96768634470564) (lf 96768634470564)) (node (lf 43985633050636) (lf 7231916391796985692180) (lf 43985633050636) (lf 43985633050636)) (lf 110621361578709332567638062)) (node (node (lf 12282224791) (lf 9371846803936382615596) (lf 12282224791) (lf 12282224791)) (node (lf 3557064724) (lf 9372026973210245202010) (lf 3557064724) (lf 3557064724)) (node (lf 14295916739) (lf 7969930271034297679894) (lf 14295916739) (lf 14295916739)) (lf 69826438225983)) (node (node (lf 4228128799) (lf 8634112153373526245428) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608588390430) (lf 7969714090555602108424) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999919527894007962) (lf 7969885242734605287460) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162411)))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 4362346525) (lf 7527172402059630149686) (lf 4362346525) (lf 4362346525)) (node (lf 13624713411) (lf 891813890416492552) (lf 13624713411) (lf 13624713411)) (node (lf 17114587295) (lf 7969885243834116915238) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217707533) (lf 136353669611527) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450151) (lf 8043681241621995257920) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 7305658327697637818380) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974503) (lf 1071971067906097214) (lf 1974503) (lf 1974503))) (node (node (lf 1812127763) (lf 8486421093999130017820) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 8855392030659290234956) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 7674755343157132083220) (lf 6375989319) (lf 6375989319)) (lf 9372026984762097385646)) (node (node (lf 972865490509791368) (lf 9371999926323713490988) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1107986125593821334) (lf 5682227753418909384712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 972894631594852500) (lf 6494001599448057430048) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178761))) (node (node (node (lf 7158066364012550996100) (lf 819740903148535836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 9371900852629469298742) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 7674737322161552801800) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024035) (lf 972878686393663536) (lf 6913024035) (lf 6913024035))) (node (node (lf 253969) (lf 136354877718539) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 1117012567240949824) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 7305793435686459179020) (lf 50032947060803) (lf 50032947060803)) (lf 61030076604459)) (node (node (lf 46732801122309) (lf 8855464061865049227292) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607917) (lf 9371927890719907987540) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465225) (lf 7305658333195195957270) (lf 5436465225) (lf 5436465225)) (lf 811091)) (node (node (lf 120409073901723) (lf 7527172400960118521908) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 7453151213295266594824) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568621060246) (lf 972865486348337184) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 1035926877187244043) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 8486367067296275890234) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167502018) (lf 7231790286609372577804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778798116) (lf 130854232637502) (lf 6778798116) (lf 6778798116))) (node (node (lf 1433735) (lf 8043555121041219354652) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 8633995070778330677320) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 720657308400746516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826572574827)) (node (node (lf 1237015) (lf 1116991675177533484) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8486529214475047567450) (lf 12148170915) (lf 12148170915)) (node (lf 941365585509941392) (lf 891795194289569814) (lf 941365585509941392) (lf 941365585509941392)) (lf 2040055)) (node (node (lf 88521223397525) (lf 9371900851529957670964) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 7231817306008113594376) (lf 35738356244535) (lf 35738356244535)) (node (lf 50033349713947) (lf 7305703376888051138596) (lf 50033349713947) (lf 50033349713947)) (lf 3326235))) (node (node (node (lf 9740205138888510980100) (lf 1035933474257109003) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 8634058113476532584506) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 7674539165976971395084) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911015) (lf 1071971072872398928) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436219409) (lf 1116992773615435804) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 8486529204579442917448) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 882806691967041556) (lf 13758980293) (lf 13758980293)) (lf 132507192090831)) (node (node (lf 14563860629) (lf 8412670155297269645356) (lf 14563860629) (lf 14563860629)) (node (lf 828761849185206420) (lf 9371981942711529554020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728659) (lf 828750302701420570) (lf 1728659) (lf 1728659)) (lf 69826371108926)) (node (node (lf 6375596059) (lf 8855491096656953032756) (lf 6375596059) (lf 6375596059)) (node (lf 4362584112) (lf 828753600028393480) (lf 4362584112) (lf 4362584112)) (node (lf 1745101) (lf 8781587017975575740452) (lf 1745101) (lf 1745101)) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (node (lf 12953329823) (lf 8486403093894271664182) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 1071957875511640072) (lf 14161600707) (lf 14161600707)) (node (lf 6376005665) (lf 792726997066711082) (lf 6376005665) (lf 6376005665))) (node (node (lf 81000833945388945089052676) (lf 1035947767908483083) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 1117002671636152384) (lf 11879620745) (lf 11879620745)) (node (lf 13490512069) (lf 792710504392294412) (lf 13490512069) (lf 13490512069)) (node (lf 16712081637) (lf 7969930296323065118788) (lf 16712081637) (lf 16712081637))) (node (node (lf 14161191059) (lf 8412670146501176623132) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 8634103159368411021388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448519) (lf 7231817313704694988822) (lf 14027448519) (lf 14027448519)) (lf 7584202832)) (node (node (lf 972878685320413320) (lf 7822239241346715402292) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953526455) (lf 828739306377019400) (lf 12953526455) (lf 12953526455)) (node (lf 16577716441) (lf 828759099197227040) (lf 16577716441) (lf 16577716441)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 1035913683047514123) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 8855464076158700388406) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 7969930263337716285448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 7305793455477668479024) (lf 15772459235) (lf 15772459235))) (node (node (lf 647199) (lf 136355146186763) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 9371972915721065496640) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979607107) (lf 7231799298206673846292) (lf 58829979607107) (lf 58829979607107)) (lf 58830449360938)) (node (node (lf 14295408787) (lf 8855473069064303984668) (lf 14295408787) (lf 14295408787)) (node (lf 16174686353) (lf 1117018066141347924) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 828755799991205910) (lf 7583965261) (lf 7583965261)) (lf 2023651)) (node (node (lf 8043618172539944263818) (lf 1117002670830846004) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576115739) (lf 5682272789415183171592) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 7969876233336327274528) (lf 1777753) (lf 1777753)) (lf 3277077))) (node (node (node (lf 1105927) (lf 136351522578484) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 8412616119798322495546) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 7969660049559096819724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 972885284000301124) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695919) (lf 7527082315773431414812) (lf 1695919) (lf 1695919)) (node (lf 26391299309604) (lf 8043735289215570313288) (lf 26391299309604) (lf 26391299309604)) (node (lf 1679437) (lf 8191075026037589147668) (lf 1679437) (lf 1679437)) (lf 69826572574799)) (node (node (lf 1252030385236402182) (lf 1116994973712465964) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12282388627) (lf 9371972930014716657754) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823225868432) (lf 7453367393773962166294) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 17114783927)) (node (node (lf 88521223348365) (lf 8855419039062914973748) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 6125039683181291503624) (lf 69823350956087) (lf 69823350956087)) (node (lf 50033282596890) (lf 972878685588357156) (lf 50033282596890) (lf 50033282596890)) (lf 3227941))) (node (node (node (lf 1187977) (lf 1035937874786959432) (lf 1187977) (lf 1187977)) (node (lf 10847144912193109417990) (lf 1117018064396517434) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007486173379) (lf 6493974566855176880140) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 891820483057057854) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 1116994972638724124) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 9371972920119112007752) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 1071957876316946452) (lf 114912724033677) (lf 114912724033677)) (lf 140203907735727)) (node (node (lf 12416376969) (lf 9371900847131911159852) (lf 12416376969) (lf 12416376969)) (node (lf 34638307581975) (lf 1117024664284954724) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369477) (lf 7674638252865355120666) (lf 48933972369477) (lf 48933972369477)) (lf 17114775774)) (node (node (lf 10805829787) (lf 9372026952319524274228) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 7674593206973476683784) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826911) (lf 882806693175001126) (lf 1826911) (lf 1826911)) (lf 3162431))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 8486340043499488362550) (lf 14966579351) (lf 14966579351)) (node (lf 106115221553312) (lf 7305676339897124077576) (lf 106115221553312) (lf 106115221553312)) (node (lf 8523603999) (lf 1071957877524906022) (lf 8523603999) (lf 8523603999))) (node (node (lf 352267) (lf 1035940071326973963) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 1117021362931449914) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 7453205258689818394636) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 1071964470836232254) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 1116998271173656604) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 8855491107652069310536) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 7674728321559367811092) (lf 5436465227) (lf 5436465227)) (lf 140203773485231)) (node (node (lf 14563942549) (lf 1117012565898772524) (lf 14563942549) (lf 14563942549)) (node (lf 101717107859607) (lf 1144050660230021222) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734747664404) (lf 999883785980330010) (lf 46734747664404) (lf 46734747664404)) (lf 3195139))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 864779649745649808) (lf 8412634131997808754742) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1613893) (lf 1071931485487349768) (lf 1613893) (lf 1613893)) (node (lf 51682952740896) (lf 936842186350641194) (lf 51682952740896) (lf 51682952740896))) (node (node (lf 95118293049477) (lf 136354743771236) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589961) (lf 8486457142587358347328) (lf 12416589961) (lf 12416589961)) (node (lf 14027399365) (lf 909828289194442764) (lf 14027399365) (lf 14027399365)) (node (lf 16712081609) (lf 8781623065464292442182) (lf 16712081609) (lf 16712081609))) (node (node (lf 7748434236364146507923) (lf 8412697168098940895260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 9371999943915899535436) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 7674566193072293806102) (lf 16040714443) (lf 16040714443)) (lf 16175194289)) (node (node (lf 85231410240267290920763402) (lf 8633913994989921583156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 5682263782215928414216) (lf 16711622839) (lf 16711622839)) (node (lf 14967005383) (lf 891813892027105312) (lf 14967005383) (lf 14967005383)) (lf 3260685))) (node (node (node (lf 4630683653) (lf 837764098019508268) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338083) (lf 1117021362663014454) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 5903624713299868942348) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 8781587024572645507120) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 139654620758023) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 9371999937318829768768) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410282221763) (lf 7231817312605183361044) (lf 120410282221763) (lf 120410282221763)) (lf 130857656139978)) (node (node (lf 14295474325) (lf 9371999917527620468764) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 9371981933915436531796) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 7969786155846221561878) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1728691)) (node (node (lf 18143888236557) (lf 1117004869854134324) (lf 18143888236557) (lf 18143888236557)) (node (lf 32438948806682) (lf 7305586267904576503816) (lf 32438948806682) (lf 32438948806682)) (node (lf 16711885001) (lf 7969930276531855818784) (lf 16711885001) (lf 16711885001)) (lf 3277079))) (node (node (node (lf 1122439) (lf 900822189384204346) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 7822338323837052616762) (lf 12148056197) (lf 12148056197)) (node (lf 12027628456416746422278) (lf 7674521151578461880332) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 531485236082262086) (lf 972886383511928902) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 3288473613) (lf 8855247889082935050268) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 1117009269242888264) (lf 97318390292621) (lf 97318390292621)) (node (lf 43985633099844) (lf 7674593213570546450452) (lf 43985633099844) (lf 43985633099844)) (lf 69826438291535)) (node (node (lf 1499287) (lf 8412616112101741101100) (lf 1499287) (lf 1499287)) (node (lf 3557179428) (lf 1117021365078933594) (lf 3557179428) (lf 3557179428)) (node (lf 6107586627) (lf 7969885235038023893014) (lf 6107586627) (lf 6107586627)) (lf 136905708208312)) (node (node (lf 1302559) (lf 8855464075059188760628) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 7305631303900850290696) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 1071946878650138660) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 4362346527) (lf 8412580088802280210486) (lf 4362346527) (lf 4362346527)) (node (lf 5033746499) (lf 7674638242969750470664) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 7305793449980110340134) (lf 14967070927) (lf 14967070927))) (node (node (lf 1400971) (lf 136353133191244) (lf 1400971) (lf 1400971)) (node (lf 11208532105) (lf 1144050657277231162) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 738667308863750156) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 972888576092618814) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 8633977032190565351452) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 9372026963314640552008) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 7674737328758622568468) (lf 5302214727) (lf 5302214727)) (lf 9372026984762366017710)) (node (node (lf 14564139169) (lf 1117018063456993324) (lf 14564139169) (lf 14564139169)) (node (lf 1107986675685277846) (lf 1144050660901109872) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14564368533) (lf 7231862355198526914592) (lf 14564368533) (lf 14564368533)) (lf 3293443))) (node (node (node (lf 1335443) (lf 100064618266635) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 8486457137089800208438) (lf 3422904355) (lf 3422904355)) (node (lf 55530505150531) (lf 7969876220142187741192) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181475939) (lf 882806693846089776) (lf 7181475939) (lf 7181475939))) (node (node (lf 7526974222789667537028) (lf 1080990361923141643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 828759099600830600) (lf 8412697187890150195264) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 882782497342472204) (lf 1663051) (lf 1663051)) (lf 1117024664420122824)) (node (node (lf 46732801122323) (lf 9371927859933582409756) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 8634058127770183745620) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 7969732112650693017622) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974947)) (node (node (lf 102814874558611) (lf 8043645206227906461748) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 828743704423596040) (lf 16711622837) (lf 16711622837)) (node (lf 16577519767) (lf 882793492458749984) (lf 16577519767) (lf 16577519767)) (lf 3244303))) (node (node (node (lf 13221568645) (lf 136350984929291) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404677) (lf 7822284280641524072506) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377247941) (lf 6493920523659648335884) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 114361557975102) (lf 1876069) (lf 1876069))) (node (node (lf 1433739) (lf 6641602571436743295004) (lf 1433739) (lf 1433739)) (node (lf 8633913990596238000266) (lf 8043699260418551283784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314800843) (lf 6125039689778361270292) (lf 129207314800843) (lf 129207314800843)) (lf 1071985919098699946)) (node (node (lf 99516339626117) (lf 7379508371979579588652) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405347) (lf 1117024663211212884) (lf 3691405347) (lf 3691405347)) (node (lf 114912724066449) (lf 936849887629803542) (lf 114912724066449) (lf 114912724066449)) (lf 8523800631)) (node (node (lf 17594132414476) (lf 8486457135990288580660) (lf 17594132414476) (lf 17594132414476)) (node (lf 12550750362) (lf 8781325793804024987656) (lf 12550750362) (lf 12550750362)) (node (lf 16711885013) (lf 828753601907441700) (lf 16711885013) (lf 16711885013)) (lf 3244315))) (node (node (node (lf 1122313) (lf 136351924568075) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 1117009268303364154) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 828747003226963980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007367) (lf 972888582535184458) (lf 15504007367) (lf 15504007367))) (node (node (lf 5435957257) (lf 7084369465202851627036) (lf 5435957257) (lf 5435957257)) (node (lf 96768634470540) (lf 8634058121173113978952) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724082885) (lf 7305703368091958116372) (lf 114912724082885) (lf 114912724082885)) (lf 110621361578709332299202606)) (node (node (lf 10805764245) (lf 7822338316140471222316) (lf 10805764245) (lf 10805764245)) (node (lf 99517816152213) (lf 1144050659424714842) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 8781587010278994346006) (lf 14295916691) (lf 14295916691)) (lf 69826908110942)) (node (node (lf 6375612447) (lf 8855473082258443518004) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 828752500516749320) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1794261) (lf 8781541981979301953572) (lf 1794261) (lf 1794261)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 7822320307239519846454) (lf 4362346513) (lf 4362346513)) (node (lf 14161584323) (lf 909828288926007304) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530023070) (lf 8781541983078813581350) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 42333143932933) (lf 136353670029396) (lf 42333143932933) (lf 42333143932933)) (node (lf 1515687) (lf 8412616123096857378880) (lf 1515687) (lf 1515687)) (node (lf 48933166948361) (lf 765688906628022284) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999689) (lf 999917870841004094) (lf 16711999689) (lf 16711999689))) (node (node (lf 10134659219) (lf 8633995046589074866204) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 1117009269511323724) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 7969930269934786052116) (lf 7449731143) (lf 7449731143)) (lf 9372022478413690945710)) (node (node (lf 972878685320429716) (lf 1117024660526858284) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115288719541) (lf 5903588682303826657288) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564352199) (lf 7305658338692754096160) (lf 14564352199) (lf 14564352199)) (lf 3211529))) (node (node (node (lf 872488965) (lf 819740903416971292) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 1117012566569861174) (lf 15235063971) (lf 15235063971)) (node (lf 42336097181701) (lf 7969885227341442498568) (lf 42336097181701) (lf 42336097181701)) (node (lf 7181459523) (lf 882802288551772208) (lf 7181459523) (lf 7181459523))) (node (node (lf 647185) (lf 136354878021734) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 8634103152771341254720) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 7674737324360576057356) (lf 58829979623499) (lf 58829979623499)) (lf 60480320979018)) (node (node (lf 10182981046450943836164) (lf 1117018062383251484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132503030833297) (lf 8486529211176512684116) (lf 132503030833297) (lf 132503030833297)) (node (lf 7583965263) (lf 7674593214670058078230) (lf 7583965263) (lf 7583965263)) (lf 811059)) (node (node (lf 120409073868947) (lf 8412616116499787612212) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 7674512142180183867400) (lf 16711688377) (lf 16711688377)) (node (lf 1108004269683425430) (lf 999887084515213344) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 136351521865735) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 1116998273186922554) (lf 11611185315) (lf 11611185315)) (node (lf 7822338331541218279556) (lf 7305577262904345001996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 55531914428452) (lf 891820490707484740) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695879) (lf 8412490002516081475612) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 8855355999663247949896) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456714) (lf 7231844334202947633172) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 69826572574823)) (node (node (lf 10256632915856606773254) (lf 8412535047308448284716) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 8634103167064992415834) (lf 12148170899) (lf 12148170899)) (node (lf 8855378520966094717072) (lf 972859988790198294) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16712130743)) (node (node (lf 88521223397517) (lf 8412697181293080428596) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244527) (lf 7305604282303086018568) (lf 35738356244527) (lf 35738356244527)) (node (lf 51683154083914) (lf 101166076117028) (lf 51683154083914) (lf 51683154083914)) (lf 3178785))) (node (node (node (lf 1188989884648439812) (lf 136352327852096) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 30239724199971) (lf 8855419042361449857082) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893181639) (lf 6051252709085342334988) (lf 13893181639) (lf 13893181639)) (node (lf 16577781959) (lf 999917876880851032) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940489) (lf 9371765730346996776988) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 8634103157169387765832) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 891813891221798932) (lf 112713566560397) (lf 112713566560397)) (lf 132507192090799)) (node (node (lf 10805764233) (lf 8486457131592242069548) (lf 10805764233) (lf 10805764233)) (node (lf 99517749035156) (lf 8855491123045232099428) (lf 99517749035156) (lf 99517749035156)) (node (lf 14698569923) (lf 720660606935629850) (lf 14698569923) (lf 14698569923)) (lf 140204310388959)) (node (node (lf 4228112407) (lf 1117021362528796724) (lf 4228112407) (lf 4228112407)) (node (lf 4362584096) (lf 7231871349203642138632) (lf 4362584096) (lf 4362584096)) (node (lf 1745053) (lf 828755801064947750) (lf 1745053) (lf 1745053)) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 8633977046484216512566) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 882780298319216648) (lf 15235342531) (lf 15235342531)) (node (lf 5973352481) (lf 882806693443436586) (lf 5973352481) (lf 5973352481))) (node (node (lf 81000834017446539126980612) (lf 136354072313863) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450149) (lf 9371846814931498893376) (lf 1450149) (lf 1450149)) (node (lf 110514274869385) (lf 7305703363693911605260) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175112393) (lf 8191291225207982391364) (lf 16175112393) (lf 16175112393))) (node (node (lf 10403111059) (lf 8486457122796149047324) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 1117018065604477004) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966989007) (lf 7674539171474529533974) (lf 14966989007) (lf 14966989007)) (lf 7584202800)) (node (node (lf 1269787) (lf 1116992775226048564) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 7305541231908302716936) (lf 12953526455) (lf 12953526455)) (node (lf 14967054487) (lf 7305703374689027883040) (lf 14967054487) (lf 14967054487)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 136349911056391) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 1117018064128081974) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 8191327221019652587528) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 7969876242132420296752) (lf 15369789635) (lf 15369789635))) (node (node (lf 647215) (lf 136355146457194) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 1117019164310814784) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 7674521155976508391444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 495454789460115498)) (node (node (lf 99516339626131) (lf 1117019161894895644) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607889) (lf 9371972926716181774420) (lf 132504104607889) (lf 132504104607889)) (node (lf 5436448785) (lf 7453250300183650320406) (lf 5436448785) (lf 5436448785)) (lf 2023635)) (node (node (lf 8043618171440365453450) (lf 9371846808334429126708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 5903633718300100444168) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 8191237162221244547104) (lf 5973385289) (lf 5973385289)) (lf 3293461))) (node (node (node (lf 73735) (lf 954863185621057590) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 8486403096093294919738) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167501956) (lf 8191020978444014092300) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909249589412) (lf 999906881764573252) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7600842271574581133446) (lf 7822230220953321111580) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26391299309580) (lf 8412670170690432434248) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535388921925) (lf 7305649324896429572116) (lf 44535388921925) (lf 44535388921925)) (lf 69826572574767)) (node (node (lf 12282159251) (lf 7379562415175108132908) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 8855473103149164445786) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 7674728322658879438870) (lf 1728595) (lf 1728595)) (lf 2023655)) (node (node (lf 10805813397) (lf 1117012566435643444) (lf 10805813397) (lf 10805813397)) (node (lf 69823350956079) (lf 6493974564656153624584) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967070923) (lf 1071957877390688292) (lf 14967070923) (lf 14967070923)) (lf 3309861))) (node (node (node (lf 13490069641) (lf 136352864206855) (lf 13490069641) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 9371972912422530613306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 828750301761896460) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941383) (lf 909834881834975294) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715081) (lf 9371783744745506291740) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 8634112164368642523208) (lf 3154468903) (lf 3154468903)) (node (lf 14027432077) (lf 891794094777942036) (lf 14027432077) (lf 14027432077)) (lf 140203773485287)) (node (node (lf 14563860617) (lf 8412697176895033917484) (lf 14563860617) (lf 14563860617)) (node (lf 531458844581576742) (lf 9372026978707803340900) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 46734814781461) (lf 101165405028378) (lf 46734814781461) (lf 46734814781461)) (lf 17114710238)) (node (node (lf 10805829783) (lf 1144050656874577972) (lf 10805829783) (lf 10805829783)) (node (lf 106115221553312) (lf 7969741112153366380552) (lf 106115221553312) (lf 106115221553312)) (node (lf 6376087631) (lf 891813892429758502) (lf 6376087631) (lf 6376087631)) (lf 3244351))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 1116994974383554614) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 828759097586614280) (lf 1597507) (lf 1597507)) (node (lf 69825364451407) (lf 936839987327385638) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 614411) (lf 136353132675079) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 9371999934020294885434) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 7674566187574735667212) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175128805) (lf 936857579513495614) (lf 16175128805) (lf 16175128805))) (node (node (lf 14027202705) (lf 9371810766343270563868) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 1117021363870974024) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8191237155624174780436) (lf 5436465223) (lf 5436465223)) (lf 140203773452495)) (node (node (lf 14563844233) (lf 9371927868729675431980) (lf 14563844233) (lf 14563844233)) (node (lf 100617327796375) (lf 1117024664687607914) (lf 100617327796375) (lf 100617327796375)) (node (lf 48384216432660) (lf 6125057710773940551712) (lf 48384216432660) (lf 48384216432660)) (lf 3227907))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 8633995060882726027318) (lf 2617548835) (lf 2617548835)) (node (lf 42336097181763) (lf 7305793433487435923464) (lf 42336097181763) (lf 42336097181763)) (node (lf 5906235424) (lf 1071950177185021994) (lf 5906235424) (lf 5906235424))) (node (node (lf 112711552835717) (lf 136354743484427) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515697) (lf 8634031095177303195712) (lf 1515697) (lf 1515697)) (node (lf 14564270277) (lf 936849886958714892) (lf 14564270277) (lf 14564270277)) (node (lf 2040049) (lf 8781650092559614853200) (lf 2040049) (lf 2040049))) (node (node (lf 1220629) (lf 8634058096983858167836) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 1117024662674341964) (lf 12953460911) (lf 12953460911)) (node (lf 14966972615) (lf 828752501456273430) (lf 14966972615) (lf 14966972615)) (lf 132507191877809)) (node (node (lf 85232590831888008332066826) (lf 1116994974249336884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 5903624711100845686792) (lf 12953526453) (lf 12953526453)) (node (lf 14161600663) (lf 936849888300892192) (lf 14161600663) (lf 14161600663)) (lf 3293453))) (node (node (node (lf 4630814725) (lf 900814488306286599) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404707) (lf 1117024661197946934) (lf 55528357404707) (lf 55528357404707)) (node (lf 112713432342661) (lf 6051198665889813790732) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772442819) (lf 107764488110142) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433745) (lf 139654620831870) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 1117024661869035584) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206375243971) (lf 7305604288900155785236) (lf 129206375243971) (lf 129206375243971)) (lf 130857656139946)) (node (node (lf 12147925125) (lf 1117024659453116444) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 8855491114249139077204) (lf 3557187619) (lf 3557187619)) (node (lf 114912858317001) (lf 101165136592918) (lf 114912858317001) (lf 114912858317001)) (lf 135255098540210)) (node (node (lf 15944730714125) (lf 9371864822732938641460) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 7453160220494521352200) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777865) (lf 8191291205416773091360) (lf 1777865) (lf 1777865)) (lf 3293463))) (node (node (node (lf 1237127) (lf 1053944576715079738) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 1117004870256787514) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 7969669056758351577100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 531485236082262054) (lf 999907981276201030) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 5435957261) (lf 1116991674103791644) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 9371900862525073948744) (lf 97318390243469) (lf 97318390243469)) (node (lf 43985633099788) (lf 8781397857995132813332) (lf 43985633099788) (lf 43985633099788)) (lf 69826438291503)) (node (node (lf 10671546515) (lf 8486403088396713525292) (lf 10671546515) (lf 10671546515)) (node (lf 3557179412) (lf 9371999951612480929882) (lf 3557179412) (lf 3557179412)) (node (lf 6107586579) (lf 8781541974282720559126) (lf 6107586579) (lf 6107586579)) (lf 2089087)) (node (node (lf 2214846491) (lf 1117018063993864244) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 7453205256490795139080) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245001371) (lf 7674728330355460833316) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 35736342732817) (lf 8486367065097252634678) (lf 35736342732817) (lf 35736342732817)) (node (lf 5570650179) (lf 7969786148149640167432) (lf 5570650179) (lf 5570650179)) (node (lf 17114587355) (lf 7969876236634862157862) (lf 17114587355) (lf 17114587355))) (node (node (lf 1663115) (lf 1035944469373550603) (lf 1663115) (lf 1663115)) (node (lf 1368229) (lf 7527172407557188288576) (lf 1368229) (lf 1368229)) (node (lf 48933166964745) (lf 8191093036038052151308) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081639) (lf 972891874627551294) (lf 16712081639) (lf 16712081639))) (node (node (lf 1812111379) (lf 1117002669220233244) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 1144050658216755272) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 7969885233938512265236) (lf 6375989323) (lf 6375989323)) (lf 8855513644349823500462)) (node (node (lf 14564139145) (lf 1117019162968637484) (lf 14564139145) (lf 14564139145)) (node (lf 9076626847213796245654) (lf 5460866824533992112136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 7674584212968361459744) (lf 119311307415701) (lf 119311307415701)) (lf 3318163))) (node (node (node (lf 1597587) (lf 109960223064075) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 8634031089679745056822) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 8191237149027105013768) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806339) (lf 891813893100847152) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046280383705464964) (lf 136354877718535) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 8634058116775067467840) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 936825693676224524) (lf 50033081294923) (lf 50033081294923)) (lf 1925227)) (node (node (lf 29139004465157) (lf 8486529180390187106332) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686381) (lf 8855419056655101018196) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 8781388851895389683734) (lf 1712209) (lf 1712209)) (lf 974931)) (node (node (lf 120409073885339) (lf 8633941016587685855284) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 7231790284410349322248) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621060294) (lf 891800691847708704) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3260687))) (node (node (node (lf 10000375941) (lf 136350985707564) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 8043645209526441345082) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 828743704692031500) (lf 125907840311429) (lf 125907840311429)) (node (lf 55531981545509) (lf 118759604551742) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695883) (lf 7527046286976412385308) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 8412634141893413404744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 6272613642368306118676) (lf 129207314768067) (lf 129207314768067)) (lf 1957999)) (node (node (lf 117110136283269) (lf 8412526040109193527340) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 9372026969911710318676) (lf 12282405043) (lf 12282405043)) (node (lf 132505178546321) (lf 972878684648833046) (lf 132505178546321) (lf 132505178546321)) (lf 7986798647)) (node (node (lf 15944663597068) (lf 8634031088580233429044) (lf 15944663597068) (lf 15944663597068)) (node (lf 102816283967642) (lf 5903651732698609958920) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 765702100767555620) (lf 1794139) (lf 1794139)) (lf 3277083))) (node (node (node (lf 1188959098322862084) (lf 136351925231674) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125906229436549) (lf 9371900854828492554298) (lf 125906229436549) (lf 125906229436549)) (node (lf 113812943986883) (lf 693631312589963276) (lf 113812943986883) (lf 113812943986883)) (node (lf 16577847527) (lf 972891881070067792) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288604689) (lf 7527091322972686172188) (lf 3288604689) (lf 3288604689)) (node (lf 95119165653132) (lf 1117012567777820744) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027432139) (lf 7674638249566820237332) (lf 14027432139) (lf 14027432139)) (lf 132507192090855)) (node (node (lf 10134659209) (lf 8633995055385167888428) (lf 10134659209) (lf 10134659209)) (node (lf 101167217918116) (lf 8855473108646722584676) (lf 101167217918116) (lf 101167217918116)) (node (lf 1794259) (lf 8781623039076013375510) (lf 1794259) (lf 1794259)) (lf 69826908110910)) (node (node (lf 2080595991) (lf 1117019163505508404) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 7969732104954111623176) (lf 1581121) (lf 1581121)) (node (lf 1794253) (lf 7969930278730879074340) (lf 1794253) (lf 1794253)) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796176) (lf 8043681236124437119030) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 936849886690279432) (lf 15235326147) (lf 15235326147)) (node (lf 6376071249) (lf 7969930279830390702118) (lf 6376071249) (lf 6376071249))) (node (node (lf 42334217805837) (lf 136353669611531) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368201) (lf 8486403099391829803072) (lf 1368201) (lf 1368201)) (node (lf 48933703852041) (lf 7453250294686092181516) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040039) (lf 7674737355146901635140) (lf 2040039) (lf 2040039))) (node (node (lf 10403094675) (lf 1117004868243521564) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 1117012568046256204) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 8781650059574266019860) (lf 7449862223) (lf 7449862223)) (lf 1974385)) (node (node (lf 972878684649324680) (lf 1144050656337707052) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12416639157) (lf 6124949611188743929864) (lf 12416639157) (lf 12416639157)) (node (lf 14564352151) (lf 7674593220167616217120) (lf 14564352151) (lf 14564352151)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 954848891969896476) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 8486529194683838267446) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 8191246156226359771144) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459491) (lf 891809487940730928) (lf 7181459491) (lf 7181459491))) (node (node (lf 385035) (lf 1144040757645852683) (lf 385035) (lf 385035)) (node (lf 90068884478223274941366282) (lf 8855464081656258527296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829174300739) (lf 7969885229540465754124) (lf 58829174300739) (lf 58829174300739)) (lf 60480320978986)) (node (node (lf 10537312403) (lf 9371972895929856196636) (lf 10537312403) (lf 10537312403)) (node (lf 12953460881) (lf 8634103163766457532500) (lf 12953460881) (lf 12953460881)) (node (lf 5436448841) (lf 7969741119849947774998) (lf 5436448841) (lf 5436448841)) (lf 679987)) (node (node (lf 6862900449933387776138) (lf 8486403092794760036404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2039993) (lf 7969660047360073564168) (lf 2039993) (lf 2039993)) (node (lf 1108007568620961942) (lf 7305793446681575456800) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 136351522545716) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 7527172404258653405242) (lf 12148056227) (lf 12148056227)) (node (lf 8412634141899923931268) (lf 7453151215494289850380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778552356) (lf 909834889216999492) (lf 6778552356) (lf 6778552356))) (node (node (lf 1433759) (lf 8633850931400998748188) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 1117004871196311624) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058123378647646346) (lf 7305631310497920057364) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129856897103)) (node (node (lf 1252017190627065862) (lf 8633895976193365557292) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550856883) (lf 8855464095949909688410) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823360118928) (lf 999881586957074454) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17114783975)) (node (node (lf 10805813403) (lf 8486484157588052852788) (lf 10805813403) (lf 10805813403)) (node (lf 35738356244511) (lf 7674539163777948139528) (lf 35738356244511) (lf 35738356244511)) (node (lf 51683154083866) (lf 891813892295540772) (lf 51683154083866) (lf 51683154083866)) (lf 3244321))) (node (node (node (lf 1188989885118226438) (lf 136352327270411) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10846928735012479320070) (lf 1117012566838296634) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503794375) (lf 6125039685380314759180) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1071975470918910040) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805715085) (lf 7084387479601361141788) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 8855464086054305038408) (lf 3288719399) (lf 3288719399)) (node (lf 13758980237) (lf 936849887495585812) (lf 13758980237) (lf 13758980237)) (lf 140203907735783)) (node (node (lf 12416458903) (lf 8634031084182186917932) (lf 12416458903) (lf 12416458903)) (node (lf 101167217803412) (lf 1117021365750022244) (lf 101167217803412) (lf 101167217803412)) (node (lf 14698569875) (lf 7305631313796454940698) (lf 14698569875) (lf 14698569875)) (lf 140204243271902)) (node (node (lf 6375596055) (lf 9371999930721760002100) (lf 6375596055) (lf 6375596055)) (node (lf 35738289045536) (lf 7305658325498614562824) (lf 35738289045536) (lf 35738289045536)) (node (lf 1679517) (lf 7453250308979743342630) (lf 1679517) (lf 1679517)) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 1117002670965063734) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 891787497708175368) (lf 14161633475) (lf 14161633475)) (node (lf 6308954192) (lf 936849888971980842) (lf 6308954192) (lf 6308954192))) (node (node (lf 95117487743109) (lf 136354072682586) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416491657) (lf 7822338327135587500096) (lf 12416491657) (lf 12416491657)) (node (lf 14027399367) (lf 101164465504268) (lf 14027399367) (lf 14027399367)) (node (lf 1974501) (lf 8781623064364780814404) (lf 1974501) (lf 1974501))) (node (node (lf 12013723795) (lf 8634031075386093895708) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 8634112166567665778764) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040730831) (lf 8191048005539336503318) (lf 16040730831) (lf 16040730831)) (lf 62129789599792)) (node (node (lf 50029859676187) (lf 7379535397975390371892) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184567) (lf 7453115184498247565320) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577667271) (lf 7674638256163890004000) (lf 16577667271) (lf 16577667271)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 136349911932956) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 9371972910223507357750) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 8781623031379431981064) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 7674737344151785357360) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 136355549077616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 9371981922920320254016) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 6272586620770541846548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411962059)) (node (node (lf 117110136283283) (lf 9371981903129110954012) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 8634112170965712289876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7583965257) (lf 7231916392896497319958) (lf 7583965257) (lf 7583965257)) (lf 2023603)) (node (node (lf 8043618172539877081226) (lf 8412634130898297126964) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820293674) (lf 6124994647185017716744) (lf 34088820293674) (lf 34088820293674)) (node (lf 14564368585) (lf 7674737335355692335136) (lf 14564368585) (lf 14564368585)) (lf 3162391))) (node (node (node (lf 188423) (lf 136351656763446) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 8633977048683239768122) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 8781316788803793485836) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1071964475802632260) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 8412526031313100505116) (lf 1187857) (lf 1187857)) (node (lf 24741830492172) (lf 8486457146985404858440) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388921869) (lf 7674584206371291693076) (lf 44535388921869) (lf 44535388921869)) (lf 69826438324327)) (node (node (lf 1237139) (lf 1116998272247398444) (lf 1237139) (lf 1237139)) (node (lf 12550824083) (lf 1117019166055645274) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 7969876227838769135638) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 10805813389) (lf 9371927873127721943092) (lf 10805813389) (lf 10805813389)) (node (lf 69823350956063) (lf 828750301493461000) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070875) (lf 882795691482005540) (lf 14967070875) (lf 14967070875)) (lf 3162407))) (node (node (node (lf 1646729) (lf 136352864723016) (lf 1646729) (lf 1646729)) (node (lf 12282290339) (lf 8855473085556978401338) (lf 12282290339) (lf 12282290339)) (node (lf 15503843527) (lf 720652910354235404) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941351) (lf 936856480001851454) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 7379562406379015110684) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 8855473093253559795784) (lf 4228243499) (lf 4228243499)) (node (lf 13758931085) (lf 936830091722735636) (lf 13758931085) (lf 13758931085)) (lf 131407411994831)) (node (node (lf 14564139159) (lf 8486484153190006341676) (lf 14564139159) (lf 14564139159)) (node (lf 531458844581576726) (lf 1144050660095803492) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 48933972254741) (lf 891813891624452122) (lf 48933972254741) (lf 48933972254741)) (lf 140204243271902)) (node (node (lf 14966595743) (lf 7379535399074901999670) (lf 14966595743) (lf 14966595743)) (node (lf 12953518256) (lf 8781397851398063046664) (lf 12953518256) (lf 12953518256)) (node (lf 8523604059) (lf 909828290939273254) (lf 8523604059) (lf 8523604059)) (lf 3309887))))))
set_option maxRecDepth 524288 in
private def p33371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2038c05d00e1069604181a484ef018413b409d8102027215bc085056d069e04181a68353020c0d4446980c611a2233c06308cd02660408098897f021c25f446580c61192236c06308d911ae031846a84fb018413e415780be055a0acc05f02b1056e02f815a82ab017c0aa44bd810e12f204dc0810135209629d84e48573021415c4787904e1e1a3edc8270fb51ee641387b8904320a478e478190521e0240fc8291041203e414880e8fbb207c41247d9903e1f723c2c82b0f091e4641587d8802b1e4400a478d8f1a00523c5c78b00291e1e3c380148f0b1e1400a47818f020052037c0e900ba01ba7d8c3bd03e20bfc1f44f1b80c23c6a798c11300be3cc27d6c1e71f593ebe3a985c08ab702342ad44d1811e1342058c089016102be04480ae89a7023c26944d7811e135a143c069050d0b3e04682ce858f023416342c9811a0b22165c08d05953ade0468eb6859b0234166448180d61202056c089015902ae04480aa9d63022c75841b9811606e20dbc08b036d06f604581bc9d5701a47554f558e9e1ce2037cf5500dd3eb6041810f038606927d5c64700653ea6301876c9ea303ac7a84fa785f203bc1f8831a9f4b01740374fa38e46156240bc56f0bd51ffe40f87fe9003200440b47c990521f227d0c08101ca0b6401f80989f3f04340aa4f9d8116080c7c64f9b83fa03727ccc16f0b693e5e0ae81249f2b11dc2da4f15861e1c5205fc0bf0e323c522e9c5d30e7109e603082789f271d2c3b647af8f5e02fa7c8c06106f609ea7c7c1070a3603727c6c10711ef147406e47df8fbe0272475c8eb07b623da7c5c32701b9208e15384008f77208c3dd4f89810a3d4a7c2c8050f2509ee13d80be9e370bf478d4811905620423d4c08d060e037226ac08f09a901ce02e80bf0f5220a43c98073000a1f9a403c33501b91eb605f87a90f5a20a44138793100e3e1423244d9811e13627c3c069061203727c0c1f101063e027c2c00700e53e0e1bd8f269f03044c1bd8f529eff00d404e48198a0a017420688189efb017440cc48d08cd151640c85448f671ecc05f4f7b817e1ea4414879300e53de602e81569e3b1ea405f4f159e2a0c7a3f3cf1d04f11e9e3d387e69eeb01747ba4f778f2e1fda03bc05d00ed3dd601c806e9e8703a417b8f269e730fc418f4f2780ba3ce440f87e704ee003c0028f269e7301743cd87c71e8509ee79c827a9ee701740ad4f718f861f32795c015017e3cac3c247f1903e1fc2796c08d1e59200e4138802901b200440647df8fbe02fa3d5c7ab017d3d567aa82169edf1e5c3d142b5810a0ad27b6c3d907e53d3e3f887a7903e1e9a173c08901f20b9c7a747b18f6202fa7b5c34506cd3da634987149ecf0a841784f6585120e2a7b1c29d07fd3d8679984049ebf0d2c1f183c09e6703dc7994f5d8abe1ce27adc51f01b93d6629586149e2303140658f109eaf0d141b247ed856e02fc79587ec8fd720a43f547e3904e1f8a7aac7d70f2f209c3cb4f5180c23d427a9c05f1e6d1fd63f687f506393d4601b806e8f4320ac3d04f179e2e0c727a7c05101553ce679c87e29e8f01847a34f3583ce071405f809b0fbf1ea4414879e8f1f039416c831c8f071f7c3f387830f1e1e4c4058f349e9b1eb405f4f359e6a01ca7a5c827100d3d263f3881f10153d1e11582789e8b10342364f4380de000c0aa4f4181320c6c79fc7a10feb20ac3fa4f3d811e146406e4f3b9e7602fa79bcf37017d1f0e41387c29e771f0c79cc8270f593cde3d78ed902a91fe63c787f89e6b001c2334f338112076c78847bf90521efa794c05f1e513c4e03780bf1e261e4a3e7c8230f9d3c8e79187de9e6307bc0aa4f2f90521f7a3e5c82b0f953cb611882ce900b20a44024f2b90561eaa0ddc08b03753ca60898789817e1eb43c487c302ad1f163e288230fc93c9e0aa806f1e4b1efc791c8290f251ede41587b69e431e3c3f34f1f8c5a1ad278ec7e7017e1e3c3d841bf811606fa78dc22b04ed06fe08e81be9e330c6c78bc0bf1e2b1fcc789c8290f513c4602780aa9e1f1d2c3b74f0d811606fa785c6f70ef117062e08764847708e411d87469e1314fc30f4f0780f60662782c7370bad3c0e0b2838e9e0306840e54eff820a089277ec34f06e13bee2af85d69df31d343b843af875e0dc277bc21307e93bd61d58ef386a2052c1b84ef187661d92777c7510ef13bb608284049dd70f2c1e6835d05910cf6774874686530cf419480dc9dd300b4017864a8ab70c3416445518aa203242ad4ee78e9a0f6c1be4ee5803600bc22a45b7883216da771c08f0a42106426c4ee1874e0dba76fc0c5019218543ac85b48ff720a43fd4ed59daa16d276ec06b0eba120276dc8091db3208c3e24675890219b433a87469daf0d441b74ed583fe1d6430a4ed3819e03540194235846608d43a34ed18e761d042d94ecf8bfe188a766c0c301a20892765c7510ec93b2628e85589d8f035c1124ec582060cfa761c30b0e2516de047852109a116c62db873d0b613b0628e8559018a185275ec08f08263af224cc51b00d6126420884809d7f147430a4ebd89da14642684ebb8ae215cc3a2836f04bb09bc12e80329d7312d42ea4eb7846e0b1a75ac4b50d713ace25a85da9d63048c0dc456d8ad615b40194eaf862e1c82756c34b07a60efa755c237061a0a1a754c31705b5) (ReplayFast.packedGroup 6 0x3d5a86bc089011a0bb26b8c089011a0bba661c5fb0bad20d66b890d7198620d487b90ef076e210a87bd0cf10860d2c1e081a11146023c045856f21ce17ac465907d8bf63be241ac83510c6172483e90ef82ee05c46374d71998635c487790f58b9243ce1db907ca1df218c1e988789ae3330c6b8859d0b92168c3bd90eea1e30acc1e24d719ae20ce41da8cc310c60f8c46587590ef235c418986cf0e3a230a877c86307c6232a1dac3b520f943b629d871e9ae30ffc0bb8402997f0224046808b18d635c40e48cbea1d70bbc14e82eca1d318e43a350e3811a022487150e7811e022c872c56f0c1e17aa871c32b05d943860b68400a1a318b432950cb84be0bba63fd0cb1af931be044808b18fe31ba6bac55f0bfe3ae263fd0d119a6071c63f4c6f98de35d286fc34b03420f0286ec5ff0bad436610f8400a1af435c66190d9040e087c0bb907d10c621e486dc3d307e9436686b80890116078c093814302e241f47b5885aa1af0224045817302f2078a661ccc3219e21ba639c1c9038631ca86ac55f0b05434e2af858099870edc4374c6f9986072463750d18386071462850cf8ea617243b250cd8196030411250cb993e07146d050c98dbe3c3a863c2b3077d431611e823f0e8d430e04282f50f6143060838556a17f018411387809fff10447ff50bd8a221034331846ca177198c23550b989a617bc26c50b7810e143c41050b581ca03bc5ca50b3844e0942858c3a9215f051c1bb50ad8d5e0b22855c10303fe0372854ce5b092639ba853c231058d429636a8b0aa14710dc32b509d80ce4272850c62d0ca9427e18b83f29c7b38f4232509d80d616c284dc5290eed426608280f718b1339e17b82fb19cd425e16982b4a12b1a041435085807e4212849c55f1d713fee07080351dfe154c0e08ffaa1231b1c77147bb8f7604d2847c10d0226310a846c7850f29422e01b8fa48f13017c3c4508984520b5c15a508785ea08a416982b6a10b137c16c809d1e7e0c72841c719063d41fe290907e9e7707a479d815aa05f1adc45bc2af079122ce1ab83c8913714ac761488f8c56194a442c14306e121ce12f836e90a7045c0db483b8da61dba1d7c3af0b9222ca1d7c083110a22dc04383af208a40bc44743af913620ec45980830102073c093813110e6214c39f83aea10318a436248739166408c7788872a0ff1064240507d8ea61d9222ec5bd0b0d114e229801f08b941ee18b90798a7e1c8283bc0fb015d41d602984f508261152839c34306c941c63a1865ca0df0edc3b2506d8bfe1882835c351079d0f0e1ec83c2a0d30204042903ca0cf0ea41bb506582ca418e3b085b8a0c31d841c6505f889241762b48592a0b7099c1bb505980fe066a82bc34307b60dfa82ac34f06e5414e226865ca0a31d840b2838ca09f0b0c1e7504d8da61ae2825c63b0d8941263b081650b8616ca823c34106cd41162ff85d8a0870ce420250418c7e18f40194807864a201a81fc6fb01b940f618b82dca07704c40e750398eb21dea81bc26706dd22ae16186c6910b22144558759010e021435c90358d9e1de2819c60f0ef540c616183c89137020c04385f50be2223c6c2889a915b0ccc39548858eb2020c043877b0ef217ec37885d9115a226c81485ef110940be2f6889aa05b0d141e2502b84620b22814c08701024092813c32b07fd409629d84e6a047020c0409021842607327a2c62d0d7536162af85da901701844058f4b1e423d3400582789aaf021c28888209a3f022407b80dc9a33014c05641f183e207bc6ab41f183e234640fb8d8483e307d40f881f91a3d355e0f981f11aad119e71e846691ef07fc08288f69db7017c7a28edb02a90fa617c83f107d1407e32086c49c7b3e140384e3b9c7a390424a8e3a9c7b12242478e3ca03b0124056501b840204740db45e58bca3ac280cc5df0c2a405e3ac8778a02b04841a881b680df0fc40f5806ea02707d41bd8154a02316740cd4fab8c923eaa807c64b0e8d106e20e841b0e8d40363ec878c9e473c8c13c500b89fa077c05650098a361202803c6f90eed40162af85d4a007089c7ba8f2304ed40061a7836e9fff126c2404ffd8de21b227cdc0671f353fee26d809a9ff318ac32a4fe981c23fa27fbc0db0aa53fd61ab83ce9fe71c4c3888ff18c821b2a7f7c6f301b93fb67dd84589fd718ec36547b98f721e8a7f4c0351f493f9e28d85529fcb0d141df4fe381f6078427e80ac9fc30de47984fdf882211527eec03108ad3f6e24b80769fb30d2c1e04545904215127b8c1571ee2069a7dbcfb70f693f5e3dd878a9e9f3d3c04c4fd585a202ba7dccfb900ed3f4e11a82709fa314a47e7c41109013f3620484669f971d643bb47f585ea1fd415b4fc98f8a3cc27e3c65b08b13f0e7e187a29f8b1e5c03b4fc38f2e3e927e0c41108b13efe7d287930f7e3c727dec7c302ad3eee20b84150e8d3ee63c98fb78f7e055a7a0c0e5007e0b647a04fb5820a154a7d9c53909c93e7e2af8f8f886216027c0c7c302a93dfe3f28ed902a90e463b0839287130e2439f83909e933d242334f4181023d023efc0810fbd1f9e03087e684f7018413d4f3581c63cd233ac06b0ce91e0e03187829e730be479c4f7d86023e027a2c50f1e893de60f48f9e9e8701ac7c74f1d83d23de2415c1e91e8520a62838f7c904f02047bf407580ba)) (q (ReplayFast.packedGroup 6 0x37647ba87930f7e056c1bd8e4c987b122424180d50186154c61e8c8299bb009400b8fc69907120c06a80c30ab21224012801723260354061855900d2019c02d8dfb1a92368c7d1872901d207a472f8e2d1f4a145418186630f2e3d34638d165001a11b261ec035007230f427e8ca0987b009400b845909f6196c645454181aa030c03580671cc6352c6d2855301d215046bf81131e3a3b643cc8fa5006a00ec65184fb1ca9150606a80c30aa645d48ca4533890601ac034806700ca009400b854117a614cc6098dfd1a96125c7518e65187a33d42c7818508b2369432d81e91bae3dd43c987bf02b60dec7244c3d8a6601ac5e980671a9601a46fe8541021a30f43c987bf2026392261ec06500d6422c60947b983921ee261bcc371aee071c6414c378392070c63848318d3e115a299c8310926125c5e985410a7e120c0358067004a005c2998c3d186e116466e4c3d81aa01ac03380650b8615a461e81930bda3b5261bcc370926125c035806719bb3a645d78d59031a00dc0868fbf1b6d30de24b806b00d2019c32d8c37031a33746998d9519c600dc0868fbe99fb17bc8ca4cdd831a196c035806719ba348c6948f750f361fe46a9806b00ce3ce41538d4099bb343c0358cfd0f263dd48458cdc99fb01ac3df815702b604341bd8cfc9a1f063403581f503d236ba61bc06b00d2019c6b28e131a1e37ac0868f750f261efc8098e888a6720c4249849717a614cc2a0848300d6009400b818903063a646e08f0d186e1162786c06700d635940f480691c26196c6f58f750f261efc0ad837b1d1130de03580691c26019c6b2917b0ec2462474448318a6e43d441885bd111230be2f98894906314dc5e9806500d630dc41885330a8230d40c4818d17622f94032806b00ce2f140f4810d00d22fdc3c48301183d20c6032806b010e020c4188c3117aa179c8ca4bd38a7e2f4c87a88be9853089c8b14bd3890a123429985370a8201948c88c11185e01942428067091a2f0c2458c2d031a06242cd8be3175e07a408681570f82204478685cf1ee22f4c2f38c29081a12f2786c06500ce2f0c0348bf501a200848cb8bd31e1a45bc8c48c1ca32f3df460e4f2983de3ca28cac0d1004217dc0dc5191804a005c241919123271a7c22c51918916162c61e918da31a463e3ac917aa31b0354068918b8bda18528c4c05b06f60c044168f3a979f212c42b824b11492e965c98ba7171e07145d24b9397262e540e38bce972707240e18b92a30f092c32b47b981361ee409a518580ca02040438831173613d460a518386060bdc60d8725180d46067518c1288cf004c0028466975f01ac5d7848d092634025d7c06b00ca2ec42428bae9d4712342498e54987b01ac0328c3d091a3a8a8bfc06b00d20194245849717ed45f60338d6b06f63a3a8bdc06b00ce15a42da51798e9645de36a876c9eff3dfc13e517581aa030c2f78552a2e70f6c77c5171821a1e228b7c06900ce0d5c1c9516d84d645ae838836e9f4703540618fa2a2d31e64404848d08ca001c03843e983d60fa28b3c76108353c96792815aa2cb0bdc405516385ee1f9a3c1c78304f14586167915f86ae0f2a8aec22710270c0c13c48039006204a8adced3090145662948480a2af1904366515589ea454e20984d0a2a31d6c3bc514f85f603947a64815897e1ba43ee8814a29b17440d4514b8ae210843a3514985fa09f28a3c1f502a93dc60f7811303863dc28a2c45100aa197237bc6f70eae1dda8a1c56922831d843a3513f8eaa44f61d18764a27710dc89cc62d0ca144de1cc8efca26b1d6c3bd513388661942898d1250e661ad2897c7330afa1952896c62b0ca144ae04b84eaa2531d842d7512786aa04fc1ba51258bfe1752891c6d1224318c435a511f81520bb288dc3db07e9446602980b09fe3023c0468ff0a22b0ffc189871c9bff397c60d84891cd137d66fa8dff0d663812882d10510894426044808d04d60bba882c089011a0cac12f82e89e47097c1bb4845a20a211443748699e4601c2432c5fb0c45211688283b10d4e211443480cf01821aac43285590a7e02240468ca71c3e0b5416b8e31053a3762882d107076244142f985ed1146213c88485f51085442644680890116025c0d08c6ca20b441c427910906960ec444c9105223243ec88d88bd0566445c465911d116a1d5c3bc86cf0d6e18b445488c3019e030488a868b0ab144560478089011a140488a84450a7e220a88ec74f0c621ce288dc08f011a1b2c31486410e721d3c45a4f0b8eae3c2a88cc55f0bde228a88bc34b07c6431a882d1070762033c0609105222e1aa42ab51178762441c4279105222e1aa44615117911a2264047802b0032023429d9115117a3fac454845b0872396288ac2b31c3d44164468899019e03040158019220a220a889c4390cad444629c871aa21f18ac39c510d8a7e1c6a885c53b0c3d442643191078762433a882c55308aa14dc2188e58a20717ec880c6cf0ef943fe21c8650a1fb18ac33250fb876243e619c83fe99a3171c2d94cc199a233040e28c4e9ba30d0c1b34ccf8eba3e5265fc24b1ead12ce25784b31e55326e16b82d31935323664682d51ba131e60468cbf18f207140e38cce98f332fc044808d1896070c63c4e23896a1ad26fbc13106cd34f615984b51c4634f41bd8df6a1ef12d435d50ef8486) (ReplayFast.packedGroup 6 0x1ac0338bc5021a20545ea81ef1f6e051240ac03d00ca01ac0338bc5021a01a45fb80d1004206e40e081350f6a1efc8098c1e831317b487a8894828b00f40e38134806b390c40a8baf006a120c032818d03122ec45d3403581aa030c2418baf0ab2205401a814500d601a4033806500b6005c5d68c1317e62f04608851303ee10247d187291bfe301c331846d101a30047f18b9a975f205401a806b00ca2ebc6098c11090a305a5d7c035102a45ec5d74c7180d601945f18be9090a2f92606c48517f5302660484851819300604082f701ca1eca5dcc2f717712ed60338065178612145e44baf80ca2ebc5da4bb985fa30025d5c7230e25205640a8e4317562ee4035818d0312335a5dcc8151c8601ac67a81851b492eae06a8bb90186120c2ac87170aa62eac01d88151c860514035820718e23e8c3948d0f1cd131c60f680e901aa030c2a9806b00b606246718fa31a22145c7d28793216e2084685808119d12ee65d58493102a390c0358e6303123432415c37b10552ece16c809c9757205401a8e4300d639540c48d0097530bdc79a4815891a12240a28513006a390c24180d5018601ac034806500b62ea40fb8815190637ec2ac8fa30e5237fc716866301d631c470748158906390c01a8489091a062440a4ba980ce35240c48cba902b20546824ba381aa030c2a94035802e120c01280351c86118e2c58454806b3f1c7218189231605148be85131f8e120c212806900ce2e8c40a8cbd19ca07dc01a8c5909ea344c1538cef010e016c70740358906109440a84db19c2038401a806919ca016c2318cde974701942898067176a2e8c8c484ed09f607dc5d98b8f01aa030c2ac806500d22ea402d8fa30e522ee45d590bd1e96453a8c5c14522fa3f1c7218065091a186c0c68ba6a31302040438b8f09ea2eca8becfc71c860514035916322fa343430d818d19ad45fe113827699c701a40358ce305ee0a9c676517d9f8e45ee0c48e42a2eb0acc756516f8e7616e28b2c6d507b63c3a8b1c483211703540618d529f8f120c721814500d6009400b858b08aa13e48458fc719ea398c0c2861b1b49422e0328025002e162c22a84f9182e2eb40c2861b17bd3f1e2418025002e390c2c584550bee13e40a285fb00d6019c010848d19ee054466e836f1f871d14786c73f0b713a967528c13092a3952752c48f090e304274fc2130c4d390e0a28e178bf64272707c0eb05ee20843c4879300063e926bbc06b1aee383c2478e11891a39ba707ce651bdf125c7314deb84561f9a6f4c24b06d5375e16c8fc3104d36de0fa8f829aef01ac0328c131832122c60b48318aaa009400b883088c70bdc11382d90fbe027423187a30fc609e268ac1af22bd340e6d3848d1b49339e6db848d1b7130fe3988366976f01ac0348e1322fe38422a0cdeb092e37a20a2c0650a66150461f8145175a2edc0c68ba700ca2ed42418bb180ce01945d181e901aa030c2ac8069175201ac5d8805b0e523e8c5d58bb919ce03bc28a8663101211b400680110f1120264048f4b1db23d340048156828b30fc2a0806b00ca05146098189186930fe87a80d501a201ac03385bb0b7a22542d88befa31e462a0a2c53321ea019c0328bef0b7616f43118895040e05140cc83b11a052fbe87a85330a82120c06a80c300d201945f78c1717e615647d18d7718352fbe0c48c3f0a8201941508bee998b1d0439d85b4987f120c06a80c30a8233142ac8729187e0624121806900ca0ab261fc0d50186120c2a08cc50ab23e8c87a8d15187e368e2de8894987f01a40328c3f17fa35de3318693116134562418d0981aa030c2f985529a0720fc1098874998b14cc87a8065198a30ec2de8487112a16446154cc580ca14cc0c48c16985f0a9c60645418a8230bc0c48cc499ff0c047c14cc5998a123c2a0853309060354061806919fe156470b82a11bde0a9c72180eb05ee45f48014cff998a123c2448533090643d401280170d2622c467f8d030d3e11648c7917b118e1d243b64d039d363e8c74f4cff891e122424180d5018601a43318e171aa6383a662cc2f21ea33142de8895029645ec42b876119e7374442f4cc58a8230bc299848301aa030c0358ea10ab23e8c3948ea51c8233140c18dc0998b01ac0348e1301d60c0c0338d6503d23e0c7444c2f8a66120c87a80d5018601ac6628d0d0aa6187c2de8c2e99d313c462a4cc58a8214cc2418489091e20546828d150b16331266fc2a119bd33861538cee998b123c2418489102a3454682806919ca019c65e818d19ba336466f80e903d23dd43c987bf02b60dec67f481581aa030c2a985590e523e8c27c8d0919d603ac40a84ef1a0520560348ce10cc60c0c28a806719760354061855309b6156438b80d301a2016c0108023010e103440a86af0d6633a416482d11e2e45d40f785f7037233122a0c53309060354061806b0a8233dc67a8553091213e467945418a820614299848301aa030c0358d771cca39bc244855309f2396a6bbc06b0a66120c06a80c3091e12547318e551aa713e42a9454180ce01942a081989a1f136c035806900ce016c244803b1bfa352c6d28e2f060603a40f48fa50f261e543cd8d570f421fe4730831f09e2084c04d8ca29907398c61ec4891cb11506299848300d2019c2e18541091230f47008d4d1b4e396407481e919ba))) (q (q (ReplayFast.packedGroup 6 0x404c01b80b90542362a312c4610312122401a803703ae01140c6810d190202e41508d8c88c32eb401a4157831200d40eb8045031a2eb42418489091a00dc086806b00d2339c6cb8157190e0a8405c8d8e82af055c1508d8e82af01a46cb803700b6089c3de84f5054e370c6cf8087081a42347a840b9844e02040708f750f261efc79790bf02ae118405c827883af385c0c481d7091e00d4246812700ce01940c982070c4914ce033806b231a16c20ebc18900ca075c24584870a6630ac1fdc48301aa03440358067004a005c2d883fb17de1152299c1d709060354061855307f717cc87a8da283af00d4093806700ca075c0c9431f81de1e220ebc04503120c7c3948035021a019461d850707f6034406182250a661edc3c480d100ca00d4022810d03120c7c61d850707f6030c11281ef03ae2f62394c06900ca2ff417b87288f6f01940798729854e303a299c08101062e840ea8bd887f701a40328bfd00b60fec6078c2305ee03cc1bd81f51e6e0e74416431f80ca01a45fe8045006a120c06a80c30aa62fdc611837b073a0ea410f85f310ba20cc0988850808b062401a848300ce019418f8bc1021a01146bb8c17090a141c608881103ee2054603872917361edc032831f090600d40338bc1021a01146bb8c170312121460885330f8201a45f9805b0b8633745f682270f0a10342798c149737019418f8483008a35dc60b8189090a3044012801708c51ede29987c10f6e0c7c0328189008a305c2428c11006a019c5e0810d0906020400091851736136c5ea481580ca019c5e0806917e6009400b82f701e61e242e1918509b61152408c31f00ca06240228bd3182d14ce18f80650312011460b803500ce2f04086853317a51ca6021829d17d9011624180d50186154c032831f09fa2e6c277818900ca0c7c60a850d010e136c01a9163182201142048067178204340348bf309060354061805b102215648c1872919fa301c5e880e503de1eaa408c08100d201945f980d300b6008c40887a10f0a205425f822718061abc5f682c905a20b8c04e80e5180d20e60f481df1f7a1e8a418c0d5018613ec418431f863e03a407580e10312123441c8e31193232cc6cd48398906035406188390e52156241cc31f01c20624246848300d635dc6418837194d1ef60618025002e115c0578bd50c9a0b443de87d904a520de012801709fe118a18fc035006e3e9418f8837107235dc2418025002e13cc2314839806a062424680671a9a04340348e011aee1e4c01b84831cd6021c20690bf1072376241bd163063d207e0f48541821a055a299c1f702ad0c7e0c4848900d237ec2468e590f361fe43c9881f1e5e120c06a80d3018601ac03280230ab23e8c38b87291bfe38b428a866305f60c747a386e905a242b470e4189831215040358483006a00dc41b80671a960c7c73180ed021a14cc73381f70a12019c0358d4b00d237f402d83891c920c041bd882d1e6d14ce2a0806b0906062401a8037106e0c7c73185fb0a6520e62e18cdc863f01ac06a80d1018632cc2ac8fa319461c5c3948e6901c23e9471782fb0f2a1e6c3d087f9063e0fbc7fd4541906e062403582a71926150472084971c7e01ac6598c9d01c201ac0338d4100d237e41508dd31072400c1bd8e368a83324c2418c01106e00d40c4803718c604342a08cb3176e3d443ca87b709fe2f560618025002e02b422a81c117a9302e2f684548a8303ac01b848300d6422c5db8f510f261e543df87a10f220a842a08c0b196a125c65b4c0b844e009400b8c0b05b2136c129864d08ad302e5d98c0a98c703ac01b806b0906019c6b284971ac63e943ca879b0f421fe46598c631976136c04e82d9054234a265dc06700d601a469982f701aa030c01280170aaa115c38b865b063a0b646944cb38186005c8054c93831a20da618c2d90131302e03580671a5237840869012980306246008836980b0c5c1fc4c01854e01ac0348067031a38ec0758c05092a35647068c011cf53016075806b00d2019c6b28e131d12300617b8db697ef120c06a80c30aa6034406185f7044920de03588371b4a2fdc1538d9c97ef00d40358067106e348c08680691b2a06247a887930f7e404c6d74bd58af204d241bcba7106e062401a806700d6358c5d6c10d01d200dc7df483980d60bdc1808e36906f062401a80370906035406880c300d600842a9855909b62eb45d885f30bee17bc27c81b9186e20dc5ea84370d3e20e25eac06b00ce32cc6ac81df021a1e8c73d87c320252ec606a80c309062ebe27e8552975b035406184830aa60624035803500d22eb427e8c92975b019c03580691a66043406a80c30aa6136c01b81df0f461f0c78e4b9d86060bf4714418980ca01ac0338bc5006a304c0c48be503d204340ab87c70ff21f042418b9d18662e9e30d8532973b01940358be501aa030c2a985590e2e17dc5d3803d008a2e7427d8c26974f136c3d0806500d6019c5e2810d00d22fdc02d81df173a13ec61384f1174e30c4602840b10292e9e061801701560b44034806b00ca2fdc1728c0b05ee03bc18e41df8392077a40ac08504561e120efc0e30135062603580650312063461a41898b7a01940358189102a2e74061801703be02b4035806509fa13fc6198491184d077e032806b00ce20545ce85bb024e077c0c9481580ca) (ReplayFast.packedGroup 6 0x3c341e54c9b84261882562c5bb0b5d151607985448cdf0cbc2f7866e956b42a460c490392062ad45628aa7155e2a640988c998bfe10dc683466f89b2108420f84ef078e1cac3a3866f0eb23c52649c5250e551ef623b87bc991b0abc25686cf0d711af631886df0d792dce7a28b7d16e61b4435c4c8587b229ea4f2cf4513ca1ae2641c32b05e11e063c08b0499032e2429f8b0898f73f9447c4c779e8a2dfc8268b7a98eb04c42c14c71826237424f2c9e90da62792633c44f18cb09b432e4c6382621aec630c73506cd30e64a38131169930c636a8f0e985f07ec06e4c1580b20bc2607c7351bed303602f8f3a981304c41b54c0784c619724f8d04d224627c2601cf45167a413459c4c018b7a2be25fec5bd160d2ade7a28abb209a2ada5fdc43721412fe613182f097ef2b8483c8b4697eb14fc3134bef8426072a5f6c07f032508de11b830d059d2f9e3be877b0eae1e0a5f0c7510ef52f761098ac697b71aa43c14bd983f608925eac3010fbd2f4e19682f097a3272c7a289ce9797160c5e4c73706cd2f1e1878710878b1aec39a862d078a268a5e1c9fd13f241344fa4bc181da45a25dfcc9b19192ef6219912c977703cc8414bb9840640625dbc1f71db505160878144976700fc5d94bb58da644c20f9c1f322992ec601c90b2975f145485d4bad81de3ce20c4c20303110fa610183e897530c4484a4827874e416a070c0e1104d2e9e1a883c89743050c89b45e5840617925cfc04f1fc52e6e1868eb690bb21745cb80ae97331a4c3548480972f007400f8b958592036c2694b938cc6119a5c8c7330bb52c7e04180852059217606380c9059200c426948518a560c3c06e48398c621aea41bc73f079120ce1ab838a9063081c1898404905b171c2d848158f5a00040068e3c9027006c0178459102317cc22b406f8e8a0e3a01bc03700dd203e1a883ca8fb7102423447d785a63e9a3c1c525061e1b0c387446788ce1e0a3e4c22b22911ef63ac856f0c1e16ba3dcc05502a11ede21c90a08f6b223c329862d163d1e9e3c08b030da22c223c0c6d50da62bf2394c9b515ba04c4484470d968610e4590470b8f8a056a312c227060209da2adc0f52039118e46788d508722342230c20310a50fee073850b0fbd08be322803283bf19c48ac41d7846e156a0c4c5230bce185209ac647098e1b12069c22f050d02e638580db0e19016e16182ea808b0d0c39c40358cc6204a011c0d5018601a40338483006a062402280b90046016c24780370912123469b8d5f1ad620c41538c671a8a03842a98fa309b635bc33182a11a5a2ecc3d3915c80b7019c0328bcb090e0fec5e1402380ce019405c80450312008c02d818d1779016e24180d50186009400b80d309121234033805b031a349202dc067031a13e46904023817201140c48035004600dc244848d08c2118c26d806700d2016c2f79195026a13e42778d3118c2346c6ad82a7010214345d48d3e826b17cc26d848300d2019c0eb8d3518ca34742798cdd0102077c0878d69026a34aa231c461090620dc27e81d688c3120c074848d006e019c06a80c300d2009400b855303ae34d422b864d0cb60a9c6958d43044e3dd43ca87a10f2211841298fd518c9008e05c8189090603540618025002e008c069c55308c6075a011c0350172019c03286251722072401e808100d22efc022818901a6016c01184db03be1e7c3e4880f174e2f2427c85ef09de2f0c8ca8bc708122eec28684bf021e079c79a81a50d5e0a9c5dc83b9059d189603280b900ce2ec45d38bc888c3072461842758f461f6c12941d780ce2ed4244848d1ab907560ea80ac82af1f8413b41358f3e103485f40b9831200d402281d70172055c3128135031a01a40328275174e2f6a13ac189006a01140eb80b902ae189409a818d174e141c086806517ce021c1538bdd01e60bdc3de8788826b0634086848300d2019402d8025002e1184040803d0f6e30e45fd8be90a1a10340f481c901c61ca426d84550af204d48b887b50f7e1e0413a8f788f6f11842418425031a2e8c26d82a7007a16ec086806900ca1edc5ed8bf901c6077c286840d0f721e7c40790d309791ede04880650e522f745f390b505ee14343db87bd83ea2f823dbc05b0e52020408680651e6e0dec5f04729807a043441c4461831a0434241806900ca1ca44188b9f172a2e5c043850d054e11845cc4729831a01945f48c2f00ca30e4286808700d22fec08684608c4b055c0eb8483004a005c23184f302ad118617b831e87d3179c0dc431f83d20c7a0abc04503ae02e40ab818d006a120c06a80c300ca2ec42a985f70bde46545c985c9107d055e0c480b900ca118460481d7008a063463880350e522e9c0ab818d18e203bc0f4810d01a20194010862520260dec3e387c30ffe1f5c1f48217077207040e181b717ad1ca603280b908c2062460481d7008a06346388ba70e510ad615a87f121851ca60c68c7107e218960328c2088c30a9c022415780d201946068bf48173120c0ab80b901aa030c5d740b988c2055c01a803703ae01140c6848300d202e463b82a1174603846c384db054e375c6c940b9808a0a9c230815703ae01140c480350c4a120c5d184ed031a1ca401b810d18f602e41508d888e5300dc0868f510f261ca464282a1010e103485f8c748e5304347a887930f7e)) (q (ReplayFast.packedGroup 6 0x1ca45978f4516222d242e28ae108662aba597cb37165720e4543cb350d1e2cea394c56f150e0abc2f78a8b0be212b43948b2f16552ce65e4858496572cac7a28b230872161c09889428e5315bc54382af0bde2a2c2f884ad0e522cbe2dd85af165b1cfc2f183ca8e532cac58e8b7710721aec39985810b0610c409887290d2224ba543c5ef15162a1c2f08b2b8ea617242d74aaf8a6e1392553c2130a6e189a543c4ad055e2a1a545c4190a42134a543c9e71e8a27d253fc26305d529c62098c06804b009427b8a70906f20dc3bd4a758d9e3c7a539c74b16e129c619782ec94d7029c17649fb9ed222b24f6c083010240ea4ebc7590e8d25261218656928b0e6c1c4493f804621fa438c02310e124ee0b185b0804b17dc012492786860da22a6c54d01b924962b8803291f33d145bf48bf9e8a2d623b4c5bb19311af619782f08d131d341ed876e8433086406e43c599a627f2012c5ef004a152411b8ee3055e12b41e289250ed223e45f388bf124e1af482686b90da224fc344894a8d7b252435e89451275249e493904d11ca1aec0d087351bee29ba493c9c9124d26863ae85ae924f249c4a2c63912671d74342492795161af453f48bf9e8a22fc557904d11ca068453e48bf967224cc45f8a7891f30abc25688f9124e26844a28928934341345b6494594ea268c5974927924e1a244a2904d16c125165fb8b6a924f3d145ab904d16b523e62a482371dc60abc2568be111f229dc598892b068a04c435d86290e662dba47ccf4516ae1ae435d86d10c5227c45a947698bde00941e28549046e3b8c15784ad124e26844eb891f128a157c3b486a112851da647c8345126231ec1f188f10baa1da439c87610c5218ac342893893af268415784ad13922a1c6698a6a934b1d6c3bf49278bde009449383c4924b0abc256869f134a3d1449289d714d2272448d49d78d3e26844d284ad055e3d1449289d7126e1af4497868f1269275e25682af1e8a22fc4d084ad19a629f2492cb2b124a268c53849a5855e249c4d28a6b123e27260d0902c934b249c3538943095a22fc542492794e6249c59689a382623daa4d0c77d0a9314941878548878b00942f782af095a0f144d089c911ba273c0d088e597221aea1e2c5ef004a0f1434f82af095a23945e3868d134523961e289ed0d3e08dc77182af095a26944eb89fb11ca1ae435d8c8d0da218a44f888e093f722fc4d349d7855e12b44ed86b90d763234368862913ae27c63ab868493db0abc2568be1134a1a6c34489a393e227b435e89fa878b0abc2568bd1134a3d141e289a313aa068446f49a5934a276447188bf834236122a4c2cf00621362012c549004a2a9c81c82af095a22fc5a08b49209a2d425a0c2af095a2d1c5a786bd0d1a2d0245fcbc30a9217bc0128aa7207222fa64cc1650b6122fe15f82af095a22fc448904d0d76252c31487330e6a04c45b74c8987b645845224bf58e821cec2d748bf9dc612b45c38b8d16d2251c2af81310d7a2e0c2c185bb117e023c31c8c670b62057c3ae8bf500652f0e25682af0a92009481c8bc299030e3463bc201023a06e2601c2430cb92fd620f85af16e716ec2c14b6f86d216145a5c2431583109432e4ab7820a1562553c0250a9217bc2568be7055e2a9a557cf45209a24da553cc77169222465c58cd316c91b768a584d88d2b06741e5466f8262010610981d0804b009429285190a06036406485ef17c2152477184ad09b613dc27991070d420abc0208c030cde1a547a28ab716de2df449b8ac115f519be5b78b728083089415782d119022d2c3378b47165a247c55388910bfe084c6e38dcb1b7a32242a186dd0e3201043ef83df07ed25062af85848cdf0abc6408b4b044a1aac4a0866f19a62abc5768ac1842616f45fa494192822b045ba8b05196a2d8a5a5cb67128a2d2c2af81310b0616ec65e4c8197a22e265c489f697ef1af45ae4b6190722d825eac32b17f12f1e4fb89cf1713334c4ec4b6fa09a3d146698b5693cb157c486c62b12070d0c7aa466f924e24c448685ff0a7e10dc74e45c58ea617142d740258bde152426d84f709de337401242a5853e0a94178402589b200bc00f81510826108420f802517c22f1c77182af011e12b435086970d562794337890316de0c4c171832d05261ea46738bf7171232645ea907912192f560f282d1193a2f525c4cb8919021c825b7c4ad055e2f845e384d9005e007c0a886a10d2e1aac4f282f104860a8c1508cda93cb27945b98f45180641345ab8b6f126617fc36f81311a2d336e26c802f003e05442098be1178e3b8c3378ce91932336c67081311262428c4864c9996ea2c145a38b6319be3262674cb4b1612428c5bc4ce7878e33963a9874699c7172465e4cdb99b633ec38c8cf699c32b8459f86d51bfd337e4a08131168d33761958cdc95ff1b4c36f8afe99bb0bc415083fe99b733ac6788cef19da12143c0466f93e627dc4f589d913721b542ff853f1d4d152633785490a4a0cbc3954cd58426250a669c55f22493336019835f199715cc3a34cbd8ea616bc3a28eb1079532ee3a89006996b17fc10984371b7919be197866e97ab04c41098cd3199633546228cdb19b2335c666804701ce14240318bd48cdf19bc65a4c9d8576327406e4cb78bfe2d9265ac4ef0e561a4c78a8cb38ef61cfc1e54c9d83fa) (q (ReplayFast.packedGroup 6 0x27ac5de89b8878b0f1423184ad11210f1635383c492730cbc5a74931855e0f3a497c6df1f250f1634f83c4923710c42de90d28b8b0a0c66f43c5878a118c25685c51236334c25689850bc224ba48dccd313b9171625689fd16da2dfc4cb88f904960abc8398d85149206747fa43c58b8a118c49883c5004a246a49bc3410791246e1dc84ad05a224dc669891b162d24de5ac8d7516390f1623184ad078a2772498c025095a2dfc5948f45055e2dba48fc4390b01171634f85c508c6247c49b8131095a24e44988de919a6260249ccb791bd2264a49bc4ad1711247e34f84630382009426b802f09aa036c06c85190a4a22b449185c5037200c4771891f169e0c4c6718ac319120fca498ccd316a9247e5b38b7913ee2c942af8131119f10e42c246b9805a0b222e2c69f0d7200942e28463123e04c425689311e3e1b7c6f484ad119e1a3c669897e926312b4497885d0d1e334c5a9492f99a62d6248fc6b9004a171448f90d12276092c4b586a5132d247e3538b7e8d73118c26a84d701b600c401786b9059203640e089228d73118c26b8413084200bc26a85250a3203640e08ee3095a22b449182af169e0c4c171865d19c63d1458e88f915722d6435c855f1d721dac1f945c588c612b4497891f0b8a217489d89310d1e1a444dd493193de1a944db492f895a1a9c34389fd10ba27ba491c1b90799247e4ea8cd313d1235e46b8b3a923b440478f491b88723c7c7a286e30f6e13a4272824f2112039c7a749198eaa0e7c1c544638bde118a48ad121125d244e6e88a3c91ab3c7c46a48ef87f20b840e4836a91d306745f745e98bd21d1a46fc76121d123761258c0891b71d840b285b2919f253c348913b12d123363b0816519a11ca63ae84770b5d171635389fc88c71714231869f119a44d439488cf12ee28bc4708b36919f44d425688cf11af3c7c36787770ea2234651888e112f1233e37b84ad166a234459d472988c61a7c46684ad139e272c39489d0919b171423185f10dee233446d88cf122a235c49c89310872092c7fc48cf895a44d42f886f711ba323447488ce91bb24bc468893491b717c446d88e3191a237a466c463226a171446688dd026212b45a08b471ba22cb44ab48dd8b8a118c4669135095a04c446e8c8d1e3e1b3c3bb87511ba228a246ec131144a237404b84e90862374451e86a5143123766e88954919b12b465a84ad0dee233464688d593c2279c468c6310ea21ddc36786b4919b27144df87298ea229d43bb44638be2171423187291246237448f88d1095a217448e88cd0d0e246a466c5e1123d1ca62318729119a1a6c5a448cd8b8a118c39489771622025c2568b3709d210cc57086a516911ca634f84630b8a12b44668729095a217446a85e1150d23564bc868f12e923364e989cb13a23c7c36f868f13991ca64bd8b3d0bc3092c86844638be217142f088cd08c6245446b87290d3e24c2231c69f0b8a17c42f08463095a235441c8937126a217451348d5895a245c48c885d0d1e244a231c8d508c644e2474c8ef11c3092c83948cd895a23a446688e312a21a1c42e88e092a312b447188db11be20e621c8f4509d20b5c3db45e18d3e17142f0883912a22a2c256813112de262404b903b033a374427484391fea28e24c4cde9163525be098896f131210e46e889570b0e16142dd855d2251254625689c312a2025c65a84e908621a744dc494f932e21744c748399072178409885e3208e0f3a41cc69f107123c63ae90e890bb18c436f86b49073171425688390c5a43fc4e389c50d1e270241cc4ad13ce26fc4a7809709d210c435289b48bc31a7c2f0883910ba17c448f485d855e12b47a285f1123520e62f085c50d3e0abc478885d055e12b441c48f1895a0abc34f85e117a121764bb8b11197a2cda41ccf45165517862e2869f055e12b42f085f11072238c46b89310496178c8af907311e120e62f8885d1e8a20e4513c68f125d21767a289348e53092c88945e18b8a2e5434f8b9710ba0abc0e081510e52318c0988a8b095a336c66e85e10bc6457c5138439158a161a513c96f19c2289a631c2af095a318a670c24b124d1ca62568cb5095a3d14394868f13cd337e3af883299bb262458d809718ba074430d84e699b726445918b77197b092c16fc09705bd2e56016802f172932d64a889e313862cb621c89fb812e13a24cdc051015917163538b2d0b891da61a18b608b8b17c43b489210bde17c43b485c513f6266c55483c906820d9412182eb0626327610983f89357084c88d499b9356274c10983c906ae446c4cd47698b8a20dc3b44c998486324e18982ea991b18b487f47698bde17c42e289fb191a1da24fdc333169e0bac1768051015a031c07d89fa991b0cbc53f4c7b88722fde0988b389787067481d47698bde2a2c2f884ad17862ddc5c589f51646250c5618131087213942c387690c2e45cc5224bc38b8a17bc2f884ad17ee24d45e1891697ef2fdc55c8bc315412fde5fb813117de06741e64bf793ce27145e1c43909d22f0c8504bc781f602b25e1c243172302441774b6f8f6e0cbc12182ea938326fc4e086df1e3d171634f85c496c3090c1b24b4f8a32324a5a3cdd1144d2d066e88a38958b1d4c5624a259ba22892596cb2d0ef52cbe04882f0955f31c4522472993c620e44f045c5855e17bc54584ad0ade) (ReplayFast.packedGroup 6 0x352e40084be9a93087c6984d418eba1d1c117c643045d2cae0ce8f0493830e6c87c40938bea024a45fc75b138120e612b82650065176e3498b7a8127024c87a85db10722dfc5bb85f116b22cac45f4d318762410a2edd0f5107217c42ed8997132226145958d3e8bb743d441c8d3119c617c46a08b8b13ea2d944708cb5148a06742ed4d41a1ea20e46988ce30be235246a08b2b0f6e092c4ee4d498bc227f26a2c19d1969350e2b886430ef9336e3a68922907320e487a809316762cd40ce81af0c0a2d6245fc5f7163920e66988ce30be243d441c895313222614316855f19b62564022874f131e44ec34c8968907343d46988ce3117e350c41c8d418bc235026a1c9f511c2336c5224d418bee271245fd0f50be2338c66d88bf13b9330e661877a9a7f17dc4b84d378c221dda69ad0d10e3a0b4c6884d338bf6180215ac2f5056934c687a89791692338c2f089d095ab10e421b8ad493830d5c4e088329a5b1b4c3b64839896a20e2695c7711a531cbc2eb4d258a76189a690c24306dd34763698d10987f30fc3b84d1b87663eba68bc24b1a270d9439a86529a2318b435b454d88de108a2a3c5470a99343e25a8f1e9a1b092c1b24d0b8bea2b72683c4b509c9341630b84e49a0310e48694b73824e2dca67ec5b30b6a149c30a4cfb81b2154a049cce3012533d6187901699e3099c1d58ed699df1d5c3bc4ced81b2155a675cb790d9e3bba674c57113ad339e2b884710845338e1a883ab1109338629184d4997b15c43a34be18a3213525bcc3170e3d2796369868891cb0d045b048818da2224240ec5fb17c1024e35085f101251ac636986878e9a1db2302c2451df5180636787768bb70d5c3b08cbd079d024e35180928ba70e7482845638762066a049c5f7012617d463189c5137627447cf89dc848b17ec81c41d78baa2de42ed409383ae17dc04941a5876243620a2c5bd1f1d024e04981450ece06945778a3516ca22744508985162e16f421885370b02161c313861f09ca15842b1813303da12c43058245103906960e0855f0ba606945fe8759084e3ae20d2c55f0772160c869812d026610c42158a1f110221f44b48b071d723acc30081a50f9a09163c3824520e5174e2af8b2315ae28a42de8343223a2c843438757164e10d629f861f084f17ec3bd41458bea28c45988ae51692224c4bc8897162a0d0c29b84b509ca139c21a842706ce0d9412282d711ca043c7eb8144812717d467185d315de28d45b2889d1142261458b8b6d0b7a10c429b83430b02161c275861f09ca1ccc2b085630266024c287860506ca091416b87870d6e1b8c7a645d399c2174c48d8b0f1aea2c1a2e9cb23165228a44f2874d0bfe0d0c2e986b10ed9338e5988b49162a2cac5a841d79166075c1ab839182ca0e42670ccb51b0a2ca425a8b8a99bf157c7594cdd803a00c422a4cdb91661d6c1ab8cbd83ae0e841c54cbb896a239265ac55f21b9323e220865c991316f450f4c63937616f44e84be7967a0f225e8c63f04b219725cbc09109d52de60ce8b78972b18c436886b697130f2c1e6808d16792de62fd8cb296df022c04683cc969f15a44eb4b47968e3a4430e8db4968f186430b8db0968336cc747861b1d292cf61ae835f0065208e4118402966b0f341e5808d0e7e3bac1e68b2d861e1de2269c41309a52cae25a89e4964b0d7431f8746963712d45da4ac58c621b7c8174a87853a197253ac53b0e3528e63508b68946f08842014a2f8d2a175a513c0b91ce5289649b836493d31b5438d49e5a08a44940ce87331325278639a8364939b1b4c35a872d0edd271e0ce915e937f0abc45949898a76025c27349818daa1c724abc31712ab14ec390494f8d9e1c7249cc6d511230c5c38e44d785b20daa231cbe7106d0096012846313021a7c4fa868f1121118e4ab898109aa24e44ab898109ae007c01880250d3e09c426a8463197644d44c88b7711c22912231c4d509ae032400f80af0a321a9c5b2899116ee2c8c5c5824b230e17fc2318df0924717fc3b840258d4e255c4c084d512aa009245fc98511c228d2012c4ad004a27f442e869313dd009601285f5117d23e63188b70917f255c4c084d509ae00bc06c84ad12460abc4a78f45117e23e458e89bf0bfe26224a7c957130213542928519129e036426b802f1246104c21089c6929f1a7c2568693139a17844a749d5946a2acc1ed8b6c93a717fc8b949cd96fe21745b849cb809e03e405549c78cba0b8c39549c183ae0f224c9c993079926fe4918993855e1aea4c4c7331d7126062f9802492df1d0c1e449578bda009248ec05708ad235e0938dd091ab025c810477d8eba1d1a1e2c3a10b89009635383c5004a2d2237bc3db07e50096353802488c7138c64740258d3e1bdc3be83c508c6255c0129135095a235a3bec69f11aa0f145a884ad1e3e1b7c3be49158d9e0c4c39548d5878a2cea3bec69316851bde4e883c58d3e1a9c23183c50dee44d43be89f516ee2e0452289e516c91df634f83c5226a1bdc256896f0efa1d442fb87770d9e235478f891502621ad46e88631146d23563a887770d9e1bdc25688d48efb24741e2896f226a1bdc256877d0d9e17dc78f891512ef04c4489491d878a12b448e89e692df0f14231895789aa25563ac900691231a9444843c58d4e0f124a8c439086e2b4a448c9e31386))))) (q (q (q (ReplayFast.packedGroup 6 0x46be8d782bf17cd46be01981b5171146b631d802f05860d7c4558feb079e14940da84d0a35702340478fea98cb114463251a98586016c8d3c2ef234b03e405651a3878e1d1a8d0c25f05d5467e3078fcaa0b30d2409483669edf171c82c40e19ede03828cdd19b13a1467634286aca33710e44e244f189e203ec28c8554a33314ec4325197864e0ffa8cac29307fd13ee27d8d18a3270a1c1564e3d81da38f28c8c131121d463e30890069803300459d4e478742391a8c6cc0115b9158e10f85629db70e8476d40bf81e602fa8c5c74d07c61dba8c4c6410d8d43e61d390f8996707fc0fd8cb2a30b0ecc81351838c8245f637e86c6a2e345c47f2517b87a63ab48b8c3f3055e324a8b4c0a105e1458e1e983f2a2c312b480f514f86263d1a8a6c2bf079d3f7600e8fdca297013c05847bd8b761ef21c7c38f00653be62958ef8a2931d64309877aa263080c1e551298ade38ba401c05d10052f161a383669007017c0318bc486370c6c7ba44bf8ad210ee3b081650b6903d620584bf100610ea024c04901e941262b49048a24f0f8c1a583be9c8f05940cb4d738da61ada2f4c5e9079d0fa616183cd07921d0c09083e90d9531f63208e4694a7294c6b98c7ca2431c943c1462f85b2004c00387e10f421e445d982530c5e10b43285001872e4002786c6ef203d2afe046830f1e19294e0e48c7c941f2afc52983e3141d2e4e28a8b9294af0acc52b84b514b1444e05c870f0a561dea874c30f059d34a62ff8d290ed9331e6638c5499af0aa42024cc799ae07146634c7d98fa070c6364d73838e35ca86ec8a9109e092c42d4275807e0b6413a8bb2a17f00ac22b50bda18a0b1a291c52322a53dde2e781b886373ddc18d50bb818a03642aa44d38a32134a85ac01b216902fe17d80bea16b00bc22b4ebf806200bc1b08fba968f081475f4b41968e2d02859c00d00261f9a7d4c3b1204d15063e185408db71b6c7d450ad82ca0662854c14b06ed42766fc803302720dc284ac14b0b96164a846c52309a1422e3a2873f0b65420e10d83fca0af15cc2da504d872a3bf2823c3952001410e07985091e313d1e3168f470ca540fe1998402a05f102c023878a9ef701747bd501d8cee3ffa80cc08d061a0372809c50d081a1192805c10f03ce069a165c2cb058e08fc3624ffb83ee05527f1c0fb0a3213c4056801f09a13f5e31d86c69fab14ec3114fc78de21b1a7dfce0306f6393a7dec0eb00e13ede1ea83f29ef3190445540d18ea6215c068883f0ec2217c6e88f7902622252068c0d501a21d647d18f5121393e9e07983f89f4717c430a4f358a2a089c79a4f9f895a1b127c9c24b111d3e3e1a283c09ef31d4c49f85bf0a653da61d881989eab04c42c34f518b8e24fa7a7c75900d6019c7a4c56f0c1e16e25f9cbf30cc6304a7a3cd1104863cee15782ea9e730b0c5d34f3791560b0c4b74bbb85f62eea5dcc51d177115263618548976703945d944b3810e12ca404c05f10113cd63318f49006938f6249803b00e12f063f287991f4a001413c44d79782123476c8f1d0022000c71e433189ae0fe2191c3310646037278ac6cf0e353c360828f5a9e0b1de41878b2d079a04840dc43f7862e0fda781c6f9207d3be618590aa9db701fc0b28eb78b8e065a6ffc1690b6a38b42d9438f9bc237fa0aec15d071d3ace39e873f024903d607a80ae9d4f20d40cc499f87b2267a74ec7430e760e3233fc67f0e8d3a5628c85529c3b38745644e918ae2108a65ec3571b790c963b08cbc84df0bbc1788325059d0976137825c9ceb0acc8164e5f896a217272ec2d307e5391e37786c69c370b4c7f24ccb8eba332a6e7c08b011a0f3a64ace471cba1dac72f4bbf977e386c64a82d91b9d38ee0478e3a9ccf0f641e04e558ade4502724c30706161b1a721c307058d33ee0628cfa9c8308c41664e3f86a20dc271dc413006538c67188b509b9318643b586171b9138de19982f09c632c3c594891b16d9383670689529c5f107c2684a4d8ee23be45264e2d8a4e1202700ce01132d38a63a690569c3b2a341e98a489a070f641fa4bdf9a062f7a70bc15f0325375e7278e750ed639da12ec25d1bf2385a3afc75f1bc21d1a6cfcd9f1bad385e09e837093ff0f644ff4e1383d21e22707c4111bf138364d382b313e938065c582b3151937fe3b08cca9bfb1b2c37a82c69bf704f40194df986a60d540194de186b237822d1c9690b7a25e22cbc5a30b2e1d1a6f8c0c701921c526f0c35b0065376628e85529baf29541f18a109ba7449c1ba83530065372e29b84ea9b8f1d842b9835b0e8d370e3b98f0f0bfe2d7a6dec7611e0536de0b283889b6b050c1bb4db18ec21d141c54daf991228c26d2ca9b0b7a2aa26d1cb0f0b7a2d42526c74b148120560318814941729341f18a0a9b3f0f6c1ec8a06843b0f641df41198232046c3a34219843a08626cec11f0b69366e1ec8c309b2f14e43904d958a6e10c42de8e9a94e317c42fb82c30c761b2c363852514e213426c9c1ab0799363e050833105d9363614e836e9b1740ac5d34d8982da16d26c3c98f049627ba6bbc27f071d35be1d390429ad720e41b74d698ae2452c2114d5f8872357a6b2c995049627e26b1c28f071d357e21b8ad69ab310e46ac4d5d8df61de26adc88f1579356621b8acc9a6b1b4469a4b2d965a0f226a6c6310d6d) (ReplayFast.packedGroup 6 0x3d0c07587a91dc5079601787c50902197c8fd80ed0f9231742cc8c5b15762e3c7bf8159092e31343e38ed903ca3c843cc8c4900e2001413e4f7f8f9231742cc8c5b02b23b6424b879906091f26076802f0f8a120432f857302be31048fd810b03ee14247a980831efe310c62481210cf11f1624181591db21e6455d8b8f0f8a31240f28c4d060b47e403b41e5804e01cc07f83091f0e3d0c0f2830518b11f1655d8b8f02b23b643cc87c71e42120c8fd87c90f8a313405a80fe8f8b120c8fd87c500e11f267de87c5800a09da0acc15f1882042c0ac40ff82be310402f91fb021600bc07f8309060e31246288c4b03ea02147c08f4d01da316424f84810cbe451c33ac7c50f9103fe0af8c4123f6042c0178021004e01cc06e80ff01be040c5c78c4503d205547a98ed9010600043cc8c4300e20484091867487d747c462443058a0a317c62b868107d60c127f0cfe1050d3e463e687e304563d6e1bd8276990b05dc62744a3894612023fec7fd006919d624186748ffb004c2364683a3ae2e4c5c7467f8042009c03980df01da037428f8c588cf70a4c64246798cf61a0c3a343eb805a2ea435f8dc6867712348fb430586761c3a0fec6790cfd079628585150a22316462a8c57011e3d0a036c767188a07a41bc80df01823134039806d0212313c62891ed07e20fac3fe8797051647ca078c50b060a3d32075c30b1eb502de79087c880e747dc039848301d6316407680f118aa0a5462480d9092e124c62d8c531ffe166432f86710b42317462f8c4103fa0c0c8f3407381d63164039850918ba03c462a91df01d63164039850918ba07fc30e8c4480e731440758c5901da472c0398c45016e31041029200816f0a5462480eb18b203b405b81e506023e4205bc0eb18b203b414a8c49010602dc62182011882479e8f38c50a403186c62e407381d6316407691cb052a31240f28abb03f62e3c6218c5101060c0403940ed81da47da8e5d1f7239647ee14a8c49060231428e5c65f01e2315406c91cb1ffe314a8e5c03b23f503c60788163188103c60758c592396311428380f109ae47da8e5c0eb18b2141c14a8c49157607ec5c78c4318a203b47be41fd8a2607f462a40eba3ee03ac62850039db23c720fec5170a1e317c0fe8c5681d703ac37641fd8832077a075c0eb188207f462280e90402310c041820518ba036406290030c3215642548c5aa0070a54624830100c2079438b8723175a317c8e587f29e631c6c5d640eb852a31241bd830101d63cc462280e91056400c90040eb8f8e3c8414a8c4906f6079467f862501d64806623829d18991c9e3938558a3f70a54624806103ca3c4c0418c43040247ea8ffd0c5059d47f667f8c50a3f73a6c62851f981d647da798c1fd03f63cc462047db8fb6314a8fbcabb171d47d625485589e633cc462151f39eea311a8f8c291189d47be01c91e0a3db0be41828c4d18be041c28f8f86a3d7040c7cd51e9862214a438746ed989a1ba61538c4e85e7317c38c850b01e6197c1798a831882017c0fa91e718920c3433d8c4b21861f7437486ed0d661dac62b8c5d0bba42428f3c1f500be0dec7bf8f4d1ea61f8c007827c9eff00240058f7e9f930bcc1848c4918a208ac1bd8fc904f9151638c85449dc7317c063850b0a2a145c2888c5918aa317462b859918b6462423b8a8b1dc617cc3078ec90d1e368c3708b070b7a2d228f2c5070a1231542d28c5ca3c731142e3861d18b54786627828b188d477e2cc8c5a9e97003c13c40ff80ca03fc06e418f85ee141c03180f30a56149462e8c57010e477c62281ed1e9a3d2c809848b031e316a8efc0870a0e018c8eb90131e963d340fb8175188147768eb8c4d01e600e40388793100a321462f85252026315a8edc2d3189547660768070a3af12342458b8f0316316a8eac2d3063937ae0428dea853f474c14f418f831e313a8e9c0f3060612345c944d389da134a8d0c4ed18a50a7e5c7829f189d3e0e62085ab18b921a6000800b10d13a6e7c18c409c3b2e646274cc18516313a642cc4d05f603cc2468b931877312414ac295189d30b6627817f82f605fc5c7848f18b52e665cc817718892e660f58c5095770aac6274a838b56168462e861718b529f65cc855894a7126c0ef4a5194a230b42468e9a94a312142448c3a94870cbc8d04a3f94a63302507cc85157128365078a8307a6290a502ca3f15760f4c53e4a03940628341f18a5094070f6c1ec8a028b53283c1ed83d9140916562cf85950e8d16962d285a90475367e6cf8e1ca3a32aa448281311361473e3868b70a39b04347a951cb8a2e20828e4c04f02a146ee02b8150901346ec17740118f1220240088464a38f080c2ef81ba9557090c02d4a6f824206da4ffc3db13fd28ce5198a6f07a62aaa291c4f30bba148a8e2c6311c45470e1098f008efb15a43be51c1884a41728dfc743079d46f604b82b32079432e2fd9048992f025c09881d090cf0acc4334c6b811202348654867811e0224046808b012e325c63584b50342219a8ddc01900520cbc1385105a0d644128abc08f011a455a8dcc24305d13fd67f986c8998f02340458ff4986f30dc6634bbf811202345df51b7876246da2c7c08f011a1b2a22cc58f08b146de5b79027108941ae046808b20d546d6018802f06c146ce12f8db4a36304ec0af85c3032d)) (q (ReplayFast.packedGroup 6 0x47620a9c2270072476412987d90f35048e17d8f4c8203141c2428fcc81db315462480ed188e048c62f91d323ed03b6076829f18be149462b833b15762e3c080901282470bdc189852518ae14ac62e833b010e03b4281818f171e00e48ee8f7b01e307b46224071a3e2166462d84970a4e01a402e8073189a16ac2d28c41060a1e4c3cb87bf01e23f84621808b00e20372078c0ed061a0c446288c4b18be07d404280f08217404462e407180e23134627806d8516311c3cd87f918a2042c620838502ee01b40f58c4482171e4c628828b188e1e6c3fc87bf03ea01b41bc815a80db037c063806d050e3aac8f28c4b21321f5c6224071a3c200e406f807081ff08e41c3828681d747e47e240d3988207d474d40bd8c76197205bc6711ffe077c356841d0cb902d63748c4d189e02d462291f90d9e14bc15582a1171e311c7ba879b0ff23cc462840b581d6316c08291f90e46147c05b80d318961e4c3f580bd18920c4405a40eb820a1c8c28f91f481a72aec5c7851f00ee12542478c5318aa19c47ff40bd9e5e3c6c0bb84a3188102de55d8b8f0e4601cc55f806b0046315403b8f852026315c3c186c30cbe134c3ed40b580e601a43399019051e1c3c6258c470d5e421a059c41114a501b602e8eab01a6312c623808505fe00e4789405f971e017c62880b5017601a467f8c4880bf017c039806d06163e3202fc05f00520064015808f18ae143462a8671093e456a036cc45171e313405b850300e603740598c4918a202f40368379188a0fc45c780b702a602ec28180730c2a03ac3b085cf0ade423c6218f7304761f043e387cb0ffe06a47d883b918960b3c3608e550706313a05ecc5107e22e3c05a80bd1982311c339831b1d56476a075c18918ae143462a8599032502de1888c49016720ac628405f805e03ac62a805f1886048409180b30a061454289850d18be317462b85e709b21afc3a38775031102ce02f8c4302be31048fd810b0042009c03981f718ba02cc05b8c5f0f6614ac06e80ff18b242647ce8c45063e313207fc0b303ee317405b8c5f0f6619d40af8c4123f6042c07f8e13188903fe05981f718ba19d40758c551576475c5c780ff020320343ce807681ff03ac62a91d7016e317c0fb8c5d0a56017c621802f2026119462b84090bce13442798c52816f02cc0fb8c5d0042017c62180b7189a3e7462c80eb18aa040462486630cea057c62091fb01fe07a46228abb0d0502de0758c550202312433181f718ba02cc33a815f188247ec010802701fe07a46228abb11ee2e3c8e98c588167040462480eb18aa057c62091fb016609ec0fe8c5e8167036c0808c4901d631540af8c41021602cc07691f918b231340f2830b060e055462f8c4b0f8e198c05b427b820231240af8c4123f6042c1878c51189607d41bd8f8883fb198c8f3410182020c2462691f902be310462881f5061a312c04291fb04f504060fb8c5d00be310c091812102be31048fd810b005a19d40808c5f03fa1ecc143837904fa3d4a080c101052e2e3c075867b18a904060fb8c5d0cea057c6208021004e01cc62c88f70a3a311406e81e902022e3c0fb8c5d00be310c0758c5502be31048fd810b0f122054043848918ae314c2f38ebc8ceb0084013807301be03b406e851d18b107de61d87c5189a03ac62a81f718be198c33a815f18821e643d4467582be31040858307189631441bd86751ff507de3e28c4d02be31040fb91fb02160c2c33f87890f67017c621802f005a02140438c4b0f66315a3e4c66301fd1f168fc87a982be31040fb80eb18aa017c62191fb005e00b407f866318be1ea404280871896315c18787b38a4a1b0c16781b509b11ea60af8c4123f607dc13dc10b0f1103fe40590b308d9017e628805f01fe313202fc27b18be057c620808301d631548fd8021004e01cc185867f00be03740838c590a0e3ca202fc27b18be057c62081ef010603ac62a805f23f6140c292851f0f66315c62c880d081a0cec23240ff81fe47e414a8c4902be31047be80eb18aa057c6208021004e01cc281850701ba31640809099171e20ac62240ffa3f209ec62f82951892057c62081ef01d631548fd810b005e01cc06d830f18a2312c1bd83bd1f2203fc0d485130a1a173c62e8c5709b21c147ac427b852a31240af8c410f5231348fc84a304f51ea63d480eb18aa0a54624866302be31041838fc918951ea60758c55052a3124331815f18821ea43ccc4a30f311ea60758c550a2a0a54624866302be31040f7808300be47ec3d887b31e4220343fe427b81d6315428a815f188207bc8fd8083052a3124331827a8f3303ac62a815f1882042c010802700e6037c07680dd18b2147428c8c5d176e315a0acc67318bd03fe0af8c41010607bc08591fb1ea503ae0ac80ff02be310407584a386f631420f2c15f1882009c039810718a23e1c1bd8c4882b300bc0ac848103ca127c62c41e582be31040f2827d83ea31420f2c02f02b2057c0f28b8f01da12042418c4102163ee20f2c02f094605660af8c4123f6042c28185270a42146c62e8c5718b207dc04380ed0f1103ae0af8c4123f6042c07585030a4e148428d8c5d18ae31640fb808701da3d4a075d1f701d631348fc802f0f8a120432f91fb02b23b645e080ff8cee3122075c1e518b200bc3e284810042009c03980ff020e) (q (ReplayFast.packedGroup 6 0xcdc20243eb895215421ccc50709ad0e568a48f02870f10041ff8ef90ef10e160358e0e8707015c7f6433b873a436218ec7570ef50c6e1e983e315390c3628c84d08613137430f43078ae615c4019874503060c1613f8dbc85e70acc5ca411b8236249215cc2231e0d0a7e1d082811b6d0a5608b81b88517013c5e3427d822e07ec0dc427b81ee09e602780ac80bf017c838837484ef0a0c6db423b8b8e3e5211cc6f1202d07de36582ef0a4a45520f4c031058e0b34187813483cb0eac6da418d85860bba0bfc6f10ef104768af811d07360e320bcc16106ae0e320acc6ef1ef1048e37a8fee821737e41ba4105869e0e640a3837281e30d3c1cc905081db15c423e85b480970154025819681d70d3c1cc8dbc81a7097c80040bf869e411c1ca8f6507fd02ee4ca853b12e102d617d8f4080ef0ccc1ff407394a2124c61a40718c8218ec356406da32a246202fc44308a216446e9405d8da21c6a01dc6cf1fad004e16186ca801f1324365400b8e861cec1c5400981de048a002c50901ce137c2e881a70fa61f3c40087a5097a001c04d400381721c4c29286ca800330ec627800105ee0a9c62640018026001406f8abb171e000400190990076034c624400380022aec02f80050212002462b8c45001e31540098c41171e017462480030f261efc797849f20fe197c7a58f1c8013004c6208abb0a22143c0054003988a0174624801318822aec5c7805f000a0424000800f18aa037c7d280090006314c24c865f20062f0202ed1e115762e3c02f8c4d000a037c7ba879b0ff2017462587d718a1017602e8001001e315433b8eaa80bf000405d80131882001406f8abb171e041c62c803b23fa312202ec00106f2017462480bb0026310400280df15763c9c5c7405d86f202ec0098c41000a037c55d8b8f1982311c7928f748077003c62a8abb171e14242858c5d18be1a04038400f802631040028abb0a0e14542898c592132002e62f805f18b9000600280df15762e3c02e8013188231440fa80011e9a1f8c3e1800b18920dec7ad800f228d002e55d8b8f23de004c6208c5103ea2aec5c7805d000a037c0008f1280132aec5c7803b00d900066288013188200040058009188e01b43c98f2f1eb63304624406d800a037c55d8fa5171d002600480131882314414a8c4906f618943f28ed9228d004e00983eb000a004c0838c5900e601b440280050026040c622810718b2037c55d8b8f091a141c5d7901308d6317c62b865f2242312c17e881503da2e64085406d8f260014009810718b2037c55d8b8f1fb6316c2d08c55091a01da009c01318aa16ac62e85a118b601b430b8c5880db004c62a85ab18ba168462d8005020a18646224013989a01b462482f7017e1e4c4028f2f016a03ac11c8279002611a2075cabb000a321408440b5817e1e4c626806d18920bdc55d8b8f091a123c62c8c5b0472167405a8c5c817f2aec5c7800501be30b403b406d800a031c0b2806d18aa169c2d6823b0cee0a1a036c00501be2aec5c7806d0f263dd48f0406d989a001406f8abb171e2014627817f0516311c7ba806d0cbe11ac28a8158816b144c402800501be2aec5c7805d08d611b4246800d213203c44104005800a3142039ca8318a9001600280ed03ca3152002c00518b202d40768c550dda0a5462482f715762e3c8fc807318a600ec2498e3d1ef621a43c980870016197c7978c5720fe09dc628837b189e31040bb91e280e702fc625808d000a316405a80ed18aa01ac376829518920bdc55d8b8f23f20174039841101d63d340438c570a420374628830f05e603b462a808718ae14847ff40eb817e312c046800518b203b462a806b0dda01cc075817909020374628830f05e505e662886ed052a312417b91f915762e3c02e80ed18aa148462b852718ba42dc3f9800518b214a462f8719175a185c6278c45031a316a05fc00518b202d40768c550dda0a5462482f715762e3c8fc805d010a08ac6f590c31e9a197c3f887dd0f2e38f4629841101d641fc8ac8c5718be1acc38c80bf05721bac1ec8c5081d72aec5c786ed090603aa002c0ed18aa07a40bc8c57010e0014376829518920bdc8fc817918ae021c55d8b8f00ba02d40768c550cbe1264629803b1e25001605a86ed052a312417b8abb171e47e402e87e7000a3c4a0f4cc5103cb07d40fc8f8282f303b462a817901da315423b80ed18aa106428d8a7c82f3127c83f40b58dda0a5462482f723f22aec5c780b501a7034c62840b581da31542d58c5d0a12145c05a8c5881db07dc14a8c4901da316411c86ed05ee2aec5c791f908ce123c62d81e503d231042ce817901e231720f4c1e515762e3c376829518920bdc0768c59047247e4233848f18b607a4622818d189d08e633180b483ef14342898c5718ba03b462c851d15762e3c0fb8483091246842a941f781da3164376829518920bdc55d8b8f23f22e4c05ac0b518bd0796376829518920bdc8fc81e518be14543e441e581da02d462c40ed88be1bb414a8c4905ee2aec5c791f900e6474c076848d0a0e317c233865f03ca312c046830f01ba019c620827d03ee021c4178bdb18ad07960f28c5083fb177c0dc41f780ba1eb20f2c295189202142838abb171e123437682f723f201743d681f51c3a31020d4c2d10639063e17a91d482b713b42aa4155891a) (ReplayFast.packedGroup 6 0x70c64348eb811630ba471c5ff16b121a604b800090cb1d842da8cc50e8a0e3a428c43909d50e3e192838e90972dfc5bd8b77176a2d62417c4870b2520ae3a385778aee15d40194829948e2b1c1e98a88903f1ecc26b47b98f7246ec32e481989fe346240ac0130a4a22aa406c63b180d1c2e11381f483df079c0f78d2286f7192416086c686070b0c17641f583ea0dec38583029017023442847ad818a03642ac47198f5a1c6447e48058c8e1924243480189ba1ad23e0c7c11da11ffe8398dae8a8b30c44c7450b8a161512080c1e30be204023fec1070ab1001e73b8ddb1cde39940038e028aab15ec2aa47f985863f5a3f9ceb9096a34123f6cf6b11f51fae29f805c8fd3157c0d08efb0b06186478047e78eb2104425f84808fcb02448dc47e380fe171c85647e182ca0e84830478f97663cfc3c747dd93fe298a3edc4ad0a0d1f6637e86ac8faf006485f47d38c522b023e5c2f501de134a3d4c6390cb9039e07387a88f93149426847c783423d7a3e2c3d321bd1f0e04482e882a331bc4214021855e462200bc017004201940a847c19c5a33123dfc1a10b391ece380901e8f5b1c64475415182a2065a12ac25504c200ca38cc719120e0f8c47647a989be14143ef47a58abe31d23cec1271db51e6e1ec87710e62399a39ec3d31fb11c661ec83d311e91bbe21885370b7a161c31381c909d51bb67268e2b0e32394a0dbca6f067a06da36cc4371ea91a3e1098d028d030a4c11b82e88a432f744a345198e7e16d228ac1c31a05143e5018a0489f71bc48cf44f587b23e3a278c73f0e8a47fa25fc6112135121e09d8149006510365b78eea84771d7411d411d86b6047215cc3b105710c0e1808f5a850b172c142427d820e148213dc68123d108061d591b283fb0e6c81341db86660baa0ecc5c3097d07560e1900a83a70e7484141bf8b7e417a0d4c1db04f505560e9827c821b1d648c74101840206fa031c0fb09f500fe0729084806b03dc68c400d81ee0752003c00d000e32a2006c227006a3cbc3c9803f02aa306428782a91c65001e11380350fd2203433181011cb61f8c3fb8303048609cc0068e6d09ea001c71982ad01e61c640d48048801b089c01a87e9101a198c00687e30fee1f84181851500c6103440c81fd183238cc0798bbb021a1f9c1068da8801b089c01a87e9101a198c0408087001a0ebc6548e6d1e6a1a34349848309e239bc0808e5b00a6104c27a8456821b06040ba8cf91a9e010c0868784800f198c8ae8f2f0f2607f4003815503b107f6331915d0fd2203441481d9855230620adc51902b5045e101811703b207f2037c73d00dd01ce0398a51091e122c2438c2a80e701cc3478495092230ca347ce97092e309a039c0731d3119ce8c08e628613157c86983090ba919a633489f48cd70c5436c871c8cd31e7434789c30cd2273c24185c90cd615446ca86a108a519a634786690ce6270c4f9853b0dde26bc74f85f511c519a6334868f8bee1a3a352c5810e661942347c6a713e6238c37789af0ce63a7c29f879c8b9b173489e46738ce61a9434d868f1372278c4f585bd139e2ef42f989c28ce70edc4f9879b13b216ec76589f70bfe1bb4339479d8d5626e23cdc6ab137216f42f689ce8f331c6c699861e8f2f0e6c02547838bfe187a3bac7770e4f1b3c53a4711878e29ac59e400b80161972250c4a103bd1bbe88389f480fb01f40508108850b0524225859284830a1412046eda2f227da375c28105061c3a374cc7707951b5e3ad8683a2be0d5c640467f8342175a33dc52b0e2119d614189448ce71a5c4f54669938619a44dc866b8d361a3c4f18bbd13d519a635289f48c5f1094895407380e63a822d3c32b14fd169675583c88b3b04c40e5457b8af62e0c36f8b868af71b4c36a8b808aab2e145c686d11715148628f87268a1f089c03082d9007e02043f0862f0f421e443c28fa120b20942286c09705c1141e37e901e89af1b2c362830f0e25134e04287ec88b3015c22c44bda36a106a251c34506d112661b7873f0ec9102631590fe801316ec24c80090d561a5c2698966870f0d5c828404b870e1dea004c0090022263c02590171302265a183c2230811012e004894e80231a642d140098932135c004895f06260ec41ff40098932135c2d18699131e00243ac8761132e45944ac4009893212f426b85a30d32263c351898d0c5600244ac83a10b4601fc2dd816503323b6c427884b06261c5c008871b0a5e02ec02585b50956111c183404b8742059403f845f08e219a41398dbd055a012c6f04011840e1b3c36a87190946265a004c5a300fe0c6418a8849109a0c4c2dd874f00220eac4a99165132e141c36b834309b208341f8800906fe1f0c40f83668a0f18ac332871b08be14bc25584ed884a44b226cc6cf0e32128a008c4d912b61d3c31585a300fe21348b2899709da254c1a1888f04860ab413983810cce19ac1be81f50dae0042276c84f10963b5c1a8824304ca095c84e8ce90c8e43444c844d98e9e18ac1a5912d0af61ce226bc69709ae1aac4b344d78b761aac269c3b71d9625ac36a871b0c2e45e225ec49912c61aac4bc44a390ca1dfa24cc5bb090616f429f85a3076e1a5c765897513d225ea236c4370b0d11ae36f8d4c88d30e9486743298652100a233cdcd1baa0dec693446595aa2b8c2198b128813)))) (q (q (ReplayFast.packedGroup 6 0x138627084e309be137465044e39cae138c65244e1994e39ac2708e588fe717d41d644a99376092c4b443ad875a188425443a987521a563ac804a8c431d641d8894489830cdc56544a993d61a9c5728a05153627ac35389eb075a18842608c630fe617dc48784a917de1a546fb4017802e202a475c01711d5219600b88648aef005c2bb4945802e25121c7c017071d20be00b882e900b005c40248f5802e23d212ac01704a9121e00b84868097005c0254711802e1c42085c0170215046e00b811a845f005c1174add802e350202fc01700bd0ca600b83288247005c0914395802e0e5256dc0171e792b5600b91ae8ebf005c3af4acf802e4102566c01719992b2e00b8f8a9583005c5f34323802e0c8a55fc01721392aee00b8f028433005c10c4a8b802e38ea12ec01704b92a0e00b8df894ff005c6f04547802e151a41cc017107129f600b8b3c94d7005c5c44a53802e42aa403c017100d294600b8d1e9427005c75d40dd802e0372019c017006515b600b856c8fe714cc3f98bf7121d1fce56b87590be22bbc2af87f302fe2c1a260c6211376284c2fb890f0952084c74f852f1ba21302509c5330b0e434c25489f78be22bba034c6f1058601a2310c9f7075a17dc4878351075638fc1e5812711d1109e10984270c4127de4fb8a12942f183c2fc4a138eb240cc2fc4a058d4e27aa501c29d0e5501a6034877693d727ac87a8ae493ef338c1d6469586821a52260c1d1012218842c390d50bf6109489a8501142e132426084c5217127ae87a89ea93e7191c67449eb95362be44fb89f3075a2c2c4878a03140a318c2548dd113d528165858213180a27d44b44a03921e084c3ac86210bf6180450189bb095243542f78aee9407084c1a88c0512d20f2416182af1a222c1a4fbca9b13e60eb45858ad70a66243c29d8e9f225625a44fa8bf718c527d61a883ab10e527ce2f885f715f22c2c56b853315de44b44128b01095a12d42838b0693d7287c3f0c3570fc1278e28c88aa93b3084c69249cfa13e25a24e1c4ad0bd50eb61d689b98eb240ca4d9ca8b0bd526be18b8c9c8f2f1d6c3cb497ba1d21de21d6d0f5075a2b923cbc0170f2d0eb61d6897b14c126064478b0092f72bbc2fb890f0c0b068430240bf8eb602fa49fc0791c8d22568a7871c8ea317dc48743ad8ea21a9c1d640699ffa01a47e347518ea22b5a43fcf2d05d9076e12181da8ea32b941d6869315f210e48968b00875b21fc3a88acd15961a5c1d647518ea224fc4bd8adb1ab222524bdc93f10fe25ec6468ae3096a3c7c368869715bd25ee49f875110fe2b844a8912d0d2e2bf249fc75115ba2bd457484b50abe2bdc75c85fb22460c74579487f95ae1d4443f8adb15c22b74458c4b51e3e22963679016912b44e4576487f8ea22be421c9139160d217e3678eb490af068404b8c688ea3225434b88950ea22b2c56683ad8abe2b3c568862b111e090c1d689b3120611a450943ad875a0ddc5b984988ea322543a888a515c51d46458843910fe2254458885710be1d4421c912d152e434c32b85bb048644fc8bd8a1a8ea31d442dd8d0090af10e442b48b191622252463c6cf210122c657b88a58e4e3bba44ac6ad11131d5c37e877890ff44b4575485f8872217a3a8c7511de1217e42f912d12ce461c4db485fa1a616ec1d68eca90af44b452e483f858625bc00940518162446402880bc81f3392407c833e90571d44837453395ca357c57c4519802e3eaa254d19115c9119e09c80d487131bf47bc40d5802e35aa061c439152101ae00b82571072191c41540698c8e423201dc2af0075019e18983b107f901962e48eca8047005c0a68dfa802f008c8838f51002e008c14e806b00ce019428c8ee080cb019c00b82a700d2008c1c4885f053a0cac49f84670d462f3a00bc065002e12a449f4017802e019429986a901aa030c2fb85568a67005c03285f71745005e299883f118e019c00b483f80ca0354061883f1a121aa42f98556907f008c032852f01aa030c4bd88950ab221fc2de8d6f040e189a276c26b05e1019649f802300d601944bd885713020e6c42f89af114a1a64458862b09da12ac2df889521fe22242fb8c71107d13b6452869909da22c24d7c6a3127d26060348065055a1a8c34c8243114a223c458497b8d461a6445288b100460e9c034806510ea0ab228cc7450a31253e10f8404918f0ec401148718a7a3caa068c5cf09a101be1e98e5d1d59008e03783a100de008c06883b710fd0346463887101a201bc1db889500de0eac1db806700ca172c0c981271ba2215a463cecd10e201bc1db85f51129227e05482f090e3253c4388699116121c64a780d10e9e21c40358067105a17ec03783ab10ae0d0c8b988c71e9e227c2af910f0d4622924a7c3b700dd034687a885e80df43d40378857129e019c03280d102863ada068c94f1d9a019c03285c7033101be4a7806700ca01bc0938eb680df43d44a785c706c601ac034806701a216d40378cf292eb3efc6a749638e8a0dc24a7d0f5127d21d6121888e90e321c435588749293190437e89f0928b2dbc025430787620c1a492c14b1233419c1d48f62920f0a3c8ce48fd8d8a1b2c18790bc91ef10944a445cd8eaa17320e2c75b038923d65928ccc91db1d643f385b4872b0e5480b41c582fe024a000c001038e071466c40018002) (ReplayFast.packedGroup 6 0x441449290f90aa20e9c57d8ba306ee0dc4413826508a6076c541847d0ce52e8e8828deb00aa0db412b8ba29bd71d741d3836f055a1d1433b84051b1306146c44de182e616ba117c75d045e1a1262bcc570709376e1a781651ac71d846b14dd59d1e124c7404dd388223b726c5cdd31b1612242498e869ba739fc60e848d1cf537366658b99006536be83f91592095158e0a185629b532c2c29d8ad69b2b17d42fb845299c3135467090069b17307c2428c209aff429c3654d6b98ae023c2098b0c9833304c60c4d599716250c54287c716c9355e33981da9a9f0b9c7b04d418ce600fa3d3c073007d1e063d38780961b2a0c586496392c6164a699c08f098e0352534cea514d1349e05e8a8b1fd5348e54586ca9a3f14fc5938d95169930667328e111831346e00186c6973b0c3c16347938d8e1b24047851889df13bc74a41ef9eea12343c98e691afe39845ce81ef1aad34265a48431164534164a18a8521be2d9261ec5871691305e220916a9823146c3fe4aff92f244ec4c644ed86ee051c76b810b09da0bac05680c723fd1e9e3d38afe8ce719cc6088c3d182d34067398e6b0d66387a609cd01182e122c6094d01891e37ba621c82704ce310c8b54ca58e86108a586c13f06e129a66528e5a92e729a4159897295ff2bfc5864cff856625e267cc537164d30467518485182133ce185870e994b30642448e649887196c621836e990f10dc35247818f022c2228acacf14fe450a188c4f50a2a3daa137cc87015a09ba135c3110ef1042e085910904d645b41b781471949323e1f18c3090e3112432e87410b25214e216887086eb1f3c7d6410b84d60dd40858743191d042e135910906ea042c3a18c6690134054429414f811a022440482ec818710cc061407d829e01f266dcd71100e45a406e4cd98e7e25ea666cdcf1952121a660c0c1019a0cfa654c35d057e0f22652c4411505328615f825c8efb18e43be4c9f88862a0a643c0c7066a13c41754c859dd2275a570cb3f16222ef457044e38c26138a640ceab05592f6e01f8ae688cf0d442334baf8c722f6a57dd06b175d0e660748398873f00fc57d41f783ee1b1a036c39f00d902de29480b68a170bec2854c6f81ae3c1256ac087205d2b065b78ad484bb2dbc560414d84ba053229cc5391d5d317e1d58f2313ea097c19582eb046e0ab40c083fc97a7028c5e94c598eba1d0c62c8a8298bb0bc41778c5b86420b3a532c4370866299262cc47d0d090e5e1a78397050636f262bc26500ae0dda5d6d06b1759315609f883906ed314e18b8f6c81ab0eac54180d493ff27fc04940d5957e00b406a44678756119c71f4b3784ca42c2506c5bf20b900167268e4b1ca235f40028c9e90233aac17541b1836620420b3c35f0ae6059c0d881248b5316a45064aa382c644c44164a2b94d228ac59b897322ea2a8a429c85306e131461b8844b087e2a0a627c14d04ca095c627414d86de0ddc0a68a828047008c1ba4c4f80462a0c1b84c4d86a23b5c625d02b079131260af8bda97bb2f741754c4781ee0bb2622c26703c9310e2218353027d310606b8d8a94f3445c53c4bad87560d4476b8bad1c7d30ee23e8a82984f15cc61346fb8df6454261ac267200109a61ab8ac484b309a412c80329867031c06d8556985f11045db4c2da1823bb42ab4c2b8c76371a613c7611bfd2f9e67d8efe97bb266c1764bdb8c7a1f025e7d0090a012f1e06480d904492f06197805a902315dc2f542cb85961b222a7c5f12036205a2a5c0c5019218520a7c54b0a9e037203ec21901ba201c03e413f829e04fa384c8110b2509de1d08276827f04fc019415d86b60572383c7090e0e03725ddc39b0b8904161328104976f29fc1c74bb588ee07625d9ca7f0e8d245634489150ded2ebe1d38e3f06a23b845d6c25704ca2e8e08d813915b92e662b88adc972710945c7c53b225527fe1a883a710e527de320877c83b700fc5878a1f14c2076c58989c387c6336a0edc9ff007e2c3c57c8a1f14c22dcc4fb890f15ca0f8c66d8aef0e9a076c4b487710bf617bc2b78f5f1abe2b5c0ce89c313f5076e2f78d5f224e0abc0ed865697132c1c88b896896e7298450f803f161e2a6c4fb890f07c63bda4fbc03f161e298450f83e30e9a248c4fb49ff807e27fa504c6d31e3d27fe5878b0b143e298489382af23161b3c36a86d31602462458348b18da622523eec5f715ad1c0637f870101b90c6e3ee8a090fba0c6c52547dd8fba0f4c4ff8a2089530d5c89843ad98ee0e4a01fc4a90d4e12a487d803f15f212a41d68b73137622c44b488e1143e1d6c8a8817f0d9e2c1c4df8d10916317b42f98aef15ae1d6403488b1160d2dce5b9803f95f212a41d68b89007d2bb67ab8a60807f26ec2fa8a9b14c2243c109871715da32747ab8ef70eb60f54349817f22a21dec5808b070d9e17ec3158f1f0d6e188c1de803f20412e261d685f5029644dc57647f3884a049c82e44a9875a1fcc68d83ad0fe6249457c8b89143e26ec1a183651f5212a25c4c8830f2d12fe25f85ae962717b4577482ba2261de23f9cb1310562a6c58990f316161fcc1d682130be62b5c29d8a752206188a3f9c7f3121d2dce77a83ac967b15a456e4b138b860eb2576ca9b121e281477b4acb86420cb406e4a0594c22a6c1e98a1e93d7031c763480b83560c8a271c61101b9)) (q (ReplayFast.packedGroup 6 0x119605f8d9f16e611944b682cd0bba2a7c2f781ef227619b254fc551016214fc6f18e8f195e3894501c2d70b45119605f8b731b3e0e144b184530aa202c43368d1f1bc63a3c6578e7f0b460b6439084648753171c1d449b3a22e2dda4b1c8fd011e133c06a43a986de1d0c39f83410e8a0ddc0a380bf02a2258c34f8b731b3e280c1d4498b94f6431c4c645dd953e25e21d4c151017e0ddc1b787450e7e1d0c1a989630d3e2dcc6cf81870682051c09384530752262c5a3819d136637846c585dd1bb2030455f49b38b3226ca5a3c3c111f62fbc52a45dd9bc21774211498b86de0d4c05f83770e8a1cfc3a1818702a2258c34f8b731b3e114c1d485bb024e38c40f786931b861b7c4c543a9828e1afc349858f20fe03546f083a9099e152a4b1c377030e0dbc1a987430e7e1d140a38139017e367c4b185c112da2d1c2f7868d182e2c148ad8de0968f15447268aff8a7e36a24b1c15106ee051c1b787450e7e1d0c05f8d9f06822dcc4b18a038bde0e14117866d15fe44ec54f496386ee061c1b78353028e02fc22985511b161ab423e80e919822afa2e0c0bd151623f21c2cd3311f9054605f814b21520dc412b82650e8a1cfc1aa85c11b3e054462a85ed0b86258c1c285b50b5e058c5a38f59140610fc0a583710e861cfc3a290a904ca099c05f8d9f02a217b42e18963070a16d42d781631eb2241a0a8d0cd02a12cde1b887430e7e1d144b18d6b11f92c1658286150a96036c0b64b0581ae03140b64a9f9692431c5364a238c5619445de843714ca288c1e98a9e95f7367c2aa8e52951f3a3c611848d1d111ece36587b3058d28ee14b8c5893ff38b484549199baa308a3dac47d09ad030e54a8a8f0186195235fcdfd0d890ea632384231b16132c2a9416d867e464a05fc16d017e0ea22b1cc2d18210ea688283a902d90ff63ac87031a6d0e9e307919f0aee205c26786bf1506275a0b6d107074e001c0b68afb0d5233c448c89f520d627fc2338ed71c7e31040178351079606e41fe8925048615543da856314ea2c723dacb8721a22dea1fec4c5232e2c120b6c0f107fa097c0b643fd92322dd487c80070d460ff42f789250d5605b4121896d0aaa1c6c2b180bb14f62dc41798b768ac7434432b87b5111e10e459f43fd800e2e8c35586a300fe158c48c816d048628ea0b6c91918be001c48c90f9166e441406a8ba31dc21cfc3a283a706ee1aac34c84710b6a05b41fe83131a4725b4682c5550e3924666828918960b10f45824d05874e3d8c76b4cd783720f2a5d1c5c7000d2e663238bcf0d96346c20c8413186612aa48cc0f121f2246466b836d166e441406a802f000e2e6423885c704be2cdc88280d50c8e00c4003807f174634cc2098c5709552046195869910220ab266bcee1166e441406a8007074e1cfc3a284710b8e43842da4c57986630f2621ca47128e2da486f8a8891f33c7c47c86b4987b0b1c68d4c11854612aa5efc6470f263b4c3894bcf898e1b2a366c6470d992e8e32386c50d960c3c6bf4b7d96522c5c6698b1496eb1a640034b058a8e353c2804afd964e2dec5c18409169929e621c8b4c947708bc509d0d10cd9262e5af90d5168519b63368b7e92db26545c38a89148e445c5c64007874e001a401c4430cb9001e00382a31005209e20d85b49007001c1bb818119ad1eb657e8b0518622c22003c7ad000e0e9c4a747fd8e7e1d147d185b88f5b0a743d6467b931619ec51d47c7886610dc4b647ad874e36d4003467b96fa29e45ba4007a20e001a2acc0890ab1001e003834f209a411c1d3867b1ade05b46b14559811e030406785590a0119ee33d8007186a1ab233dc397000f0e9c00383fe8cef2dc48648b7e8cdb24d45ac8a7b0f8e28f2230d0d103dd0b9e2de8a6c83df341452240078672001c413800708c207bc1d3847d05ce0ddc1b8835510711186046808920d60bb442242e783de001c1d380e900aa0db412b866d1b9903a633b82ac800f07bc0748007074e30443d6846106ee0dc4173835518ae140420c883888c3001c07481ef18221eb433d84608f5b0064044808f20d6211428091091f81118683f83270656272c230826704ca3f0428087ad1e85118683f83a706de118462b8bce8cf707bc23f87fd074e0c9c19589cb1b1a2bec00381ef0eba0e9c3a2874318ae42f428086710bde42420f7d0f9220a07bc0038b3701aa37bc230c3a7182e1ab20f7c693000e0e9c7b181ee845f356452241ef8d1a2bec0ed875d074e0ddc1b787450e860d541a98d89028e37842f786951d820ff41958e4303de348c33941ef864e0a4c33d822e81d317cc003d107000e43e461a83970d59001e8838ba3053a37ac003910521f20e9c1b7874318ae19743564007988637ac5d1832b064e441418990f9074e0a7435682931dae0ddc1b78a130e7e0d541a990bd028e349c8b584251516001c6d487211615001e88283a706de1cfc1bb8de10d2a19ec76b84611b1215440748c13000d03a609385bb02e6200c2aa8c3d1bea2f7c6808ddd183603a40f74de19bc216e2621cdeb21f20e9c8828c430d5937ae5d190f9074e37ac882829d052602dc1bb836f028e31626f5d0f9124a2bec2a883a70d1a114c6ab4ba3a1f22e8c413cdeb104e1ab26f5cdeb1bdf099c3564deba20a0e9c1b787450e7e1ab41fe814701aa45ac2088d889747) (q (ReplayFast.packedGroup 6 0x2c605886a701621aa401c906b08ce0d440588bad19e23bcc22980bf1c7e049c76b824313ea118415181870186117c20e907f08361d242cf85ad033227ac5f38c4d0d8a1b3c0b985bd156905ce59d90fd168a2a9448a8a2c8187114c0618172830f2b940c38981231905ce2fc83cb0bc6177c5fa8e90818700c422981730236030a0c3caf91abe161a061c5f90796178c2ef916f1d2102c601c8187016202fc3558ed719e241ac23383510546030c3a9841a8187154477984531dae090c1a885c900e6030c314826f8ea635a2061c0c30ca62bcc57b839f22ca2862128cadf15c62f6c5489165142902c601c906b08ce27d41378c33189a191c2a884a5093e02c4128426f817e00e44fa906b08ce33c40c386ad1dae0d4412185c708e230442128413082e3eec3a4826f0d9e1b142aa426f84de0b9c21e865716fd10f632b876f07b62ae2173c95914522e3c479426f8cae2dea128c02f06a2335c2388aa2830f2eb401c40ab95522d448b98a308073118405588731e461d1439f874300721a7c346910922da0354209841104a2412c0c384d684a3118412f810b00ea21cc1a9873f0e8a316c27641878a56378201cc0ab04be00e424c85c9007106166128e8509263a4a0c0cb4d0da62d4203ad1a705d500e60558f2304be21cc1a9873f0e8a02fc01c85ef00ea0cbc3548a4316e606140c08237059e0ab406b818702de33f20c0ca43055e097c19782f10d521184854887306a60d0479180bf1a660af47868287055a13f40c3818102de09446d28da3043a0b9a128ce391d1e3a346d98e0912ea355407982f7010e14146064185817e367a03ac461015600e463580d510e60d4c3a1874504be0b4405f8363030a120c03f843d04de09446cf86990aaa37947428c25008e01d2137c43d0e861d14699842308de11cc26b4185815621cc01c846118d603541a9825f030a09bc27f8c5c84df0d4c3a1874504be09443568c6b0e861d1412f847d18b2108c27b868084a302e487482eb05de0c8427b8ff308f6108a0c2c0bf0156097c230803910e631ac06a85ef0e861d1469981350cda13fc17883130d9e367c38e8c42807302ac12f90a910e60d4c79182d1017e11841b1867704de367c0c2848300fe1ecc2aa80b91bca309401c807580ea1e543c88251176208a47058eab1c4d1ece05f80ab1e46097c854867710e60d4c230826f1b3e1a640c2c45316e615440c287ad953e2e8c59d41859cfe347c29f81850a4236b233bc0ab04be19dc1978a4305e21a4c366c55b190119de23080ab18d6035412f90a910e61d0c3a285f9099e1b1433b869909ae036429588090bd519de43987430bf2133c362874504be114c336c0b70845177686886570ca61eb421b862b167d16a653d8b7b15722dfc6cd8b708b43434432b895115c107be2aa8d9f03de3c3c5c58b51191a2ca22baca3314160f641ed8a008ab31cf42a2cb3103422482236c47d01a9118613290ae85af0c6c2878a230b5103fe29f8e4c815743d405540b1899e15d421140ab817e02ac121826701fe02c46cf81510bde1182058c0ff016202ac13282571a660b5c3a087430e76191c1b88abf027217bc04680cb106a1e4c7ac8cd081ff02c40558267017e03fc6cf815104861aa4447869903df15545c28abd0d1229020a8ca7b147a2ddc1a5898a81ff02ac0a880b100fe099c1328257048602fc2e381ef0d5201fc07f86990cda195c447870c81ff191c26780ff17321b141878c3c83df2afc8668ea681ff190426787b2816302ac1338243017e05445b98d9f01fe02c42f781ef0cda2fec5a88a311662270c53640b1817e0544055824304ce2dcc6cf80ff0162119433b8b7688cb2a7c1d4c88f21422e02058c693016103fe05880ab04ca095c07f8d330d7e191c55f85ef10c621bc46589c3114503fe0a880b1015609941338257048603fc13282570d7e163c06a84cf0bf10e0e1518d8a816302fc055826716e6054412b82431b3e02c44b682cd070617bc50981ee8707114c2a8853f1cfe38946848a9f174625ca058c0bf1b3e02ac1338b7302a20e0c22985510162347c7478e7f153e3002058c0bf02a202ac121825704ce09945b9838301fe154422980b081ff18a4323865311522afa058c0bf1b3e03fc05580bf1b3e09943a2873f06da258c15180b08707099413382571a660b5c3a1873b0c8e0dc41c18559157d0b5e3658b9d0d8903fe1b88595030e362a058c26504ae02fc6c585a10b6e06448668bc713d6035416386cd08fa1c4a055c0b10d520ddc1b78147075202c405580bf08ca367c16b896c815701fc4e58f3301561a641568199018e03fa16bc36f06a60b3434c8555017237947138cb11c020b5c2a2446581620dbc3a1873f0e8a0ddc0a3896300fe0dbc1a987430e7e1d141bb8147017e1a642c78b0501aa11c46f040b187520dbc1a987430e7e0d043a28377028e049c05f815108ca1a7c5b98d9f17120b342ee80b10bde07bc4c585bd08d902c622980b11746377c6568e81140638825d1c431086e2c725c4c0bf1b3e2dcc0a381390d7e0e144b185b7151619b454f8e7b1d02123c7cc8c1c953f10cc21b8b1488cb0ea41b783530e861cfc1a0874506ee051c09c8151017e367c23285c112da0b345a38a9f0bde1a3460b81ef0aaa02e455f8e2716eb213c159886e968f287c5878b8914c1) (ReplayFast.packedGroup 6 0x22d444684091151141645e884310de213c4468867114513de2b98c8489db127c01f44df94622d244bc917514d90a1e160807484d709ac14344c58e763f1a252c3d312b5126624c8ab8893f02ac8998bbd0c5a2e020eecac71572077455e449996b224d453d87c51479124e55987e915511226378872b1fc61b12242c71b112202ea23dc5490ef111be55c846f157911ce4148c4288df2a842048aa888bf1d3c1a5910e88b700cc08d81150b6510f626584238e061b1220ad1a9009e063202bc0570c7646ac66e8ee5023617020a6c63b235605341b78413082a1cfc47e4421883a37820b9c51902e600ca20fc273080f18ac33343838a56135a07ac53f01e90b9e5cd918285bb0eac16bc14b0b860ddc12b8b36859b117c33242c78a7a14c478b426f8486061a11fc3c9047e035e1e5829501ae0b241e44251855e2e520f8cb0715ae12d457741ef855e1ada0f0c32105d507765618d3512bd06c604b82dc831741fc7e886c482fb35846b38489179905b61d5803882a336ec6e2849317d504f62288c9e822729ec159898c81ff2f1c55b40dba276030e5fe8c868157036c533400583e2351c6be8113000900e60558351110a00e2057c57119c902ae01c80bf015602bc627808d0032009c2fa85f718d61e4c07f8019011a1aa434c86ab0d4615546cf845b018622a207fc039015e313c2fa85f10bee31ac0468019004e02ac3c990f51146223444c891b168d036e5508a2912e245d459140c39d0a389c3868f0f1c0102be01c85f7007202bc10080bf01561aa4061869f0d4e2dcc34985f503162a7c065d12d22722e02061c01f005e00c409a817d0f26132c1638e43018e154c39540b1969233fc53640af807217dc05784710072080401c80ab015e06c4208847d0162032c05f8039027a1a842fa82d70aa2126412182a30b42030c51585bd1231032e01c80ab015e06c420885f508fa02fc058813d0d4200c416685510ec6166420d85f106820b5c0a880cb04860a742a882d70bba1bb433d40cb8bea0ddc0ee80cb01fe19ea065c0cb1cfe3a0c30d8dac819710dc53284330f8e431c58840b1883a1b12057c0bf016202ac05786ab0d322bea057c0ab007202bc09e86a11b2a036c0b68873019505b63a28ca4819700e405580b1015e04f42fa86a10aa202fc01882cd0be20b5c0a880cb1b1505462a8878102a23a4c7428e2704a2030c4a884dd14ae258209ecc450d5902be34b8643015d036e09e86ab01b5054618d815081b700e410080da82a31e0412880c31e3e3a1421c8ad281b704f435080b10062154434b8039082617d405f85f109aa0b5c06580db0192362c0b682430bba030a09ec413084200e405580b1027a1a8c05f85f50d3208046cf81ef02a104f605f8d9f0aa202bc2aa8e8b1d263a142428da8816302ac32380b10d89032e01c82a31b6902c687a8039082607a405580cb0d5a120c05f85f50996133c25684070162097c79181171d56078417890c11b3e2bf45be853b1d0e381c6f18f351d2502c601c841303d202ac06586ad017e04f46da85c7016104f6323803118ad032e3238699015f1a343ae89071b6902ae01c85f7007202ac0d880af189e00a40468019004e20d45d485f118d6032c09e8697117a228c446884f10de34f443140cb819617c47ac808d019a14a47f9883500523c3435f84810b8e3b42057c039015606c4018841d0bea09bc17386a7006243a452180bf08e2367c01890e90822007c294869f16e61eb473e8e2108fa37c438a8fe7015e0c2c73f8cad1c6a137c16a897085cf080435f426f815600e41378671017109be20e81b10a521ed20f4c267017906c60478419189d062e53d8b7f147a26cc4c641878b0e44bc2c0417383d22f3a055c0ab0bee00e2055c1730d4e02aa09ecc4f1da6033438a40ab82e61aac0b986a10072061c0b98697015604f401c4189818e0324389413d817206241b7837104ae099409e818b0b1e09bc627418b8172146436080cd17bd06263a28743031105ce05f8039188a36d40b98d9f0d5202fc5b98d95036105ce01c80ab02e6311444287450bea02fc3a18db50486050c1518197106a313c211842508a61a6432b85a882e7171c01c8db5188a061c0b941898846163c62741878bea114a0b9c0bf02e505f632386be815700e4442873f01561d942e480ab807236d40a18c45011e313c2098525017e05f405881870d5202aa0c3c5531f6a01ec0cd417d817e00e46da8243110a1cfc0a18201188a023c62784130bea107c00f85250b8e2dcc0c3817d1b1641dc67d8fb502021ff20bec049031605f40f181890b7106c63918382830f143c851857482e715445b982a30ce5045e0f082ee816330445b982a300e502ae61986990e2500e601c835120d6119c058802f13ea02ac09a8c4d01ae061a055c0b10bde00e44fa8173016241ac23380ab08220d4471f802f083619f408b85010a52335c06b8baa822f3c440c340ab807241ac23380b1005e0d440558187226224ea055c173007241ac23384610162045c39d8e91084a1d4c01783510b76166c05581878bde335a055c0bf007241ac233803102e638fc0938ef308c206c42c380ab166217fc5a84173816200e48358467005e27d41a884611a66131462680d719ad045e8358e3f0062046c1a88de1022e0f2a061caf315ee0e7c50c91651529)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38b45d7880285cf0d5c2e942d782321ee2135c165032109061ac824084cf17b4132c5690b861d840b28cfc84bf05940ca42578eb6012a11fce17006508062ad8eab07620ab20fbc1631ed107a610d8223022d079616181f681c303847f441b58ae606d20eed1a900a606320dac7591b3a275a0b6c4ad02d905ce825907505e105b6367904a829b01d413c80c7059d051e1d683ca828703146764139858207da082c725020900ae014802b0c95045e8d580da8217170c82e400d8ab600340c941058e46042455d40f199aa2b0a075cb1d16b212d45bb40698586131403440e9846a403a06dc7050e06037206bd0350d6d03563688e2281a743144bd40cb855e12b47f540c18a8e140205fc93504262ae202fccf5214d00e601c8bad00721a5c01c839700721d740b6805f0ade439c30780d3028e04e46f08c3b15b9017e01c80bf00be050c2fa8201188a035c060854880bf00e405f80d30296017c346849901aa1a6406d80ca81ab0eac43980390d1a05b434981470dfa3fc428380d51a66104c23e8699147615446ab405f817e00e406980e90296017c24c80c181821a6406d40e9828e05b401c86410dfa0b9c8ab846d13e1034e05f83ab1e46017c06980d70a92030406d86990071036e06d81da81af0eac791816d0072190437e82e722ae27c423e917d01ae0d4c1aa8c591c8620e403c80e881af00e41b98ccb1071034e1d58f2300be02fc16b85690b8615242c988f706ed032e0f28a6c80bf1a3401c405780a6317201cd0f501e200e42fb805713ea05b402b835120d600e41d5846706e227cc67485ef047d015e01c85f700ae03c40b6405780720eac02f805704be21cc521832f0bde1cfc3a1835312f61224178405781e2017c05f823900ae1a7c3548549018200fc21b80ca818329b45188aa901623ab202fc3ab007202fc06080d304be21cc79183410e860d4c0938c6b00be042c23080d50bde126407580d70b3e44b42128105086e00fc03f85c708e2339c25584c71fc63172082c559146103ae5408a0714da29dc315874f1eb903061d580390be603041a785ef01d6041413f8efd024e04e461a8117071e05cc314857506de090c32941179086226443787e91145030601c85ef029a051c01c85f3017e1d641d580c1022e090c0da87450e860d4c1c281dd0a92137c2cf912d086e00fc03f826a836b02fc01c83ab029a0304690811681af124c48240c1824e17cc05f82670d4640dc3a1865d182e109406b81b501820334431884f10f20cfc1e98bbe83cb28c42ac8aa8836b29b422e8a60829b00e405f83ab20b60ddc12185ef022f045c6ad8ab8822f167c08b888f1269045e2cf888f14f628f43e28b5881af1d0c541844f0cb901ae1898b2e80af17cc01cc05719c60eac03580391742015a035c0d700ae0eac035825f10e63c8c1a98cd9022d01ae87a8057174202fc06b814d0486099c03583a900ca11942a4414d83ca015a06bc3ab08e608e402b820100ae050c1d5805701ae1d641b883770e8a1d0c2f888fd029a0ff4268915308321aac76582a307d635020a6c3ab00ae0dc41aa837704ca17c43ac87450e8623f423d87930e0a035c035850f189e10f410c8f6f0d59035e133814d03d101ae2fa805780ae0eac03580391bb63b5a035c3ab00ae3b5c132906b04ae035c2bb82671c7e0d444eb87590c1e01ac210864a80d71d64132825706a241ac03581b5074d035e1d580571dae035c6ed803881af0eac02b8ed704ae41ac71f826506a221cc06b89f3161a17e2239c0f10071015e1d580570072376c02b83ab200200e216ec2dd16fd11be56b8e5f15dd0b765948b0f177a2e1209fc7ad0a6502ae5078b7e80af26e402b405f84be42a202bc3ab00ae097c85485f880af1d6481980570d52015c11c86a70a0a02ac1d5834f00be1a7c09380bf0aa600fc16e8dbd020a09fc1c78629027d017e02b82390d4e017c34f8553075602ac82a82430d52119401f405f8296017a16ecabd177a2a8209fd133122e299c8e18b16815702fc02b86a704721a7c2a9849f00cb1aa401f405f87563bf402b82390d4e141434f83ab027e00fc05f849f0aa5015e1d5806500ae017c16e83a90486400402b82dd017e017c2ba81dd09be02ac21c89b9225a167a16ec6a30d5a30d44dc846f04ce02fc02b805f075614140a38139159e121406a865d0ae2154416e81270eb210442d085b502de11cc609853c890b051c09c8acf024e099c2dd85a10cb911be13383ab06ed0b764828aa115521bbc54d426b8eb209ac156877b0c2233cc3bc405f80ae0eac2f6850500be052c09fc5bf0ad231442c9405f80ae17b428283ab00be0d3c8a18629027e154c01f9133164e2c843f58b22827f099c31e863f027e415202fc5ed00ae02fc02f84ed0aa5017e28282670296017a02bc3ab017e015c1a789f305ba44dc0a381391b7a1f8c13f90cd00650b7602b8c35075616a202bc0bf05ba170435583ab00ae26e424c846f0b3e44b42cc88a5090917061d582dd00ae16a603286ac80af1d6413386a303d2015c1bb45a1884a161c5a48b4301622e545a6459f950224f45af87c51481166653c8b26875315d41d4888f239d15d65bb8b7b16e2044c5ca4553963a2ddc53d893516b2044c0d08cba8a932ae45bb8a7b147a45d44c6411382262dda29ecb0112d22204583450f9132) (ReplayFast.packedGroup 6 0x22067ab824322e121e618990ec8a1f074c55e82130be6143c5904873807227bc4398b711b0e3d5a439c98f10e61a7c5c1487383a62af4351907b160111863f58f5703a62af41ec8fe50486118418982af05a60bac4c7446183a63db455e43e9a0620b0c79b883f07d211cc39f83cd0a4a1dec761846088c70b0c79b883f07d2118c29281891d862f72433d03105861d0c68d48638e9a17fc69641d39f52074a41cc69d12362c02405c3e31245074e40581d3102317cc59045dd8bda2d7a0e9c1d31006177429b88108bbb1774219881196021aa40e945dd931e0694895893c83a7202c0d2893d131e074c5208b8310222c8404b853b007227bc1a1883916e2361c1b481270bba13ac425c5cb238120e60e98a41034a202c5c18811164214ec01c89ef0686263c49e8b21012e22d427584250216049c0a4813b06d22b3c60148118be6202e3f581a50d7e074c6e88a4086e717fc66983730ed920262f88b5e83a70cec0e947ff8bea2d0a0e9c2e715021ffc01c89ef03a6263c4048b8316420d1449e853b06ce44ac09385150d7d20260e9898f05ce2a0401c89ef068a20241b241d3873a22d401c89ef05ce2a041a2825706ce1afc19581d28fff00e43ff48098496200e34f8b708fff27bc1738a81127a1ff61a28df70be62d0a3facc610d6d1fae01c89ee8fc71a6c01f47658e9e1d2c52447639b3e138654787630ec9060e0c184e08bcf23cc0988a30891f00e4334448d8bce4232245c7e3091a2fa42458bea891b12342478dc48fc736fc5f284971b811d8e24b848f1d0d0a363b1869f23560e6c14647638c7646ac1cd82e70d3e0a7c12b83050d1a30f2194c03314fe35da110c32904420372366c68d0b4e2f5419582630bea1b3212fc2630125079687a8b0a83bb172412f400f8c7629c416180bd03ca003c0ee4723a14a2c02339c3a30b890c365878a9b07b2298217bc99f135109b6136825b00650b7607b899a83bf0bdc8bf405780b2015a02ac6a90bee1a9c12182dd0e4617d434f84530fc60a8c150801f00aa077c18642dd8be21a7c3f18059053a0b74395430d8ce61fd216ec69f0fc6007c15086930bee1fac353830d0d8a1d0c39d85f502fe1d8c85383cb17720b7409f8c948feb00e43fa85bb18c6391c3ff47f595ca04fc0c38af88fd7024c72047e3846200e413843ab875610f23e3d04f0e86004a3e2c6d3139a1dcc2e884f48f87112405e47b98da222523dac5690886114447a45538c760b0c63385528f67092c01c899c8f2b17d42f98d188f271a3471647918d4200fa3b2cc1f091630821d3c03f073e0e9c56c4763818e3fda3afcba50002123461b456d8a3e1c4a269c35b067908ae030822a870f2dd445e42fd81d6212a120c2bf048108ae11582fd09a500060008d79000231cc66442818e8231942b6427f988e2f7208ec2350c8901e6131832b17aa029c08e815d055a0c145678078823b2f5405385a70ec209fc1408387023a0b3c56783571caa1a0a0b9c71b0e421b3c18981728e93098c0b287491d3a19723a4c3050882113c01984558cb2371a1c3c63b101a319c617428d8d1a1d8412b85a717aa1d243518165060a0a7c1c3828d059e18ec615880d0316014c22a8a8b0ae20e0c2dc474997aa169c0538305053e0e1c167863b185e2032392c1d908e2121a0aec76102b91c562aa8d4c8e232ddc0759122823b169c08e82ce8ae70d6c2b9407980f200cc22082a30cb914e6580898f170614e459046ed884a090c05e46eb971638046a68b8486e314dc311428d84ae0dc42f6828c8d83250c0988b488d7f2d0c098893c8d2b0abc68e468192f204c446c45198c8e06b428c8255014a063233ec1a113b919ee0d08f8e80db0d5c036454d899610fc2a646778c8e1f02338cb2908722d42336caff19f22c2a322d0c500e9190e1ab90308bbb190c2ee8643111e19144b8843312d1190e321912d131d1916125864f138a44cc4dd4643a30e44b44f7461b8a7e27a22eecb0108662c82261c05504e1055663b8f6902aa065a165c4c30595050616983be826f112c506411b82ca1d8476d85c7026e0504019811b08e216d2182c359060915ce2b98f96851b41242e1826503fe36dc14690ac871f1d141c745d3811a1f0a09cc649027117060d683ce87070e0c36244c7898e00ca2d4c303053a06321d5c3ab0605168619583b1129d167e19590d708d915de0d08cb48aeb092c16d455981de1fd22a9c47304b91526161818d08e6029c12e4547868240c229ec3b100fe2042299c02f03711456212810a8a1f4664824450589b21c6a0a6c14d18b914063ad817e89db00fc56c44df8c821d7a268c79d1ed513162e785b681a71d642b480d2893f1d644a24267843609920e9c1d304cd12663148376892718ac36a866689130cdc19391b701b90e9e32683a6890b0e843f1447b805e309a120c645048111ce3238bce88db0ec434a446780723f4a232c639189111860458710887b0b0c1f488368843016c0c6808907550fae16191a9003e17b44b783ad8026205426843ab858620fc1e68f370a4a202a1d4c6d522210e9e21c843317b50e5e3088aca870b1bec8a480dc86ef44447d983738d9e3e7a1b8c6a3067d0536027814c867f170c19f436f8ad2170c4174355873a253a1a9c39d043e1f8a1a8c6eb1b6d0d3e22884430a290cfe82481d902ca)) (q (ReplayFast.packedGroup 6 0x77601c839f03ba0d5c3318213121234541e58ae9033a32d4685466383ca0d5c6028965079240c41578af5172a198c57c41dd94b60e7c1ec89b5068a0d9c1fa8127040e2be41d181dc8d670d0c344917320e63b9c28b81ed1851198e3398af288c71a5c57c43e987d2118a24cd1330866126231fc2510791177643a854889bb3c7c38d84dd0ca116e6125831705c20dac0e48c048b4b0e6c34685510cda289a2cdd1b513e5165e2f291a28a4314841fc8ac6824b17b42fa8569005e119409d815f024a1cfc4ff9056824b00bc0928747238e06ec2d880d91db904f61b0814b027a164a2cacb8d07b22b1a252c959094a257a2bacaab06c914e606d89e285cb0b944ac452d8fca4082294c6b30cd114564a1892b096a245a27ec0391375051e1ab814689f322d446586df117913ce33486df13f9104e2f3899c873318f432e425f938a27f412f89dc85cb1ecc51e42cd8e023de2163c2151f4e189a155c263001d097e72f8668830b44a40c241f58062007c13840a5814a0bb20f0c6a30cd9061e2098c0b0b6d06162db85ae82a714ac06e40059ba226ea001cfa9000a000c31d863f0e76054c4bd82630d3e1a340f0882a82fb0f643e24153800a098c00186590c7e18ec34f8d7118ba13f435186a10d1a025405c855502fa367c3b28e53055606143b78b0e800b098c34686a10006196431d873b0e8618a43a086a30bee1a7c3268dcf17a617bc0be81530e861cec002417d87421d220a9c0b90aaa025416887650b4a1ba41e58bd9030e0aac16685b91d9205f40a98bff1b32386469c83991c2905f65f88d911bda37cc1cc8d2e82a7089c12f81f502fa2f340a98d6c84bf362c74981531849061e6ee8e051aa21c2c7294005965a20aa001c2630cba000c0024117987227e2002c4ff05e1000e131865d0882414c63380390bee0cac19082a9054e0cb416380032096045c06780d9044a13fc00282ef09f2061c2cb8595032214b42cd82d6830f29f4278400584c6197427f832b0bee1a7c35082c7022e036419682250006412c153831308821a8c34684db09f200143f38793030e15546eb8e791b92394a002c2a90d421a341688004822f1a3435182630cba1104240800305521a8426d82d109fe001614982a704be0252001c293054e000c6d8832104c619742208c670d3e1a3400287130e1e1d6c8d58bb2800b098c32e844118ce033c53f91408007098c32e8441058e0cb415383210656319c35085f70d3e1a3408b8ec3000602e42f7856d1136033c06c881505820b940dd8033044a057c6cf8c7f0009045e19683210d3e1a348a481170eb2444a163c26309e6197212fc25f18360384655425f97e6038465186631921074e5618a4507a62a120c3cd05171902560e98abd058e2a040c3893d012a2d0c109803913de1afc12f406b84260fe4035804084bf37442ce89c7148102562f98515170a074c12f82d1157a061c49e82c7150222bc59082130a522dc477b911b07ba0f7c520915f06ae190c0ce83c91702408415780951e8a3444073876b0c4514a629481d3157a061c49e8213164214545c2869d160214dc88d862321962902294cb83164214ec0e98abd030e24f41098515170a188c2ff85dc8a2b074c55e8187127a14a45c185150b76276440845298bda2d7c12f82c7150217cc5908069170212d43ac90170ef61b3c2fd86b50e66175228ac8110e2e074c55e8187127a084c2f682c71502097c26d853b0c4617ec3ac85691f9616bc2d985290b6e31dc41f83cd05761c3a12fc98f030e24f412f8b43007227bc35f88dd16e2074c55e82c7150214546e88a4107421a7c45f8b830aaa224228ac187127a263c12f8b43007227bc35f88dd16e22ce43768c0884bf074c55e898f04be0c5c5c18803007227bc6c3850d86ca0dac39a826f824e145432a425f902200e44c781d3157a061c49e84db0a1a361c5b886a30d3e14e20c3c2c7150209bc0e98abd030e2e0c4c7831704be2dc401c89ef1b0e15d4287c2af144909be0c38b830bee2c84137850f17021be4412450f8bee09bc590818717060b1c54088b50a1e004c28c87c68a1f12b4412426f84be2dc42fa870c84bf061c5c185f7164214ec12f826f0a1e0abc5c08809096a341c3e986ba84bf0b1c540826f04bd143e2fb8b21030e0b1c540826f17062e045d383c9079a27bc3a18357035e29045af9073096a2d2c412426f830e2e0c1638a8114e2263c0e98abd0bee255c59041878fd6061c137898f0d3a345c5b84187830e1ffa137c50f058e2a045e08643048641cc52041878d3e2dc4580850f058e2a042de84370072061c1378bc0830f361c0c346f9896a2022287cb810a1e2e142fa8b430bee17c45908d7516bd143e2fa8b430a1e2dc42fb85f1164220e45af450f84722e042fa8b430bee17c4590870d16be341c869855f0c2e3ae2230c4b513990b1e43981d3157a0b1c520803913de3d5c1eac24322f50b1e01c89ef0df20d141638b8306ce1afc287893c858f1ff459086f9127a21cc1688461170a074c55e88af075e1c5c1098ef7193a0f541eb91350bf60b1c31147fd8df224f401c87fd13dd1be62fb81d3157a21cc01c89ef1eae090c8b88461170a1be459081d3157a2e0c3ad853b110b1dec3bc85fb0d9e188c1f8871e8df321cc2308b85007227bc37d8f570486454437c914919b5) (ReplayFast.packedGroup 6 0x283409d85ed050a0dbc12a8ca900ea1aa411740e9815e00342b485ed050a17d42f9802b01d211c423b86a321ea0cbc14e8d7100ea0dbc15f822e81d30c4c2fa80e90a5e43d4195832f0e421482074c5bf001a03a20a1cbe10b6e03a603f84aa815f17cc2f680e90d5202ba074c03101d102be00680af21c60dbc05783b1001a283405790e3100a153423885bf0be6158c0a140af8b7e00ac057814302ce022c04790d702ba1f1c14d8ea682cf00342f685bf0be615a40b380e9105d059e03f800d0b7e17cc2388a0d100a153405781431f5e15a484a85ed005612ac5cf90c1060646d44fb8b4f0d46090c04a888f0511050e0068faf141a04ec2b49095050a17d42f9802b017a10546b88075100a0af4160836f06c2350c2388ce71d561bb403f82ad065a050c56d40af801a283409d8569212a17b414285f50b7e17cc0158171199e059c40282a1017a105403a82c106de0d84238854d015e16c476f85570dd9059e86b82991ae100362b482850bea16fc2f9802b087e00347d485ed0b2203a41188167047a2f1c24d8ed4847b16fc5f6423182be31dc0198a8b0f8e20d20b3c5690b7e1ca435485ed001a10fc2f98ed1105a422c23385b708ea2d3c15e87130d8903a632482c108cd00362248569050a17d42df85f3005603a40b383b5124a00342f68257046200b403a823d167a08bc71b8035207d08be15790c50eb20a2411785551a2108c61188074801b16fc0b385f50be603a421f8569050a2dbc5358a7d158231dc666800d1905059e21f8569050a059c65085f50bda17cc0b380e9089210942b48285005619143a987590eba0254896828882cf03a421f8569050a17d42df85f30b2201d4133815f0462059c5e38bec8463317416780c71031059e0af8d710ad20a142fa85f30b7e29ac0b3800d15960bc2074c43f089210942b482850bea16fc2f9802b048603a419f8a6b04ba29f45608c7705c633341188ccf02ce1cec27b875306b2126c4164359812a18547ac851d0e563fe417e433f805603a421f8569050a16fc19f82350066057c22a433f8bea16fc2f6833f02be04ec75991c7037620b40fd849d03250cfe01580e9087e0952144ca3d16b209fe5bf89c314f503a621f84490b7e17cc2b48029004e17b45b78835199e09fc2b480e884ff1d4c3ac84f9111a22a44518d0f117903a6074803906c1095e2e9814f111a1694461423b806629f48a642319b9e08c4019402b84ae00ac11d81d90ad20cfa11dd04903b2149c8b38480805707640b2802b0512095c05b87610ad208ec23880e880570a2412b80b70ec215a40b2835b06b208ec13f802b060a1c921adc5f30b8617d40b282570ec215a482e81491ae201d435f90c5090d0d6682481d904ae15a42088e2d067f19e41c8402b80561d1a13fc5f30512095c05b87610ad2116450691430bea112c0b48d71167a09fa133ca0d089635c4019414d84ce0532144c6a304c6095c2b488f1067d09fe32580e904cf007432242578742095c1ac8357016e17d42e190ad0e160a8c62e425f86ce097a12bc257051217cc1ab80b70bea27ac5e3904909e2294c13f425785120e6c12b85ed04cd0a26871815d8bea433205bc15d06b20d6c24b80b7011e00cc20c81d8816f0a242c880b707420a3c6db40b782ba1d0c365808d092e0d641ad803319ce11a414485f50bda4124748847d0d8a00e405b83830a961be435e44a1811e131a24bc149051317b40ec815d0e8617cc2db86c5016607640ae8743051217cc2db86c5003e128482e44678d8e1f24365445b8066042c20881d8816f1bc405b428982ba0d643a1858f176e0a2422cc43f14190a26085815d06b20d6c01987430bda41243b08569069e2a2c20886c50b1644fc2da816b1eb21bc43ec415d82ba450c0b285c31db619da0aed1430c92191c0ae8459029200cc6b88299051236f20a8c151092e119a22cd0d7090d05760ae802d004e00bc1b74169894e1d840b484558936415a0aec3a108aa05a40ae802f003600b4013876120ae116c293901c88ab00bc2e3845508b1153e307854f1e9118f631e8e908f6727447ab8a6c8f271d643bd90170e0a138a0a9c1ff02a51d964fe82339ba22922118c23304620f223a4c11f19951cee016801b1dd22b32391c1150f82046224ac03913f1119e0a88be9092a36e202cc05908cd1c3e29d888507e51c3658e8b5916ee397c5bf470b8be6156a37cd1c90be609e2376c6ad00fe171c25541f7843607da17ac2f50452425a1c2c10d07091ba62ff87728d670f6c37b83f506321aca2b5c24319b515362b5854c8cef190433b430587420c12298c53110a51afe2b888268cc30b6402045a5862625521cfc66106f905ce7eb82af1d51000e1cf81dd00061a840b985a48cc717b457245a586ae1a345878b0708df2b1404a44639a9a0252192cb0f160e11bc04a425995360c5c4b4417380061a843468c2b23560b9c31d8357064a096434f800f03ca2c3c54d89690e462242001c6a10d3e07940018b0f14c22c1c1a286d302e6243c6fb846315ca17cc2d241738d3e07940018b07161e1b4c38d85f70cd9000e331869f051a079454d830d139e18ec0f28263000619742fa866d02e5198e146890f15360c3477b446386222a6a1cfc1dd0d42287a0eecaf90d4e077454a910715f107760ee839f14320794231916515e5))) (q (q (ReplayFast.packedGroup 6 0x49c2fa8027001a00ac0a585ed0eca001403185ff146a01c66e889dc80c7018c50888f31452084c1b84063a2e637444d84053922e084c550404d8b8617d4013800d005615a482e85ed00c601342d8807101a50136006905d216a17d42f685690056014c03180f103723f7401380fb178e01c45fa85af0e7e0f2c02681db178e03240bd810309de147c36282a118b901c65e3842508fe16dc28d80951682367c41f807081f7003482e90b50ad200ac2fa80530bda018c07881b91fba1f5c01380fb02f605dc082841108ae2b2c07e41058b5e1cfc1e581db0206354c0838f6682071d7c38c84e081f741742f6800d216a15a401585f500a6018c07881b91fba1f5c0268be713d605d48f580fd0e1210442d78c190e7e0f2c0ed404d801a417485a85f50bda06e4013802b0ad228fc0cd804d0e1210442d7873f07961c647278da10c323942078c0d902c6034e2d88dd30b65018e0298063040a07fc0ca82a50325018e00680270bda152c6ec856920ba148c7ee90b500a617d40dc82250c2a3d6429380d319fa331439f86c507963174150806281a717b401386150a4e00ac7ac854b0bea0894006905d216a06e46ec85230bf63f743eb842500a603ec22b804d01fa066c14880f10e86034a078c6c5126603c419240fb884a105c362806302f603c450f8a9b22e62c3a078c48b0ebe02fc89c894280c728fc28a890f122e14dc735405380a6018c2fa828b024e156c006802b0b86052c078891d08223064002c005143d03c601585f500a6052c03181a90ab6170c0cc813b004e09e406480c50516013c0938089001a15a42f682950a9603c42d7811d030a00cc23e80950902106c25e841d0682004c12f40f18e7e16b41e58d5680c7009c01585f504f2031414581a902e2170c2f682950a96422c1e58d9f1681014e2fa855b0112009c006802b0ad2170c2f6810b0286204c7ee806300a603142a58033037210442d7873f01a70f2c3b181da80e344b438640278bea034c03889f7020a00ac0818125004e435c32086fd06f600cc3a485ed01e2407c2f985b681e3460c15e86fd203e25247e1828f211a2f4c271407181a6009c86b802b020604943ac85690bda04f407d8139090d009e015810301a608e487a8759007200342b4814d02ce17b409c8071169e0d8401380d3001a2d3c0c5811f01e23f0a09cc235027103ee2e181050056034c08181250eb200342b485f30e1204748d580fa82cf0534082802b01a6040c092800d0dfa455c80f864106f600cc2e185f3030e06d20a6c02b0206034c092813d0dfa455c1bd836e827b00ac00680d321ea040c092823900e22d3c0828759007215a42e185f3021604743918360820b0034015810301a608e487a85690072007400d83610209049601c859a8213034c87183fd0eb2405c8a487050646012c2018a511ecd040e2fa8102820b01c44eb4103887a034a07dc1250279034e87a80318bea034c5b780d30bda00c419685c30eb215a407d816318de138c25f80dc81f7170c3ac85690b6603c630983968063170c06980310bda03c43ac856901fa03ec08285b30c26040c27141058eb2058c0af80330206138c06e84790b5d040e15d80e881f71d642b485c301e2034c01880fd0206057c0198105082216bc07d82f10b2201ec1509010820b170c06985f301e217b406484d502060534006803f018a03ec3ac810b02e205bc0848551020a1ddc2d58a68829b00c407e815f00661d6422181670c79040e07880d3006203f42e185f30eb200342b485b50206104453e8acd08ae23c43e041038ad2170c3ac85b30bf616d406980310be6031c07880fb01ee003441782ed08fa0bc4157809510561de4367869f007e053415181090a5e2ef405f862281f7034c07b85c30ad22f1c4f58183020603ea0c1c75909c63e6c2d940fb81e2034c01880fb01fb007c60a836e81f71d643bc86cf0ef603f406285c301a600c42f985ed01ee2f1c26a800d17ce03c42b480e9055e2fe401f80fb006605340c184111daa05dc60c41838306042a0a6cb1d1a222c8a07bc7592072183c309861116de31bc19184e30446100a078c0d3006217cc0a691a5015a03dc20180890b86034c018814d0eb20034078822f005e1194566422f811200c40a68033159e110c60340f181a60224018814d001a03ec078414d8112007c029836e81f700bc409836e81e302242e180d3006217cc05680f701f64694006803f00721c2c3ac803301e2104423e810b0d5a049c39586cf029a06640b3c5ab0ef5054677b8934829b02541508075055e05340a88b770fea279a0a8c4330c561adc591414d829a44b405f414d82a22f8a078c5c30e1617cc2f680ad01f603dc006803f0eb215a42d7807309163b7c2c880bf20220a8403a82af0ef21b3c68880f08063170c3ac800d0ad200740188b2506ba333438440d38eb215a4069801d0be60472069c02b0b86034c87580890eb200e400685690e1617cc0b3810b105e0a2c0a68263097a1e9a0b3c0890b8617cc385875900723afc0298035090e08fa0a1c795021504f62e18569006604f45678ce881d3097429983cc815f19f44d3400d801a43d4351807f0d3203a42f985bf141a17b40578143012a059c2388ce7095618a43548b9f05e2090c329871116f5059e057800d0d4643d42f9802b0ad217d434c80e921ae) (ReplayFast.packedGroup 6 0x26ea1caccbf03b90e4634f81da86f70dec27e43858d3e07741258aec8707298400389bb121e0d146fb866286f717bc34f85ed15ae17c40ee8ae518f6243a130c26121ea2d22130c0390cd2098456189430d82084c55780390cd23dac2ce82c9938e2a12130c64d0d5602a401f41ad81f60b0c06d82ef04c20c0c196808b0359036e04480da835b06b40d5853880d317c403440f58c3e03d480240a18df60e140869149066a028443f8cda81eb14d407a402d805a100a111c73f206107a67ab8a8482a718ac3188b76805b26e4111821f196607a40a9873f07920f2c67a81b9005a3ea4164415396de1dec3bc8c6f02a50dc63f688e683d343d411181e900721e4c2cf885b11524374689435b94f6092c4d341e983d2405a1acc77b0a561de219fc3170e2e078439043258cc20daa18fc6e704a50b8e4fe88e713620b3e34789a6855b27ac5e388eb07950a962de8b3084af1a248b9851707b60d0c1f983f520e63b9c07781ed04ad03260648d2481e703cc284820483bf1d2c36a862b111e077c333429b8bfe45e214ad0f515510a2e3538aa884b7110c1cc42418502096c1204221846a01642618592818f08840638aa900721d644e882d105162d240498a6d068a3d5c863824b16761a8c34f8ae5169a14fc442428b818e2aa43ac803913a205fc5a682951462238414542958fc21d640bf8b4d018e2aa401c89d10f66092c145cb3b0d4641ec5724221924208845a480c7155224843ac817f135e2d32110c0c71552084c4d78b4d07f2405c78586cf012a3534169828a818f0a5411c829505a22d2400d8a6d0072274444c8395018a031c0868e75137208842a2401b8eb240e459a89b9012631bc30981b90d72006a14ac039169a274414a87b304962cec351901715ca0a66367910c852b00e45a689d120720b9c2fd901714621b3c4708067167614fc3518ae48523223c04a428b8d3e223c59d4157847a055a040c0810d650a1e04091cc850b020429842678102142a12fc0811e550976040904284af0204614425381020c7a127c0810f1108fe040878a802b020400a423d81021e12118c0810f5d08be04087aa844b0204410420581021ec20dac0810f1906a60408786834f020478c41898aa2114c336813f1cb1056e0c480b90ada147c0ad881e82e714ec5bc81430d9e090c0b9419b8ed2050a0cbd1890129040610f8100830715bc23a860d0b5d02a62de8c8680cb02a40328b690d560792032c0e9030601920c5cc9d1565060e34e87e315dd05d604b866e82db1a7c01f40a983063ea4054413d8a76019e311820700ce1c7a087c1fd0a79041e09e838907d102a6074816d15de060c0ba818b0352090c0838a77068a0d9c55981a904860814178810f015224ac0b0c1310be62cc2087c1a904862acc3518b59020e29dc09381b5055e081417882bd0492093c58b888122f640b41eb8a35021e069c495855b02622cc41d085bf0336065c5e3816114a1069e0408091113a07040d387cd0f0e14ec21684ea840b0c4c64e892b0bee255458b41b585d60bbc1898955193a2c5c054892a820f1a8c5ac8389012a152458b8409020e2cc20d4cf57036a0b0c53b418b81d205b4577818302ea06a40c541b59eae41cc53b88b31469062e0c58b59111e02547ab8a7720e60f1451a41a982da2d940ba8aef03162d640d482af172a02540da8b17191a009c59841b58bee1d5c49585f31662268c6388a77146a0a0c0a341a982da2bbc1218b650d320254368819599261c720c5c08116ca2274168864d0d1a02545ca82af031629dc89188b3146a0d0c8398dd1223a010c11482530222103c806418b8d1a02545b28b95055e1b441a28f5706ce090c0ca85f703162c5a0cac1271256268c59885bf10e1062e43c82ea830703a40ba816d03062bba0c2cdf71661060e3518b59130a092c447817b8d3202520bac16d007227720b6c6ab0f2103a60748b5b0d422db2074cb6d076e03a47d78b3281d32db43538b6d0d5603a401c89de81d32dac57884370cae090c125898702da03a458c913b09322d9a0b6cbf7125903a644f831320f1006e0dd81b9003603a20b3c09110a105361a28b61028714ec05e8425104a05b438d413d8756036e16188371e6e02841e6820301b504e61618d93059904961b5878f0081047e45b8d72823b448c06741078bea0faa082d0ef20a5040e2a38df681fb37dc39b8c7481e3180438f40cf8d1a0252066c9c511ce025c4a94087801e090c2a38364810b0edc7d74083a2be177c89a4081a1ea020442080cd204621da040d0f50be22284040884d0106021c6c29045112e009c4644081a1ea033c87a80cd10ee41a446082d121ea0204430808511422c7c43680930106021c28090451191021687a803910b2021458f886c810b43d40408d1510c1020687a80cf21ea020442690f5010e021407888bb1e8a229c2fb888b205203f2078d0f5163e21b41a18a710be2229c45080f111920e241d7874f221e157c2fa889680d317dc0344081819a43d443b8081010a238481e88a701fb1a7c46040fb85860f32066c0cd220e228407d88c90106021c12285d881f7033488388a101e3020c0439044819b441c06685f11081033606680cf80722162066c9ed0bda225a064c83112a9023e046808f019a033c7fa4063800626ea026d1ab04da0a1c0194005809a)) (q (ReplayFast.packedGroup 6 0x1db43b782ff03f2000c20390d113d21c7403086251e4203ca128c1d70192197c08287810072076c3a5866904d20bdc3b742058aa239ca0edc1d7040a28843a781db01922c243188039137a01142fa8ae70abe17c403241db84a2076c0ee425183ae094401c89bc84a3075c0648b0900c61a6c0f2865f0f0202e41028a21122218c41a186b71bee0abc57391230be612b456c8551076e14ec680420583ae0de401c89bd0006076e0eb80c9161205b403186a70f720792064c16d0192190c0ed81d7019200e44de80b703ba298c1a2912d040a17dc2fa83a6840b00e44de8063122237dc2e68ae68193076c0eb8a2103b6075c01c89bd0686032454e874f016e07740b6888f225a443c6e882430afa45ec5738a630bea17cc1f540c9816e076c0eb820509da018c1da85bb0d4e0ecc06481e4840b001c4de8063076a16ec2fb85ef0be6244403287a515cd076e0ed81dfa20e018a0edc10503ca1b543a5876f03b604140f286d50e9605b40eb865f00c6077c18d876d0bf617fc015820507b229642b785c911b508165258a93052a268c2f888fe83bf219c8188f3706160d042ba41db820a079436a874b02da00e44d491650ede266432182f682db02dc0ee81d704a205b47c9896a82db077412c884704a2076c03181110d4e07940b686d50e3a30c4335831903be0f7c790820482231d2c31580450d1237441ed8e2907ea1bdc08886e70dca094a12cc1dd1f2609460ed803903ae26f44a680630d4e24e40f241db80c6441c0ed41f18daa1d2c3b7871b0eda07e4203871d060209720edc95d016e077401c8f931351075e3c8806282db18ac36a874b0cca144c8bc411d8c5a1372083c69700c504163538062816f1a84031c4fd02da02dc54d81e500c600fc5878107020a020450f864314c20c344404081a2ca0202082c16d03ca04140eb8063007e2c3c0ee8b0703e22822083c16d016e079403181dd12d20964125810680c7041456b816d03ca018c487811d14c23d5c121866d029a17c45838ad702da079457781f11a0e448c09cc4250f52025208ec16d03ca018c4878139020a29c408e41d780c617c44874139816e2a6c0b681e512d2041419f411d960e018c48785f103e20472083cf5705b6143c53041058ea2018e0318345077202dc54d816d03ca37dc5728ef7135e2814015896880c705b40f28a61020a287c08389690c8622cc58382af00c62e5404a406382da07940e08a6100c600fc0828a1f020e25a48af875b1166190c5838139057e0abc1ab888311be0a0457281310fe904e636786d10efe025431c859680c7298403181dd161e041c4b48105143e0d5c0b681e50c860f2434a8b0680c704141b1864d00c5041e05b8a9b02da26bc0f2410582da02dc0f28a9b020a26bc4b44105816e2a6c082803f13562c3a082c343016e2a6c0b681e504260d9412183f9001e0c4c583868d04a20baa05bc007137604e448781db016e25a400389bb020e29841ca85ed03ae18ec0838a61000e26ec0828139121e02dc4b48ad7012e075c028810714c22bbc0d0816d076231b40dd90bb0cda329a0ebc0b712d204e4487816d03ca17cc56b80970bda07c4812410782da079405b8969000e26ec09c890f03ae07741738a1f0be62b5c4c4819b020d075e00389bb016e345c4b441078bda07c205bc007137605b40f2888303ae2c1c05b8b0f007e041c5308285029a2b5a142c1d7160e220c0b680b7161e041c5308007137604e448785f313462b9205bc139121e001c4dd80b703b72b9409881db1ed629820edc00713760b9c6e88a1e816f075c5838139000e26ec05b8a1f03b629846e8812720e6090c085818d09fe0faa0edc1d7160e02dc50f81390772270c1c18aee83af04e4487816d03ca001c4dd81d714c2268c57281db161e1b4c8c5802b143d076e00389bb0272243c0eb8a611346042457241d782da07940eb8b0f04ce00fa0ebc139121e001c4dd816d03ca0b9c50f86b118e217fc5898ae4827317dc09c81d7160d04e614281dd03b6298400389bb11060b9c50f813911c225a209cc2c30842363c121813905210a160b681e5000e26ec1428333160d0a162fb81d78be22b5c35781db14c205b40f28aef03e22c6c58785f503ae157c57241db82da079400389bb03b625a41428355160e0dee17980ce86ab001c4dd81db050a05b40f28333851a287c0cd87dc850b0e544b441db800e26ec0b681e51eae076c1218b070bee320c56b866d0122050c27585f5027d076e1dc816d03ca17dc13381db073617d40c442678d1a169c128c251012905b61aa89c106aa2a6c199835706f62bbc43e8385121e084c0b6869f007e2c3c2ff9031160e457c77b8623033a0f7c694904507f212d4133416d82da25a454d8385121e0dec5778355007226ec1bc887d161e17fc031821304963bdc311836b06ca0f7c1ee812f02521cd4398834707f219543b6828504cd0e161bd8aef06aa00e44dd833306ae0e144b480930a022c3c34f85ff03ba092c1b28737145d0e161aa83330c860dec577869f007e2c3c2ff83850bee07c21c2c35506f62bbc802839886ab43ec50f869f007e2c3c54d83db0e9a0dec4918aee86670e4434f838512d20dec01f8b0f0756243c1cb833306a90eae5308aef0aee0e660158ae4872f00fc1868a9b14c200e44dd8385110225a21c2c039070a) (q (ReplayFast.packedGroup 6 0x2d640cac4331b95062e0c58a35007241cc4ee418b807227747ab8a7703162d940748b5902222c5c02f87b702d9062e3218185807227740888b1701d22d644c2824b06ca0dac39a81270caa1094219843900062834598410793c21952074c0e902222c5c0838b650c761a8c406869f000610941bb8b68820f041c074868d012a098c36881799a9a0abc0ca416d8bea2cc2074c03913ba26140748a770d3e2da40888b1706f605345b240e981d2188402f8093130a1a7c5b48ab3022205cc58b40e98d3e2da4074811102da2c5a092c6cf0daa065a088c5f700bd042621b80b681fb365c00140e1886e000a038c9c703950196088825680bf017c35380e080bf017c55980e10d3e00e44ee892b00be038438b8b5903163bdc17c8065166204c463d812480cb00e4495805f00e22d645b28ef703160be4189862d01fa29dc4ee80e100ca2614125826f0649019601c892b00be3bdc4ee862d0426227416880ff055e1adc7a2806501d227541ef876b22be188c0ce8bef204204bc07340658ece3c2c03285f3012a2ef458b407196b203f453b80710212261402f81478be60012084c0fd14ee01c401c89dd04961432038c03913ba24ac598807111ba2612038c92b00722774321807081fb00e44ee8f57125603f45ac824b130a0c440748065004e2cc415286d881fb1a7c070c14701fa017c559805f01c200e407e8a4f120226b41a28df7010a0a5207ec0e101fa43d410981091a0629da084c21301d2019429f8a7721b604143ad8a34820b084c282872081c343d407040ff87920f341a0819d0a5a0d92070c10500be00e407e80e1146a2acc4ee8b6901fe0d0c1098985223637dc07480311661041607e80e116d2017c5598105135628d2082c06501d204145ac853f0e420c4c18b89850712016c43a8094820b084c1558c05130903f687a892a81c30384495875502121a0a070c05f01c2076c55940e183ba041407080fd01d2017c1ab821302f206148188ef707be0f741e583c9033a0abc0ed889d16ca1b4c35b81cb03161cb431a8637025e04a418c86db04bd06164c2864d030905e60748179130a25f43aa83a30ce620cc4bf82730e96124a0bcc0e906ae190c0ef83cb079231dc1578d1d16ca1d540bc41df96b22d54134867316a5077601c89dd03b71d541ab83cb18ee05e61d1838c81fb017c01c80fd135e26b207ec05f01fe345c4d780fc81ff26bc55940e18072276c07089831472345c5ab40e196d20384355800281c32da41d185c516d20e8c24182d100be2ac449482130eaa0414074835716ba190c5b180b90dbe36ac4f58bc701fe0ab40bc8a511ce601ec655853701c2306a082c105028f43d45b44105828e04120c2c6a112f9051e3b380650a7e051c0c28213125633ac46941858ece019429f8c050c4620744c241478ece019429f875b22be190c0a386d718ee042410986270c4616ec2fd89a504f616c2084c3a31255041602f90f5156503f63508aac80bf441c07e805f00722774495810514ee0d140158184820b0b9c02f40fd80be03f44e08b6881fb03f4074806500be0a648a840fd930a00e44ee805f01fa2d641468b650d1a0254179826914ed03f6125888f1eae02545dd8a7680bf00e488389dd146a017c5ac81dd01fa000c00681da81fb0414883805f16b2042407481df01fa0414883805f16b2076c24c85f3162d077e883805f16b200e44ee8d1713090426883805f16b228d401c89dd021207764708984821304240edd1070072076c4ee407198e228d202fc6a300060ec488381050d1a025402f861b093e03a202fd10703ba2c5c001805f089a28d43468095020a29dc64780e90eb20a9421a405fa20e1a3404a83b1020a441c038853f0c3603a424f871b0d9e1b445b280bd00be3f5a0eed10700e226144958105012e07743b38065204a12b43469111012a1b3c368904b16c90776074816d8d46000c1d480ce82c31a8c0014071a20e058401c89dd125601c40988b3107621b320b0d107125600e44ee816100e3441c51a803900e104168838b69020a441c0b681db925628d46388b3082db05b48838b59220e1a4c2f98b17220e075e04a8181977a02da0b6d107020f1a7c5b441058072441c4ee40fd91622d92079c091207903262488002816f1aa400140638afe3daa030c1811691013e2e3843a8007000c03185cd00c100fe1ec85ff0baa248c37484ad0e621b3c1df901f0a51000e08380b703ba03240308039000626dc56f8aeb007e345c4b3403f807e000c5818039136e013c52e8577121601b42d08a9680db0f64440404f80c60e9401f8003160621ec0ee875500da0d5c54b80f30b76059423d8cbd0d7e0a4c147829706520bc40278e4681e7157c001891f15a2000c83682130bee242a064c1d700c2000c06480f3020e2c0c54b82131a061f8452e40f3819200e403183b50b76000c34b89b701fa2b7a064c003020e17c44854061820e000c50d81df152e075c581803904ae26da001c16d0006461403140038192075c32f810503ca1e0403082af1a9a000c0ed80c9143a459454c406182da075c064865f0f02079403186a103ba223c64c871c8007076c064810503ca09440308a991b36297c1ab81d70192197c3c080630eaa0de40ed874b0746000c20f838a80c309440eb80c90cbe04143c081e506f2076c3a586310d6e) (ReplayFast.packedGroup 6 0xa341cd8339064e1d8441585550172056c1cd8293053a0554005415b8cda08120aac293054e36dc195825506560ce40aa884504b2196415482a70d1a11140018441064e0cdc0fb84c1047e36bc3c982cb02b6304a11fc32b00060ce419b8313047e304c8ac90171a4508fe2978ec904fa3f2c11f4155865609642fb82a9054e11042278a6b0bde055212cc5bb04ab1a3434f844d084a096412a8b4c84b302542228003089a109412a8979018e186c5a84255a1a605b211fc5550e3625b210dc60f00bd07961ab874683231d1c40a80131c5e004c16185e88317205c02f418387de00120a8c237074236da08dc47304a9044e2f6805e82030c547db40f38f7608fa076c305023502a6054800281d73b6c2d140db8862000a05fc66912a6269c1bd89f8815702fc51e80ab01b603b413f805f126a03ac2f68003027a09cc59d40bf81b629ec09e834501e602fc55c839d01d602ac080826504361002080c0ab16fe238c02f800301b629ec05f8ab9167630042bb8f09126a35245bd40f38be224d42f6826a81d703ac0b287610b8e036c53d80bf157222a41a9829f090a3b6c15c8935040e086c09380dd1e02060c02f40eb8156036c51e827f00be03ac04a86a901b629ec0558b7f191e2dea075c0db14f602ac5bf8a3d07c603aa076c0db01560402075c56f0b8e41f439440db81b602ac01c819081b700e407580db015617dc0c540db81562dfc471805f01d617d459d855f017e2ae44f382e7147a1d3406d40eb817e2ae405580ed04de17e206dc34300be02ac5bf85d50eda1ce425688c6817f04f4075893501b62cec09880f3131a0fbc05f82ac81b702ac0a880ed01b503ce06d80ab02a203ac49a83ef16fe238c05f9173147a00ac59d8071826201c2075c0db015609ec5bf40db94f602ac1f78b7f01b602fc68140db815629ec1f78b7f0532044a055c0ab0bea0a2405f893501560a9458e8ab90072279c06d80f3004e17b44c680eb055a1fcc4fd40f38b76172c553800281b703cc14481e481570a2401c89e7167602ac49a80bf026216747b5819d14f6457c4bb40ab857e2dec59d82a5163a0a242f8805f015629ec06d8b771236096400140ab85120a9458e82bf167600e44f38ab916f602ac29d875902eb221444040ab854a05d449a827501550afe59d82bf126a17c402f855f0eb20a9458e823916ee03ac48d8eb9000617ec34887770d9e23e215fcb3b0072279c09882891572084c0e082a50b3a3dac0ce8a7b0bf2183c27d802521c905d601c89e7054a2c741448ab902ea2632152c5ef0bee00e44f389350be62cec09882a50fc2244a156c33100810a9602f82890072279c53d85f7126a02fc3df85f316750a26454846c832317c449a89e702a22ae42f68b3b02620b9c489415196fe06440a883db0fc228f20a8c5f102a109ae6fb8b3a832329ec5bf85f10d1e24d2055c0ab14f5062e5bb8b7f163a17c402f80eb05fa21742fa809516761a440a0c91b0005044e55c898d0772283c1f9803913ce386c7ab40ab834a02aa080c5f1051102ae4c68ab902022e8405589e716fe0d147ab811302820fca080cab9147a00e44f3806f80de3d5a055c767131a0ee45d089e7068a3d5c0808ab90156062c1f941019742279c1d08f6b024e0ee410f8101009209aa080cd49043e17d4080818900fe064214cc27b14f60a9414c8ba11102279a13dc2ad04f60a644c68771213e176c53942ad854a09ec14c86430bee2ddc58e87710e5e3ae40c242a5947a1d3414c892303090a662fa83ef0ece02ac1ed8a3d06ae0f2c0ce8d1500be09ec77d8b3a852f17fc695428f8a32004a089c98d163a2ae41e98a3d0eb60ee43bc86cf02260a145bd411382fe3c2c5bb811308c50a1618b870e85031fa40b6427b8be2238a13ac0db012503b65bf88e301da000c13a874d14e62ed451e42758eda1aa45bd86d502f503b62f98b1d0a6e17d45bf8275147a1d3447182810c46025405f875d21f60bf42fa89350b8615a445482850c8227dc1ae85f3163a14dc13d847d01da26840b1854b0c2a0b34265898d0c5e3a42142cb7f11c602542f98281963a14dc2fa862322ee02fc87d8b7a84f722a42f98b1d0bea24d41d6836f0c5e263213ac26509524122139cc010bde1eb47aa426f8072279c1738a3d0bee24d42f98c71167504f601c89e681b706b44c6875901b640e411c87790bee17ec5bd86cf027a2c7206dc0db01e708e45bd40db80722ae44f380db22be28f46e88127180a0f3410382af01e6078a06dcab90072279c3ac819d04de2c7429d827314f6036c161827481b700e44f388b3147a41cc12180db04eb2634442909e81b7036c0c642738a7622147c7426f8bee079655c8935135e26344dc89350072279c0138b3b0262017c0f286431225096612c8ab90072279c26d85f3167617dc49a80bf1bee04c460483f9068e09d40204259963a14ec02e817a8483331c1ab824111bd094e65a829484a300e44fe407380e612ac00141e5926a02fc7808a7a83bf19a44f38e0d1e8907763a0838e83b73db40c5c2d3043906162f8805e82db17bc02f41118886114453f40e98da619a202fd0f50316044458b80e916b2017c0c2843902d906160c2800301d22d640cbd12d02f506160c280e916b22da40888b17086644e424c8b64830b090c0c2832f05e202440888b1701d2))))) (q (q (q (ReplayFast.packedGroup 6 0x40e411c87590162098404180d71aba1032086cd11015502c611c869f0106035c10181b906be1a4c27b40838d5245440ef86930eb6452428082610d3e020c0868481083a15c40f281b721ca017c00186cf0d4e025403380ab02a6074c2f980b081074544130869f04ca17cc34991490a021d6c0ef8083031e457c00186cf0d4e025403380ab02a602c689d80b10d6d074e03380ab1a1e074a132c1df010607642fc40838eb6020c2a741df937212b4086850104c21a7c3ad803919c21b742f9834106ae1a9c03380ab03be1784340836684c308e43ac869f0d4e0956197806701561de43678f4683a700e44b88a67197e27120c7c1b91d62048419e40d78d4e035c11c806681af09cc01c80d712a6269c4ce834b0d5e383434980950c621a7c05587590d520984001860f031e2ef44e2418f8072269c2fb88e7015e43c206bc0b704e6063c06b869f01561a4c04a85f3177a25c206bc0d7031f1a7c0558cbf03a5035e13980d70d3e02ac4bc86a91a92000c2d186d911b1035e139826b0d3e02ac132834501ae34344ac40d784d6099401c82730d26025438b80d7094a257c3a7834504aa3d5c8b190db042a08341bf8ead031e15043fb40d78c620acc3ac80d684cb00e4139826484d709cc01c89a712b609ac1024273816e1a7c0558fa90d26025431880272276194c5188a6d07aa0a2a137c3450686281a135c8e1140d074e0e98a0684cb26744d3895322ea26c2130c77704b31b3c35b425592a6093e6e88958847f27141258970845b067440b42278a6e000a108c36513f9082e1af85c080a702ac02987b703d1081634f80aa83d30a5477b892080a7014c1fa8aa0830702ac09f913882933744518410f8ad2170c4d04077876201da061c5f30d3e060a03ec0651451019e03385ed021d019e0a4810f00fa2b0c0338b8b196e45cc061414980fa2b0c4c88149170e08144a181e9015616e424741e98d4607a4591899100fa2b0c0a48b87062e03f2102c99100fa2b0c0a48b87062e0fcc03e8ac300ce2e2c1ec8093150907a62f9810e8293264401c81e90cd1043e01c86690292264403e810f12862b0c11f82430d8201aa0a4cb4900fa043c5618943007219a446e82050155043e0c28b490422019c03e8ac31716043c4c881491742024c3348a8507b23d5c70d83f282932d240338b8b0b9e32dc77d819d0abe250c105867f0cd2203c542410f8422019c5c585cf196e157c16881491286043c16485d6829308440338b8b0b9e32dc03e8ac3174219a477d819d02920f648af8a84829301f45618067171632dc2fb83f5187e2c8c10381270292078c30e857f172d08460338b8b00fa2b0c4e98a44841701f456189430d82080610982ac83d31a7c0e1cd17015501161ed874d008a095c1a1839f0edd04a60b080aa821f06840338b8b00fa2b0c1ec88b90f36182430383c3078208b41f987cb1a05030e0158a4480fb030c2d0807c818700e43348943021e019c061807d02522e2c3a6805f0bfe1db436781e90d82070c311852f0be622b45918fd5170d04a601c8669021e0d0c094836683d300e43348dd1021d04a601c86691286019c061807d025204bc5c5810f00be0b4445c8cb703d21d340e68923208a188c1f383e501cd07a61a1806717161d3402f88b9196e082c10889230eda0f9483985d7208a1594288825f049e089c1c0410f840201f2061c5ed169209540f480ab00fa043c06142558bda17c4121848f047f2d246048942840307f452241e98be217bc03e832b03fa2f5413185a70d1a080203ec0390cd2264411f80ab049601f40f4423f8d3e019c5c58b870d1a025430d81608293019c5c5805f196e0c2203ec2e7091e024c4a1807d155e2d2203eca450686024c4a18991117a43ec5c3807d024e04ec0a483690486092c05585f3159e2c8c5c9865c80fb042c2f98425171e2c8a033c067158622f4236404b8762012a033c0390cd201f411f8357079606740338943042609542ce8b4884ab08fc0158255170e019c4a189af13210956033807d047e1d6c89a84a91e160d5c1e5869f0bca020c26981b8847f00e433480671286291411f8c71169108fe5228031007219a44c881d3047e26420e9c3431a1a02aa03eca85007219a4033894303a601f411f8031132108fe0338943040b26bc34f8b8680fb00e43348a85068a02ac03e8d0d1321074e4d18b4880fb02ac1f7806700620982033c0390cd222f40338a85068a01f40e9825501563434050899083a701f40d2806703a61a7c0d28ac3007219a40338a85068a02ac686820480fb01f44c881a5158600e43348067150a0d1411f836503a6092c12a80aa80fb069456180390cd2019c45e823f0062074c5a48255015603b4061406780fa1d642fb8b23170e14ec12c8ac30ef61de42fd86cf00cd096603e80390cd217c402f809304b217d45a4855f0eb217dc5918b870a7622e43f08885148a374483983f50e1e04b40998243041a0854189831505e21a340488095204a240c31984b280fb17dc59185f100be024c45e869f0bea02ac5a487590872157c6ae858117fa4524086807c84b302ac02f80390cd21f8452285f51692157c061890d02f5095634f83a10eb645441ac8350847f2a145c3909f040b22044c840c38186000a0adc99513221b4c4cb4155a30e168a074c9fd01d227e2005c6a30d1a) (ReplayFast.packedGroup 6 0x12b425a8669237e1b2a126c4e709d2212c113424791ce084c11c8953048e340c4fe42478772084c034801513f227141fb831703620ef446a423b8bf604aa11cc2390476271401f806913f21d6410d8774847700fc11c802703f108e601889a7007e239c2f9816d0c0a2742001c429000508b629f8002840716f400141f98b9e17e20efc5cf0c2906ee2e781ba837b173c0de405f8bd6017a0dcc4c900bd06ce266805e835f06cc02f418f899e017a0c0c5e300bd05860d7805e829f15bc02f41298d42099a02bc01d00ad0476034882a81833fc416640538c762a1a018c11d0bde04742fb803f00be00c44e8812918c6157c03489f900a6019c1dc82d110aa239c07b89b1042603042eb85d50c4606740cf84b90a86457c4ce817b172a44741fc834d0569030601f811d00be01a44fc80530062274409480f711ce26c41098c630b761d64033885b0bf6185c0a781610ba2073404880c108ee05ae02e8094818320b42d7815f02c631dc3a28571079e08ec15d8447018105866c29123033a02543458477134202ac3a289311e89053e03384ad224605ea094c03f0eb204a447380f7084e26c2094c5f7023b00fc08e8757206a00fc03489f9138a014c0338129015644440018f1f007e047403489f9138a014c03384b500be1ef47d489b113b217c4473412b84263f5208ec03f00d227e44e2805300ce04a408e80aa8253033c4e2803f00d227e4029806700622744131853b03be017c5ca82af0be20bbc4738091025100c601f803100a700fc09580530d9e05164e2806914ea27e2095c03f015f0e2404a85530a9221d40554053807e0e2404a822305861fe445586c901561d0c32383cf0bba12343bb403f825627e405786cf007e3cdc029403f93fa3ea44d889a7007e017c1ec85f11dee239a01fc3d912461cbc01f40af815e017c7d489b113fa1ba41ed83d91a5226744e389a6815f02bc03381451f5226c40b089fc828b04ac4fc89fd0e5e1d344ce86a90bde00ac00189c5028a2742057c12b13f23ea44d880af015627f43578053134e0f6478f876f095a053a095c0af01561c5c095806701d222520a7c7730e6217ec11683c0825702bc0a780ab0256000c24c85ef138904ae34c89fd015e02ac1688855012a1d2c31586d513d2199c8bc8f0f02561c720b0c1810edd053e02f89fd10b6053c2ff806722f202540dc86cf0dd21db40c0872f0e9a26c40c7899d02c205ac33a41b993fa407c7bc84ad134e334c4e189d1005626720b0c6ff064628dc380412b860207e40c0825c815f02bc4e281b913a204ac47386ef02c104ae2f8812a837317b4095c69f025500fe01f81b78e960252095c9f913fa06dc02f40af8d3e27f44fc81b702d9005611c816d13f2005400185f30eb2080a00ac09502fe17cc4e8855f134e06e442d888f225a0934123842f002a15fc3f488e701da117c4ce40158be627442af89a70b9e1abc26d885521aa17dc47380af0cfe04ac6c285fd1a96005211cc69900061d5c4fc85f30407318c21a41c5934e17bc02f8577038906e64fc806703721b3c36880e919de02520dcc2d11c1a019c4fc810d1a2202ac2f98d4d012a0c7434585fb0006318c784410d9c1a019c0dc80671c1a1a3408641d78a7627120dcc6af01d2118a0cac069132e13d44e0895e831f239c2ff814f0cfe019c4d3818f032a26c20dbc203133a075c0dc802b036e27420ebc5f7138a075c2fa89d084071d34101814f00ce29c440589a6840706e44e189a6836f157c0db85f7138a077e48d816083af246c00185ff22f2074e3458094836f269c2ff867f11cd053e0db89d10bfe157c58d89c5029e269c33f81c58bee239a0a7c1b7029d06e60c789b1032a019c43181fd133906de58d85f3138906562ff82c305ce0494343899c831f17fc4738213031e17cc7ea89c4831f053c03382c3024a0604374414f93a217fc3698efb0eda06743a6915f1339014e03380691f521a7c4fe89b1015618b40c788e700a60abc68884f3012a053c02f90f7138a17cc109906d0d22318a0a7cfa9031e1a7c0558067136217bc0a780c3191a2742029c0691f52239c4d889fd079a0f240ce8357133a1d341ed819500be17b42f7805304862e44810419580d2248c4fe418f8be2017c0348fa9136227f40c789d31339063e2f8805f00d23ea44d880c313a227f46a2915e83030f6434489a70c86267208ec0950da2047207fc13106c6474410983f9062603fc15782c300ce2e5404a868d015634746888b510eb21362094c6ef10a204a20bfc6a30155053e48b85ed162a00e44e2813102fe28a40c0814f1541060648b85ed162a00e40bf82e7145105fe63889c4829f245c09ec8e922bd035e0939136816f109422e8002816301b447d40a196a228c41f18a6c80d31a9c0344083821244b2034c0830bee01a434f80ab00721a4c04a80a1138a3e4c4b840a18d3e02ac34981d680d301a406b875b02fe00e404180690d3e053c05080d680d3020c3ac80b10d3e01a412a40b1810617d42fb8693012a00e4058869f015602dc20488d113a102de0db89c481630714041c0b10bde020c0c7813d030202da09ec6a70d3e04f20c7c0390d4e27120c0c039010602c42f78261032a1a9c06640838d3e098404180b10bde1a9c055818f030206de4b888e11451063e34986a70129054e21980028163)) (q (ReplayFast.packedGroup 6 0xe42fb81a50156466c21c80eb154107be4fe824b0421075e0eb89f88093092c02441d38daa025205dc9c5047e0d9202ac9390129008e01c89b0801301f400480230bee25c411380550d22025202ac07d004617dc4b885f512f21a7c20480aa8047002403e85f70175002603e8d3f00fa00b44cb8185004602ac3c1807d0d3e26542fa8008804701f40c285f512f2008c21c90d3043e0154698899480ab17d403e8008804701f4016899712be06142ff802322e62562011c07d0bee008c36781ab00fa17dc2fa80f912be1a7c05580eb0091008e03e85f70bea03e44b880230176089c34f86910156102404a402386ae17dc0c285f501f2157c03e802d132e257c049884f224a12b4364904b0d8a0b1405581d30c8e03ac02a802312a5074e03e80ab132e074c4ac80650072254a0e9c07d132e26544f48277012903ae03e8579005a06142af81d3132e25c44678065123e049c075895883a71f842fb81d283c718a4396837283a7092c8398a290872041a07cc0f903a602520d6d09f12f103e607c8b4d005a2d443a581ac81f301f44bc803913a200b45a881850d3e02ac2ff80f9165634320e9c07d012619040168b51030a17fc03e809303a612b436286cf0eda34a43a6819d22be28c20e9c02d030a2d442ff85d50aba1cbc491824d146206941ed8294835b06140168b510bfe45da0bcc20710450566076820281f301f44bc8d0d011b0d041e54049830a17dc01c802d13fa17fc02489f9138a442c01c804913f2274401689fd00a7080c14d817a809300b45b7869f015600e44fe89d1030a17fc2af85f7138a352401c89d11362247c101917301da267201bc76f171900b60c2807d0bea03ec0bc8159012606b425681ef0e861b1436586cf055e00b40e9807d0bea024c0d684ad03de1d0c365802d0d8a05640bc83c700a60234382870306821a8c2fb814501f601a40e085510cda086407c80490c4e187c2e88d7b17ae360c01b83f10b060a520a2c203018e168a07cc0390eb2078c093877b0bf6187c1b38c6280a701a436582af0d8a1c1436780fb062603e476285f703c6051409380530d46109433685850e3e2d32016c07d012612b43a186c50e061d640ac877b005a184c24441ef83de0f2a0b0c95902c2291a0f7c07d0bea03ec3ac819d1985074e2fb8144835b17d403e80fb048a17520d5c99501761c6a0a2c09500d200e40558145121a25641728a471d5228420bcc07d0bea00e404980690d1a141c2fb817881f7157c07d4179815612b434c866d027e098432b4161942205cc514415980fa457c0b0819d0bea44d42fd8efb01f7031c4bc40f3896a3c7c07982930b322d341fa861921a503ce3688825012a1a640a9407d80fa405c07980ab01f618b40ac82af04b1056607980ab01f618b403e83cd079206740b0873f02b2447c3bd87790bf61b3c71181d282b301f403483c90e7e0f340b081ab16de03cc05580fb06420cb4271877f0e0e02542fb828b0f722c9a07dc07d035a019a052cb510ce22ce203ec18502b203ec2fb8159014a03cc05580671f52203c8af803102f212d403e8aa082f318b44c9415982f2067404580a5208a0564256828f00cd05e62fa819d014a17dc2ff817883a717d40bccefb1629056625a9044814b03cc05581790bee2ca4052815900ce18b40c284b51326067403385f503a502960c285f7171a02940338b29096a03cc0558b2903de20920e9ccdf16a105e60e98184814b0b0c0528f3920623cdc1e683410de61bd40d5856b042102962fb8b2911962e340bc80a483df17d433840a58586082c38d89550d9e0c4c05289e283a7074c2fb8b2883a703cc05584db1f52001404a862b16a2157c01c803112061f8452440f394e217dc34f806701e606142fa81ef171a2ca45a884b5104a036c89181d283df019c34680950aaa18c472f81ef16521d2c58a855f126e1ce20bcc53b171903ce0c28179226a29c401c869f00ce00c40c281790bee070434680950c620a2425d84b5164e221c51486d1068641cc88e8dd10d6e08a42af8567008603ca144c68d012a17dc1449123164d0a263468289012909962a8866d04ca39aa0bcc5f5019e1a7c2fd8a7100ce05e425a91230527424c5a6417994e2019c34f85f7164e1b440bc428b89c60a2688091c482f317dc34f8b270d1a098c0bc809484ff25c46f489c484fb12d403341d181561a4c0e8412b82561db213ac27512b509ee137836684eb025c53342739ba223ca135cdd1148d099e4fe81311295099673885d11b010986272823e80ef01dc002425d86260cbc195852084ab271468b8970849b1d840f2410d81d20432123c68b015504ae4fe89f90d9e03a436a80950372407a064c0c90256091c24a806913fa05b465a85f313a1091e4738239135e254a095c8e70472254c46a89c4819304ac0b6823912a6239c10980c9180a27e2064c8e7042601a44fe906d1d9e1a7c3548693015603240e8d12d012904ae11c895311ce084c0ce8247134e271406681d104aa04ac157903d092a01a44fe824d1d9d095611c895311ce044c0a7805f095a26242738117049b1aa4113412b91ce084c11c80cd03a2049c4e28953049a27440958cd3131227f403481168257239c1098239019a074409389c5096a1744334812b1936045c631806918fa3b6c4fe899d07b62932126c19d049a) (q (ReplayFast.packedGroup 6 0x1cc09d85f302261314042800d0aa219b4005915b06c211e467484d70172155407581ab19720b54722402f801615a43ae877d023208d41b68360805700342c68baf0b22301a014c5910b1a00345d7865d00520a847b14029810a00342c68baf0d3e17cc2fa81130b2219742a8866d0ad21a3415082a3033201cc10389eb178e131431185fb0b66422c3ac84d718950036354800c8033065c055400d8d321a8c01c802b0bea021400680ab012a006409385f3001600a4447827f21ba0b94017846d012500be46b8018805300a4055402b810a00340558019024e17cc005801d005335944fc8927148d007604a80ab04fe29d436a89971f2627f200cc0850b7e06fc82e80ab084a065a007c1ff03bd002e01486a1001e00a41cd800b07fd003e014800f003a006400f845106dd003e015813b001d00ae3b085690b8600bc0148165175e07940ec85f30bea00ac0859143030e044447e8843070e433463c400f8b861d842b4802f005205945d781e5005617cc01c8127006601a45a7834106ce003c05f40338b8600bc0148165175e15a43b087470682049c0f285f5007200cc1a7865d04860dac171403386ce216a017c6a3005300e42e68305005600a43b08569005e07d402c836e805f17d40898033011a0d5c824802f22623dda017c029005e0dbc0b48812811b044c2fa87610ad2471c0de901b0376418c2d9802f024203642df839305061202019c5f3005617d401991192296042a019c5f3005617d40558033011a239c08388d8811b00ac08985f30156049411f811d12a6023409385c3127d0476125809702e6049c08e84eb026e089a019c5f30bea02ac01481610066239c083c9170496041a019c113005217cc01581610156049411f824b012e05cc093811d0ae600cc2758459044d05ce0e781a122be269a0b0c02b12a60584046cf6b06ce02344ad4161824e15cc22d41258be600ac2fa81250225041e1b58107024e0472092c12522be09d41d08c8a824b06846348f57019900a62f981130bea00ac04580290032022466382710b9a213c437888d21ba215c42140fd81fa025208ec425141a054a07cc569171a2b1c14b859507b62a245238357049a00ac4ca80f901562e342ff85d70e6e343424a40f98c5217cc3be863b164e019c2bd8e2281eb19b42a88ca681df32fc05540eb81d60252076c015077227f42f981c513a100564a983b90029032e893918b055e0492052c14f1199024e4d888e704760322028c759007201245a68117007227e40248947164e2fdc7b5843901b62a24055800f0d160d9c1a08b2d0239003e0248039001e241455089b1158e050c009895f02ea43bc52a40138286090c4c480cb05bd003e01c8049001e27e44e2801302e6254a009c0390471003e31d80490026014400788fb11e644d48af88b30eb6165a007c21300a2003c0b0875b0ef617ec0f0862280a30124049805120e6090c3e1866d042609143114051809200e4007809300a218ec3ac82d701f202943bb86cf0e3a0c5c6388978814b012450b4093922e066c4a34071980a25e4038895a802743bc1a2800f0c7646ac02480bd01da37dc049811304b611442c4867b01de0f4c0b0400f8c7646ac024802703f202948d6800f0026063c13640a58092009c0fc87590c7603d40a7821b13ae1ddc02f83410d862d840524175844605d20c8c8fb026229b20bac63b0322239400740f9964e251c61c8869132903d68e3877a81df1d6c5d940ed922e05344a340a5817a0bbc175832d1a31024e58a814d1699012607a85f5007201240348759012602944e88295169a03e444281750359029602481850072029480284ad01ea424c0338507012a12bc0498efb034617dc3ac8309040603b40db80ef136103b6268885b01d903be1018069036e27e40eb899d050a1c3c7ea888506963ab43a780ef04560df20dbc0630d4603f689680aa812706142fa8009014a00e407a80490eb201a44378a55134e21ac5368a8906123bec802870f1faa0c5410184af01de079c076823106ea09ea024c0f5030a029400480fd012621bc5468049061205646cf4093830a17d401c80f5001206dc4658ac9012627f407686a31b3e2924055888111c2265a0dbc185014a03f477d80f5007200240248d9f07b20eec4d883670612049c76d820281fb03d42fa80a500120614536829516a20f6402440f98a762d3207ac039001217dc4e28a6715423dac7ab8127048603e459480690eb22c9c07a917b02ea28a476d866c81eb17dc0c285f5007227140048a67154203e45948069164e1d6458a8f6b02660d1405289710176427c60280ab110a0dec30e80f521a503e67ab8345043a3db403682d312e101263b881b70ee21cbc02440a5830a09142ff8185001217d42fb8b2915922d442af803913fa03e4055891f014a024c30c812707ea3b6c6cf40f98bea06142fb8b290d46024e5a88da301b6434a024ceb90baa1dcc367916100cd011610187828013069402480930c761f840c285f501f203f40048a110e9a0dca004c1850bea03e407e81ef0fc2157c0048a47008a1252004c04900120156346805481fb07bc016804900122b245c683170d4617dc07e8b2883df1a7c02440eb8e2a019a049c07d012501262fa807d007206140168093001202ac07c80eb03de012432a41ef8e6a078c0f740eb81f2) (ReplayFast.packedGroup 6 0x34203bc2c307920d7c79b883f0a4a0f340608f771d8606e45ee407385860f241af83cd107e031404f8f77031e29f2007c00100e6019c01c800e80e701cc033807d00ee252c564807b8072009c09e4077803602ac1ab862d023d01d605587b9012901ce03e8947158e01cc01c8031000230e409e4073803602ac5638b8d148e019424a401b8036013601c803e8037006c2bc80750d3e01ca00dc07d009a019c00d807b00ee252a03dc69f009a019c00d807b01060d5c1bc81311bee30245fb9059178a1cd43988243008e109408f87a91592231404a85552246199c335840b02ad020e03e8947171a30245fb8269048604e203dc01b009a019c5a8807784d2033a00dc04d00ce0d8c34f800f801e006a026c3630d3e190c02640758d3e0d8c1558067009a0d5c120846e80e72d4401c8031010e2e340338363009a0d5c12080598c7e0252026c00f0062021c033800100372d3414a8b5113ca28c2007c07d0472006c0988dd106ce291c007810300cd006e00d8946800f002400387e1000a000402c804d06c6104c4798a3100e628a40b6855f0b061aa4644407392b2325c1038d3080b3000400283630fc2016420988f3142208044ac4059800e0014000804d8686013434080539a1a0812026cdd1000900762af81e30e71002e1b482430d4602dc05e4007800e1f845238001000a30e46e840078fc200140058007003a25644cb808112bd0076003800506c6000400e802f804e08ca00ec0050016001c00d801d005e000451888dd015500be02a8a10803b0d8c000808123a2374200dc94b11e6020448240078016001c4ac88f3135e2842003c0050002001c002800106861d6468680ab00231a8c0a2800d845a1e62005c01b000a002c1278001018e37441b58bcb19121a8c172400b80360014000800b001a00441b5824b01561a3414d809480232d44524855f12820d0c21283690486092c055868d017a025488e8066801b001400d82330016006c002836b0e2e092c055816d0d1a1a8c336800c8017006c002800112f225644cb83430e9a002c026801d0daa02540088bca803b25641a1836306d205b4017824312e2050c00e400b8e2e056c005404d92f2157c39c894106d21094121864f017a02aa019c0db2255006e00280010d02006c033800106c6104c1d8849f004e1d34019876d0bfe05b453a8035962a04c448b402f805e1c6a019c0010d9e1b5404a86990d1a02ac12591870ca604fc399901f095a44940dc401b800a00041b186af0036009c36983b1222900be34c822c804f099c5a8400f8e6a0d041a1811f1491002e033800500021a040058095049e26fc6a6400b80160f144ac400b80020014003c6811ba1001601c80050d2600044e880950d3e020c0554005800a05e4002862113fa001c005800f0c4e05b40eb400f8bf6053c00089fd13f227442dd82030c2e1ca4006c9e90129002e4fe89f91faa271409582e70e9a2672003c00113f22744029906c800b239c4a989b1000e01a40024007936203242fd89fd22e61f844ce4005935e27e2000c0850016009c007800d000e00fc0028243000200a668980aa801f02140058001028d002e0028243010a000405585690072170c110875d052100160058005001a02142f9866c801700e42f9800a800b00e42f98005001a1544005c085000201dc055800d03a2054c12a40058be60214000800d0016042c093814b001e17d40008085000a0cac178830704f1003e055827f02a613946f3913901fa07442568d6500ce3c5480f400b8072003c2128085000202ac89c8067001603f4014810e801702142fa8425000202ac89c806707de003485a8fdd0b86002c2b485fb0226195c328912d0e6602542ea85d70eba27dc01484ad0b6a0d84786816311120fac6b281df047e1c8438d850309d6039416c80b505f621240cf81a6801f109404285f50b860004055800b0ad2001489c806701fa1d7401485af0bf6003c08940298166044c262901e801f02ac32887330bae195c055823f05ca13ac066918711b2071c6e840018052000432d810a800300a400780010215003e042800d0be61a7c3368b270e361b3c346809513d2405c5944001806600040178085001a1a7c2f9800f006a320c4ca4035812e0ec407a400f884a02140898143001d00ce042800d022617d42f9869f0cda245c4a38033084a050c68380668067197405e868d0c52019c06a8094805f00a408585f50be6114401a91a50805000604280290072096c08985f50be61a7c00585c302161094228802f0002156c88c8035004e01d40c982af02be1a3402680ea805f239c48b88f3128e066c007c27d10490006000800f010a00a400685f30d3e19b42a885f50226329c67b81c91b4e07ec5ec8f7700f646c2007c19d010a00a400685f30d3e1544336802f0bea042c32c868d054e0254178800f0eb22d3c8a487b514dd003e04285f30d3e044c006866d01f227a43908ac9062e265a000c029010a00342f9869f0cda15442fa810b0b86044c2b48001178e1a34019817711da003c0694033994e36040e38cf6805f17d4045808910860574000402b855e03aa014c0290bea05c408a81130b1a16442f9800d010a1a7c0b7855102c601cc7bb84c50b560992014c58d0b2217cc2fa800d175e19748a2869f0aa200ac8a58029005e00e45e882a3053a)))) (q (q (ReplayFast.packedGroup 6 0x17c02e82950bee0194550407b80ba00e44d8807d03de01ec52a407d807201744d882d100c70a5448289a3000e295202ec03900c607bc02e8a6d13a201b44bc807b8d3e03ba036c06900da2d42032c4390409018e02e8063007201a45a8892113a20c440038a6c80c700e4034801b047201745a88a6d0622248202ec69f021202aa028c243007b3d5c0c8836a806301a40188da50eb208b41018105124100c61018b4c805f05b4009402d8026210c44c886f02620a0200cc9a3128d004e009859f0031004e01c8069005a27e44e2895300261c9c7e54013803200e442d806913f2271400089d1002600bc033879301be21541f785fb04363bec7ea90050346068410b84af11ce0cec3ea899d044a0d2c15883e1077d00be00982f3012a0c742fd9093043500b6009802d006200f4033802f05e60acc04a89c904360c72017c02d0382004c00089790d021fa4017403d802600040168345007a37dc4bc403d802600041a280c70262128c125800b015500c6034802d0002070461c8f6b002500b600c802d108611b2016c1a500330004018802d00260d1401c83671eae2c540968133007a2a84080888700a21d643518019015610bc03180bb049208f4163888107ae1e6429a822e80331a8c00c4035887205fa018c031018e25e40328013005a3d5c121834506ce049c028917b1db628c2018c013005a017401e853b00a200c401a806680cb017401e853b00a20a5403280670063341c25a8439224600c2032c295002600b401e8035829a00d4055405d80ba012401680130072017e8e88f6a80bb1d6401e804900ba248464e821309b229d202ec049002600b41a2803d00ba017c7f282af00ca084c10a820d107a0d9c7ab810107e6427c099812d03aa090c11483130d021f343e887cf05d206a43f8823101220adc25b902480cb0fd402fc03d0a761d64442405d802600b4024803d0a7601447c7873d00ba3f542ce85fb014a23ca02ec759007a0fc410d80f080a30144016c0490059014602880670306004c1dc8767007a01a4336805100ce017402f8f570486226414a80650b7605148bd8a3102ca2ebc32e8cdd00ae3f7c4324065852a2764024892080bf050410180db1a4a442c2c38f55104a13ac2c081ed01c617ec09984ad0962182c2ae881b00be1e840ce8e750131017658a820300ee0174067405180a2019458a4077815604fc352406580d219b410182450c3d014601e8013029a01a401e813f104a1f6c356403d80d20144089803900d227e4009834506ce049c1dc8ac706ca2c9c0008b4d028200f435180ab04923b6c52388291d5a458c86d80f30ab100f6009803900d227e41a28d0d02fd0096336871a802700940038012805b01a401c89f901262712009c02500d200e45448a67134e256c016803d11f6004c0e1403d834a00f2009c01304fa262201ec02500d22a244ad8a5512ae299a016ca67004a256c01c89a700d22a2429d802d04de281c1b2835b0336019c06786d1172a0b4c38f402d80d22a2429d886f0eb61e5c52a803d16f10096012802d14ce01a40338a890a7605ac033868d015644e421c806480e701a4135402d800200b201ec6cf04361dfa016c02d005d00c61238094805f1d6410d877a805b01f40fc4025804a00b401c803102ea00ba012c00114da01a40128a67151205040bf80358872102441287db0129009601c80350c761a8c346880d055600947e78001029e086c7728cdd13ae41941b04035807200d44d3803d03fa06140898a0711f631c4536403d815600d45338069007a01cc04a869900020e840c4407382261024536403d806a281c01e8065800229b201ec039134e31c402488fa806b0614017c0390c8600c40558d130486016c1f5831304ba00bc6e88955145100be4aa8034804b06cc211401f9f52006e01c803d029e006c00f800f007a0004017807d015600c4012890500ca1f84479402580fa02ac03380310c5a01dc03d80651936084c74f85fb004a01ca03dc29523a22f2a03bc06700fa00c42dd8077052a47446d2807b125e025423b843b01073744508407b8bf61864012c0250b3a067402f40778b76019c018862d00ca084c03b85fb004a017c0ce859d11b628c203bc213125e188c04a80730d32080a039c21300620b444498a3106ae457c09e83f907ea0f240ce812f05f20f7c15781cd01ce1aea017c00f1592030c01c807300fa00bc0184073959201f403d894a807b01f403b819d00e6020c01e894b15922fbc06b8026810717cc042403d810a01cc1ab83c9055e01f400d80ab003e019c03b819d1a221b8c26d82d104a6021c4908893010607a4810821307be00f41fd8ece810f351403b4085801e01cc1ab83c9055e01dc0ce801b0156007c033807d05a232ec5948aa11a221b8437180390062030c4438917006a2c544a081cb039e0dac0238209041e1f7a039c03900e5020e4908bef052901ce03b819d003602ac03e8031000201cc11985ff1792175a03bc00100fa006c055880f22be00c41e5834106ce01ce20991d100ca009a00fc00f16de01f4161883f1e6e40c41e6835f003e01cc062811b065e2f72039cf370de62dbc091880700e60c0a00fc6f305860bac2a4818d066a007c0c0400f80fa003c2d482c307920d741af8f37107e14941e6808f00e601dc0d7801f014e128200fc0ad003e) (ReplayFast.packedGroup 6 0xabc0a1802300ce007c42f814e80470abc1dc80050e2e050c075801f0eba0c3c8ff401f855e0ee40028717046e03ac3ae868b0f5218e402b8fdf0d09005e00483b90006004c81c801f005a184c3088323007a090c17882eb0146005c80b401f802605b481c85fb00061d6400480fb0cfe210c025401d8d1a001438b80950aaa27a4375401b800a2d440658a30803314ec5334009834a000a002c0050d521a7c00c80090156038401c80031f520554631401980063ea401c80ab13a2345c4bc4009800a1aa434f806d015500160018005001200645c680f7000d00663b38005001f007c0034005892a2a245a680190bee0014001801b051a003a00dc00300722d3459389f9006a0ec40078b3903120d4c08b400f800600e45a689f9000a0ec4007832b00262e3452383430e9a007400d801f1511006e89382af05d60bb4202818505b9003e01c89f9000e2a241a2800f015635941b2400f802600140038a8900060a345238b8d0e9a0f8c893803b006d00165938b4d00ce001405587b7001a00e46b2400d9f52000a002c0670026000c00285a70d1a00aa002c013171a033c4ca846b05660012001c03f000612540068049007e000c4a38ac718723dac544800f17de06748af8072801b00fc0248003092a30e47b58005800e2a22001c00d000600140248062800700141b18049001a47440018f6b14aa190c041400d803600340118005009200bc604894a805f012400d80051eae008c0408c0906d601a42f3401b801a008c02480050006090c00d800704860d8c01789a317ee256c21280bd06b500be4a588fb18a6236200dc00d000a012400d802f0162252a017c005004604c4035400d809200bc002801309b61d9c011800d11b20c5c84f8c050062092c02f80aa80633d5c839805c801b004c00180af005e0124002875900460d8c47d83711102049c1e985e71db6080c006402f8006004c26d8005004604c45fb8f6b084a0dac6fb8243008e0d241a38085017a02ac2dc842f005e040c43581a90f460274020402f800e256a011c003004600bc1218031002615240034031804600140248921007e2d4400789790b720152017c02f004600140248921000641cc518864311de25e2017c023000a000c189831712f2190c02d87691461008e00283630092248453680651eae2d441218c9d06260c5c4bc802f1e762722002c0230072012406485fb0472254c00289fd22f245cc04a899d18a60f144d34005809208e401f80050025000e024803f008600e40098003047200160298005134d000e03380030c5a02ac31880ce800701240218067009a1d640018921006207a410989af07f225e418984d901fe1adc536803d055e0ef4296403182923dac02c8a6c8007010c001855f005d000e02480670062000c03787e10bcd01be1a1911d012a1a3434c80a9015501b607086a48007010c0248131025a04cc026803d005e23ec00188f307a601bc44088d8800723ec080883d02ca0de409383a11db60544101822d0b020b1c313861f000608342fe828704be08a469d405986ae019c1e280588063012401882731ed601a63f088fa8063010c024804d0b063744018806906d600bc12180410426470c0488a07060a3174038406980ce001c351869900e9013601c80491362241414a8c0f009a00e402489b1120a0a5403487371bed01a601c80491362241414a8c7500621a6404a87e112062842026c039009226c48e8804c8087012402180391362474403d804d9ed62952021c03f00920134034807b00da010c01c80e880870944021804907b21dcc2fd8039019101b6033806d010e1b4c03e408793462a3203ec13106d601f41ec83dd10d637dc5fb9059178a1fd439a80470d6a102c56a81b50f9e1fc48448731207607cc3b640858632083c1fc407d8ede1cc46fb406d80ce252c47d891702fa05b2034cb51007e01a2026c03f009a2d44034c06914da00e4032c2950092248418889d0809b00fc0338049009a1b4c032807b10d623ec01c89a71bee06446048bf720b21cdc1a3806d0fea011c21581a90e3e1fbc17a407b807e01a2036c58506ce1cd44004069801e001a032c03f0092013403289051346008a032c0670da60f6441d89cd08c21dcc39884ad0bf6399c0ce818a809b019c564894b00ca2a348de899713460132032cac9001e265c18b809703620abc0328a4918e22e9c4fe406586ae2e9c1e88bc313f9015602a80aa806b00d406d405f8d4608b4757405d83d60dac16d82e102660bfc071809b07da1fec3cf405380720052010c74d0042074c3b740438072269a010c74d0ede1b3c36991270042019a01fc0690072017c0218049007e27f44738007059d010e02f805300ca01740218f5700a60ee40348d9f00ca017c7c78fe51ed60fd41f982d3132e25644e18f711c51010e1a280691eae010c5a881db12f1010e7b581271db63d5c34f80ab04923dac0968043068a01a410190d30b0234342b08997109206540d48d030f9a0752029c06500be0174034807b03de29b4437895b00da05642c0873700a501ee032800700ba29b45fb88fa80db2a345038d9f22e61a246e88e2904ae1bdc1fa8603025a0c7a032c05d00ca1aa434f82030d4a02aa032c0690036017c0368a6c80bf0a5402e869f01561aa46d286a480bb00e402e89b100d201ec4af801b14aa)) (q (ReplayFast.packedGroup 4 0x260018009001600447d4895a8013003c003800901ee000a008c2d1000e00440058a6d0012302447d401180160014536800911f606440088a670032325c0198207090a09ea008c00b14da00140088a8d06c60d6c351822d008a05b2008c36300160d6c00282d10eb20042005c00906c6005c00580271ed5002e0058017068a0ee400f8979003a0284863801b00cd0076002800b12f2005c1a283b9000600741b3401f8016005c00283b90012000c4d188d9003e3dac00ecf57024e092c76d80ab045a0a3400e401f800a00244d188f307c60082005c003002e00141d8832b003e435c00580ab004601fc2e381f70d32025444787b90486019c5e982eb05e214f415e82c101ba029c0ee8475009d008e055800321ae0b44002871707de00a411680a904861c6c4498b5100c20bac17886cf03e204d4160801b014e02540ee84de8017000c19590d7001200141a283630d1a04a43518079012a019c116801b13d2099c005401f802e001438b802304c61a3400f80950d462ca436a8024804700241dc80510156000c1688017000a0fbc0118b151652221c05481f102f5008e0028003065602ac00b83450a761c6c015802300060ec4002871706ce1e740c4402b800a1c5c2aa80610d3202a2011c2f102ce006a00fc005003e1694175401f800a) (q (ReplayFast.packedGroup 1 0xe400680070006002400287170156003400389a713a203b48cd912d012a1a6463180768007003401c8009134e001438b810d13fa000c14680cb1339) (ReplayFast.packedGroup 0 0x21ea00040068009000a1c5c01c80030026005400389a68007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33371 : (runProg 6 (evenMask 217) (s33371,get4 s33371 0) p33371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h60 h61 h64 h76 h84 h94 h95 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s33371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z5421,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z6818,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u48 Z2405 48),(R Z7592 u28 28),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4507 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z5579 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1814,Z6938,Z1814,Z1814⟩,⟨Z2658,(R Z7772 u95 95),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),Z4983,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5700 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1973 u118 118),Z7145,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2864⟩,⟨⟨(R u76 Z583 76),Z5288,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5864 u60 60),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7357 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,Z5453,Z798,Z798⟩,⟨(R u65 Z1704 65),(R Z6851 u95 95),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7652 u95 95),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z287,(R Z4643 u60 60),Z287,Z287⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5606 u60 60),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1852 116),(R Z6993 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7823,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5019 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R Z5745 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),Z7194,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z609,Z5330,Z609,Z609⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6727,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u107 Z2224 107),(R (R Z7444 u28 28) u95 95),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4115 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,(R Z5501 u60 60),Z859,Z859⟩,⟨Z1744,Z6884,Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z7714,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4723 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,Z5647,Z1056,Z1056⟩,⟨Z1899,(R Z7058 u28 28),Z1899,Z1899⟩,Z2758⟩,⟨⟨(R u76 Z477 76),Z5051,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,Z5780,Z1235,Z1235⟩,⟨(R u48 Z2048 48),Z7241,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u121 Z2961 121)⟩,⟨⟨Z652,Z5368,Z652,Z652⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6754 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2271 107),Z7470,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4363 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),(R Z5530 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1768,Z6909,Z1768,Z1768⟩,⟨Z2626,(R Z7748 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z335 7),Z4947,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5668,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z7099,Z1931,Z1931⟩,Z2839⟩,⟨⟨(R u76 Z525 76),Z5247,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1282,Z5831,Z1282,Z1282⟩,⟨(R u57 Z2091 57),Z7271,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u110 Z696 110),Z5403,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1564,(R Z6784 u95 95),Z1564,Z1564⟩,⟨(R u110 Z2326 110),(R Z7532 u95 95),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z761,Z5431,Z761,Z761⟩,⟨(R u1 Z1663 1),Z6831,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2417,(R Z7601 u95 95),Z2417,Z2417⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4546 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),(R Z5584 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,Z6943,Z1822,Z1822⟩,⟨(R u116 Z2694 116),(R Z7778 u95 95),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z386,Z4996,Z386,Z386⟩,⟨(R u71 Z1161 71),Z5704,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z7151,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2869⟩,⟨⟨(R u76 Z588 76),Z5299,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1388 u95 95),Z5870,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u110 Z2167 110),Z7400,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z5462 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1714,Z6857,Z1714,Z1714⟩,⟨Z2507,Z7672,Z2507,Z2507⟩⟩,⟨⟨Z293,(R Z4688 u60 60),Z293,Z293⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5615 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1861 116),(R Z6997 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨Z446,Z5033,Z446,Z446⟩,⟨Z1217,(R Z5752 u60 60),Z1217,Z1217⟩,⟨(R u71 Z2022 71),Z7208,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u116 Z2923 116)⟩,⟨⟨Z625,Z5340,Z625,Z625⟩,⟨(R u76 Z1432 76),Z6735,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u107 Z2232 107),(R Z7449 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4245 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,(R Z5508 u60 60),Z873,Z873⟩,⟨Z1752,Z6888,Z1752,Z1752⟩,⟨(R u121 Z2551 121),(R (R Z7734 u28 28) u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4731 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,(R Z5652 u60 60),Z1072,Z1072⟩,⟨Z1905,Z7063,Z1905,Z1905⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u76 Z481 76),Z5055,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1245 57),(R Z5784 u60 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2059,(R Z7249 u28 28),Z2059,Z2059⟩,Z3018⟩,⟨⟨Z663,Z5374,Z663,Z663⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z6759,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7482,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4412,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z5545,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1789 u43 43),Z6918,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2636 u52 52) u179 179),(R Z7753 u28 28),(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z339 7),Z4951,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5681,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7110,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2848⟩,⟨⟨(R u107 Z535 107),(R Z5256 u60 60),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5835 u60 60),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7278,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3230⟩,⟨⟨(R u7 Z710 7),Z5407,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,Z6788,Z1574,Z1574⟩,⟨Z2339,Z7547,Z2339,Z2339⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 Z773 48),(R Z5441 u60 60),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u65 Z1689 65),(R Z6840 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2444 107),Z7613,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z247,Z4573,Z247,Z247⟩,⟨(R u84 Z1001 84),Z5588,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1829,(R Z6961 u28 28),Z1829,Z1829⟩,⟨(R u116 Z2698 116),(R Z7788 u95 95),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u1 Z396 1),Z5001,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),Z5713,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z7157,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2875⟩,⟨⟨(R u76 Z593 76),(R Z5308 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1392 u95 95),Z6714,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u110 Z2180 110),Z7410,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3931,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5471 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,Z6863,Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z7692 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z298,(R Z4702 u60 60),Z298,Z298⟩,⟨Z1025,Z5629,Z1025,Z1025⟩,⟨Z1874,(R Z7008 u95 95),Z1874,Z1874⟩,Z2731⟩,⟨⟨Z459,Z5043,Z459,Z459⟩,⟨Z1222,(R Z5766 u60 60),Z1222,Z1222⟩,⟨(R u48 Z2032 48),Z7219,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z2941 57)⟩,⟨⟨Z637,(R Z5350 u60 60),Z637,Z637⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6741,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u107 Z2237 107),(R Z7456 u95 95),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4254,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),Z5515,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1758,(R Z6892 u95 95),Z1758,Z1758⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7738 u28 28) u95 95),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z327 71),Z4927,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,Z5658,Z1076,Z1076⟩,⟨Z1919,(R Z7072 u28 28),Z1919,Z1919⟩,Z2826⟩,⟨⟨Z491,Z5204,Z491,Z491⟩,⟨(R u121 Z1268 121),(R Z5788 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2077 u112 112),(R Z7256 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5380 u60 60),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6769 u28 28),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2310,(R Z7513 u95 95),Z2310,Z2310⟩,Z3447⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4422,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z915,Z5560,Z915,Z915⟩,⟨(R u107 Z1793 107),Z6925,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2645 116),(R Z7760 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4962,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5686,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1954,Z7127,Z1954,Z1954⟩,Z2853⟩,⟨⟨(R u76 Z575 76),(R Z5266 u60 60),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5855 u60 60),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7295,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z719 7),Z5411,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z6805,Z1614,Z1614⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7558,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),Z5448,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1698 65),(R Z6844 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2461 48),Z7626,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z268,(R Z4584 u60 60),Z268,Z268⟩,⟨(R u84 Z1007 84),Z5594,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1845,(R Z6982 u28 28),Z1845,Z1845⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7799,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z5011,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,Z5731,Z1202,Z1202⟩,⟨(R u71 Z2007 71),(R Z7179 u95 95),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2888⟩,⟨⟨(R u76 Z597 76),Z5315,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1423 76),Z6720,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u107 Z2220 107),Z7422,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z5495,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z6869,Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R Z7701 u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4713 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,(R Z5641 u60 60),Z1049,Z1049⟩,⟨Z1885,Z7030,Z1885,Z1885⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z469 76),Z5047,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1226 84),Z5776,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2042,Z7226,Z2042,Z2042⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z647,Z5359,Z647,Z647⟩,⟨Z1447,Z6747,Z1447,Z1447⟩,⟨(R u107 Z2241 107),Z7463,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4307 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z5524,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1762,Z6896,Z1762,Z1762⟩,⟨(R u116 Z2589 116),(R Z7743 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4935 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,Z5662,Z1088,Z1088⟩,⟨Z1923,Z7077,Z1923,Z1923⟩,Z2832⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5220 u60 60),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u121 Z1276 121),(R Z5826 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u112 112),Z7265,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u110 Z685 110),Z5393,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1557,Z6775,Z1557,Z1557⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7526 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3489⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4464 u60 60),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z940 u20 20),Z5574,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1802 107),Z6934,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2652,(R Z7767 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),Z4975,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5696 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u110 Z1961 110),(R Z7133 u28 28),(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2859⟩,⟨⟨(R u76 Z579 76),(R Z5275 u60 60),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1341,Z5859,Z1341,Z1341⟩,⟨Z2136,Z7302,Z2136,Z2136⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨(R u7 Z725 7),(R Z5415 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6812,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R u110 Z2396 110) u112 112),Z7581,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z5425,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z6819 u28 28),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u48 Z2409 48),(R Z7593 u28 28),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4508 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5580,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z6939,Z1818,Z1818⟩,⟨Z2659,(R Z7773 u95 95),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),Z4987,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5701,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z7146,Z1977,Z1977⟩,Z2865⟩,⟨⟨(R u76 Z584 76),Z5289,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1369,(R Z5866 u60 60),Z1369,Z1369⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7365 u95 95),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),Z5454,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1706,(R Z6852 u95 95),Z1706,Z1706⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z7654 u95 95),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z289,(R Z4644 u60 60),Z289,Z289⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5611,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1854 116),(R Z6994 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7827,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z5020,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R Z5748 u60 60),Z1210,Z1210⟩,⟨(R u71 Z2018 71),Z7195,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 Z2910 116)⟩,⟨⟨Z615,Z5334,Z615,Z615⟩,⟨(R u84 Z1429 84),Z6731,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2225 107),(R Z7445 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4116 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,Z5502,Z864,Z864⟩,⟨Z1746,Z6885,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z7723,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4724 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R Z5648 u60 60),Z1058,Z1058⟩,⟨Z1900,(R Z7059 u95 95),Z1900,Z1900⟩,Z2761⟩,⟨⟨(R u76 Z478 76),(R Z5052 u60 60),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),(R Z5781 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2050 48),Z7243,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u121 Z2962 121)⟩,⟨⟨Z653,Z5369,Z653,Z653⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6756,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7474,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4364 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),Z5531,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1771,Z6910,Z1771,Z1771⟩,⟨Z2632,(R Z7749 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),Z4948,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z5669,Z1103,Z1103⟩,⟨Z1937,Z7100,Z1937,Z1937⟩,Z2840⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5248,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1288,Z5832,Z1288,Z1288⟩,⟨(R u57 Z2093 57),Z7273,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u116 Z3105 116)⟩,⟨⟨(R Z699 u94 94),Z5404,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1566,Z6785,Z1566,Z1566⟩,⟨(R u110 Z2330 110),(R Z7534 u95 95),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u48 Z762 48),Z5433,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u1 Z1666 1),Z6832,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u43 43),(R Z7604 u95 95),(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4547 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z998 84),Z5585,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1823,(R Z6949 u28 28),Z1823,Z1823⟩,⟨(R u116 Z2695 116),(R Z7781 u95 95),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z387,Z4997,Z387,Z387⟩,⟨(R u71 Z1165 71),(R Z5705 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),Z7152,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2872⟩,⟨⟨(R u76 Z590 76),Z5300,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1389 u95 95),(R Z5871 u60 60),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u110 Z2173 110),(R Z7402 u95 95),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),Z5467,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1717,Z6858,Z1717,Z1717⟩,⟨(R u57 Z2509 57),(R (R Z7688 u28 28) u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z294,Z4695,Z294,Z294⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5616,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1866,(R Z7000 u28 28),Z1866,Z1866⟩,(R u116 (R u84 Z2712 84) 116)⟩,⟨⟨Z447,(R Z5034 u60 60),Z447,Z447⟩,⟨(R u84 Z1219 84),Z5762,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2023 71),Z7210,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z628,Z5342,Z628,Z628⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6737,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u107 Z2233 107),(R Z7452 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4246 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,Z5509,Z882,Z882⟩,⟨Z1753,Z6889,Z1753,Z1753⟩,⟨Z2556,(R (R Z7735 u28 28) u95 95),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z324 71),(R Z4732 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1073,Z5653,Z1073,Z1073⟩,⟨Z1909,Z7068,Z1909,Z1909⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u76 Z482 76),(R Z5056 u60 60),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1248 57),Z5785,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2062,(R Z7250 u28 28),Z2062,Z2062⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5376,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z6760,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u76 Z2283 76),Z7487,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4413 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,Z5547,Z908,Z908⟩,⟨(R Z1790 u43 43),Z6920,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2637 u52 52) u179 179),(R Z7754 u28 28),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z340 7),Z4952,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5682,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7120,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2849⟩,⟨⟨(R u107 Z538 107),Z5257,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5836,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),Z7283,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3231⟩,⟨⟨(R u7 Z713 7),Z5408,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1578,Z6789,Z1578,Z1578⟩,⟨(R Z2347 u125 125),Z7548,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 Z774 48),Z5443,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u65 Z1692 65),(R Z6841 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2446 107),Z7614,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z263,(R Z4581 u60 60),Z263,Z263⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5590,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1831,Z6964,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7790 u95 95),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z5007,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z5714,Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z7158,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2876⟩,⟨⟨(R u76 Z594 76),Z5309,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1393 u95 95),Z6715,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2186 u122 122),Z7412,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z5472,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z6864,Z1724,Z1724⟩,⟨(R u57 Z2522 57),(R Z7693 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4703 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R Z5630 u60 60),Z1032,Z1032⟩,⟨Z1876,Z7009,Z1876,Z1876⟩,Z2735⟩,⟨⟨Z460,Z5044,Z460,Z460⟩,⟨Z1223,Z5767,Z1223,Z1223⟩,⟨(R u48 Z2035 48),Z7220,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u57 Z2945 57)⟩,⟨⟨Z641,Z5352,Z641,Z641⟩,⟨(R u84 Z1438 84),Z6742,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2238 107),(R Z7457 u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4295,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),Z5516,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1759,Z6893,Z1759,Z1759⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7740 u28 28) u95 95),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z328 71),Z4929,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,Z5659,Z1077,Z1077⟩,⟨Z1920,(R Z7073 u95 95),Z1920,Z1920⟩,Z2827⟩,⟨⟨Z493,(R Z5206 u60 60),Z493,Z493⟩,⟨(R u121 Z1270 121),Z5823,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2078 u112 112),(R Z7258 u95 95),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z679,Z5381,Z679,Z679⟩,⟨Z1554,Z6771,Z1554,Z1554⟩,⟨Z2313,Z7515,Z2313,Z2313⟩,Z3449⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4451,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z917,Z5562,Z917,Z917⟩,⟨Z1794,Z6927,Z1794,Z1794⟩,⟨(R u116 Z2646 116),(R Z7762 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4964 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5693,Z1129,Z1129⟩,⟨(R u110 Z1955 110),(R Z7129 u28 28),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2854⟩,⟨⟨(R u76 Z576 76),Z5271,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1338 u122 122),Z5856,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7297 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z720 7),Z5412,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6808 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7560,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z790 76),Z5449,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),(R Z6847 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2463 48),(R Z7634 u95 95),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z269,Z4631,Z269,Z269⟩,⟨(R u84 Z1008 84),(R Z5596 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1847 116),(R Z6983 u95 95),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2703 116),Z7808,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z422 65),Z5015,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z5739,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2010 71),Z7180,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z598 76),Z5317,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u84 Z1425 84),(R Z6721 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2221 107),(R Z7434 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4103,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z5496,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,Z6874,Z1735,Z1735⟩,⟨(R u121 Z2538 121),Z7705,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4715 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,Z5642,Z1051,Z1051⟩,⟨Z1888,Z7045,Z1888,Z1888⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z470 76),Z5048,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1227 84),(R Z5777 u60 60),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u48 Z2044 48),(R Z7228 u28 28),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u121 Z2955 121)⟩,⟨⟨Z649,(R Z5361 u60 60),Z649,Z649⟩,⟨Z1459,Z6748,Z1459,Z1459⟩,⟨Z2242,Z7464,Z2242,Z2242⟩,Z3417⟩⟩,⟨⟨⟨Z88,(R Z4308 u60 60),Z88,Z88⟩,⟨Z897,Z5526,Z897,Z897⟩,⟨Z1763,Z6897,Z1763,Z1763⟩,⟨(R u116 Z2602 116),(R Z7744 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4941,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5664,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1924,Z7079,Z1924,Z1924⟩,Z2833⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5233 u60 60),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1277 121),Z5827,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u112 112),Z7266,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z3057 121)⟩,⟨⟨Z689,Z5394,Z689,Z689⟩,⟨Z1560,Z6780,Z1560,Z1560⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7527 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3491⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4496,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z942 u20 20),(R Z5575 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1803,Z6935,Z1803,Z1803⟩,⟨Z2655,(R Z7769 u95 95),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),(R Z4977 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),Z5697,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,(R Z7136 u28 28),Z1963,Z1963⟩,Z2860⟩,⟨⟨(R u76 Z580 76),Z5276,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1358,(R Z5860 u60 60),Z1358,Z1358⟩,⟨Z2138,Z7348,Z2138,Z2138⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨(R u71 Z733 71),Z5416,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,Z6813,Z1649,Z1649⟩,⟨Z2401,(R Z7589 u28 28),Z2401,Z2401⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z5426,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6822,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u48 Z2411 48),(R Z7596 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4535,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z5582 u60 60),Z958,Z958⟩,⟨Z1819,Z6940,Z1819,Z1819⟩,⟨Z2665,(R Z7775 u95 95),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z369 71),(R Z4989 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),Z5702,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z7147,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2866⟩,⟨⟨(R u76 Z585 76),(R Z5290 u60 60),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1375,(R Z5868 u60 60),Z1375,Z1375⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7367 u95 95),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z808 u112 112),Z5458,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1712,(R Z6855 u95 95),Z1712,Z1712⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R Z7655 u95 95),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩⟩,⟨⟨Z290,(R Z4686 u60 60),Z290,Z290⟩,⟨(R u84 Z1013 84),Z5612,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1856 116),(R Z6995 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2709 116),Z7829,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z436,Z5030,Z436,Z436⟩,⟨Z1212,Z5749,Z1212,Z1212⟩,⟨(R u71 Z2019 71),Z7197,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 Z2911 116)⟩,⟨⟨Z620,Z5336,Z620,Z620⟩,⟨(R u76 Z1430 76),Z6732,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2226 107),(R Z7446 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4200,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z869,(R Z5504 u60 60),Z869,Z869⟩,⟨Z1750,Z6886,Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z7726,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4729 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,Z5649,Z1067,Z1067⟩,⟨Z1902,Z7060,Z1902,Z1902⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u76 Z479 76),Z5053,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),Z5782,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,Z7244,Z2053,Z2053⟩,(R u121 Z2963 121)⟩,⟨⟨Z654,(R Z5371 u60 60),Z654,Z654⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6757,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2276 107),Z7479,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),Z5532,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1787 u43 43),Z6912,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7750 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z337 7),Z4949,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5670 u60 60),Z1105,Z1105⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7102,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2842⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5252,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5833 u60 60),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2100 57),Z7274,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z705,Z5405,Z705,Z705⟩,⟨Z1571,Z6786,Z1571,Z1571⟩,⟨Z2334,(R Z7538 u95 95),Z2334,Z2334⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z768 48),Z5437,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u1 Z1672 1),Z6834,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),Z7605,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4548 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),(R Z5586 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,(R Z6950 u95 95),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7783 u95 95),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4998,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5706,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z7153,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2873⟩,⟨⟨(R u76 Z591 76),(R Z5301 u60 60),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1390 u95 95),(R Z5872 u60 60),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u110 Z2175 110),Z7403,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),Z5468,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1718,Z6859,Z1718,Z1718⟩,⟨(R u57 Z2512 57),(R Z7689 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z295,Z4699,Z295,Z295⟩,⟨(R u84 Z1017 84),Z5626,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R Z7001 u95 95),Z1871,Z1871⟩,(R u116 Z2713 116)⟩,⟨⟨Z450,Z5035,Z450,Z450⟩,⟨(R u84 Z1220 84),Z5764,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2024,Z7211,Z2024,Z2024⟩,(R u57 Z2939 57)⟩,⟨⟨Z631,Z5344,Z631,Z631⟩,⟨(R u84 Z1435 84),(R Z6738 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2235 107),(R Z7453 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4247 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,Z5511,Z883,Z883⟩,⟨Z1755,Z6890,Z1755,Z1755⟩,⟨Z2560,(R (R Z7736 u28 28) u95 95),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z325 71),Z4921,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1074,Z5655,Z1074,Z1074⟩,⟨Z1911,Z7069,Z1911,Z1911⟩,(R Z2771 u125 125)⟩,⟨⟨Z483,Z5196,Z483,Z483⟩,⟨(R u57 Z1250 57),(R Z5786 u60 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2069,(R Z7252 u28 28),Z2069,Z2069⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5377,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z6763,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u76 Z2284 76),(R Z7491 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3445⟩⟩,⟨⟨⟨Z141,(R Z4415 u60 60),Z141,Z141⟩,⟨Z909,(R Z5549 u60 60),Z909,Z909⟩,⟨(R Z1791 u43 43),(R Z6922 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2642 116),(R Z7755 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4953,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5683,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1951,Z7121,Z1951,Z1951⟩,Z2850⟩,⟨⟨(R u76 Z573 76),Z5258,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1322,(R Z5837 u60 60),Z1322,Z1322⟩,⟨(R u121 Z2119 121),Z7286,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z714 7),Z5409,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,(R Z6796 u28 28),Z1579,Z1579⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7551,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 Z778 48),Z5444,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u65 Z1694 65),(R Z6842 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u112 112),Z7617,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z265,(R Z4582 u60 60),Z265,Z265⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5592,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1833,(R Z6973 u95 95),Z1833,Z1833⟩,⟨(R u116 Z2700 116),(R Z7791 u95 95),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z415 65),Z5008,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,(R Z5715 u60 60),Z1191,Z1191⟩,⟨(R u7 Z1996 7),Z7163,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2877⟩,⟨⟨(R u76 Z595 76),(R Z5310 u60 60),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1421,Z6716,Z1421,Z1421⟩,⟨(R u107 Z2217 107),Z7416,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5486 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1725,Z6865,Z1725,Z1725⟩,⟨(R u57 Z2524 57),(R Z7697 u95 95),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4704 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,Z5639,Z1044,Z1044⟩,⟨Z1879,Z7017,Z1879,Z1879⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z462 u12 12),(R Z5045 u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1224,Z5774,Z1224,Z1224⟩,⟨(R u48 Z2038 48),Z7222,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u57 Z2946 57)⟩,⟨⟨Z644,Z5357,Z644,Z644⟩,⟨(R u76 Z1439 76),Z6743,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2239 107),(R Z7458 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4305 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R Z5519 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1760,Z6894,Z1760,Z1760⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7741 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z329 71),Z4931,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,Z5660,Z1079,Z1079⟩,⟨Z1921,Z7074,Z1921,Z1921⟩,Z2830⟩,⟨⟨(R Z514 u12 12),Z5216,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),Z5824,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2079,(R Z7261 u95 95),Z2079,Z2079⟩,(R u121 Z3048 121)⟩,⟨⟨Z680,Z5391,Z680,Z680⟩,⟨Z1555,Z6772,Z1555,Z1555⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7522 u28 28) u95 95),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4462 u60 60),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z928,Z5563,Z928,Z928⟩,⟨(R u107 Z1796 107),Z6932,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2647 116),(R Z7763 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4965,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5694,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,(R Z7130 u28 28),Z1957,Z1957⟩,Z2855⟩,⟨⟨(R u76 Z577 76),Z5272,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5857,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R Z7298 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3254⟩,⟨⟨(R u7 Z722 7),(R Z5413 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6810,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7568 u28 28),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),Z5450,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1701 65),(R Z6848 u95 95),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 Z2472 48),(R Z7644 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z270,(R Z4641 u60 60),Z270,Z270⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5597,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1848,Z6985,Z1848,Z1848⟩,⟨(R u116 Z2704 116),Z7809,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u65 Z424 65),Z5016,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R Z5741 u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2012 71),Z7183,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z599,(R Z5325 u60 60),Z599,Z599⟩,⟨(R u76 Z1426 76),Z6724,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2222 107),Z7437,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4113 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z5497 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,Z6878,Z1739,Z1739⟩,⟨(R u121 Z2541 121),Z7708,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4716 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,(R Z5645 u60 60),Z1053,Z1053⟩,⟨Z1893,Z7048,Z1893,Z1893⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨Z472,(R Z5049 u60 60),Z472,Z472⟩,⟨Z1228,Z5778,Z1228,Z1228⟩,⟨(R u48 Z2045 48),Z7232,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u121 Z2956 121)⟩,⟨⟨Z650,Z5362,Z650,Z650⟩,⟨Z1461,Z6749,Z1461,Z1461⟩,⟨(R u48 Z2253 48),Z7465,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3418⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4330,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z5527,Z899,Z899⟩,⟨Z1764,Z6898,Z1764,Z1764⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7745 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4942,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5666,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1925,Z7088,Z1925,Z1925⟩,Z2834⟩,⟨⟨(R u76 Z522 76),Z5235,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),Z5829,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z7267,Z2083,Z2083⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u110 Z691 110),(R Z5395 u60 60),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1562,Z6782,Z1562,Z1562⟩,⟨(R u110 Z2323 110),(R Z7530 u28 28),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3495⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4505 u60 60),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z943,Z5576,Z943,Z943⟩,⟨(R u107 Z1805 107),(R Z6936 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2656,(R Z7770 u95 95),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z365 71),Z4978,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z5698,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u110 Z1965 110),(R Z7138 u95 95),(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2862⟩,⟨⟨(R u76 Z581 76),Z5286,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5861,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2145,(R (R Z7353 u28 28) u95 95),Z2145,Z2145⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨(R u71 Z736 71),(R Z5417 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1653 u94 94) u95 95),Z6814,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u48 Z2403 48),(R Z7590 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R Z5429 u60 60),Z758,Z758⟩,⟨Z1659,(R Z6829 u28 28),Z1659,Z1659⟩,⟨Z2415,(R Z7600 u95 95),Z2415,Z2415⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4545 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z5583,Z969,Z969⟩,⟨Z1820,Z6941,Z1820,Z1820⟩,⟨(R u116 Z2693 116),(R Z7777 u95 95),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4990,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5703 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z7149,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2868⟩,⟨⟨(R u76 Z587 76),Z5291,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1381,(R Z5869 u60 60),Z1381,Z1381⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7398,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z5460,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1713,Z6856,Z1713,Z1713⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7659 u95 95),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z292,(R Z4687 u60 60),Z292,Z292⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5613,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1858 116),(R Z6996 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7847,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z440,Z5032,Z440,Z440⟩,⟨(R u84 Z1213 84),(R Z5750 u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2021 71),(R Z7205 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2914⟩,⟨⟨Z621,(R Z5338 u60 60),Z621,Z621⟩,⟨(R u84 Z1431 84),Z6733,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2230 107),(R Z7448 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4205,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z871,(R Z5506 u60 60),Z871,Z871⟩,⟨Z1751,Z6887,Z1751,Z1751⟩,⟨(R u121 Z2550 121),(R (R Z7733 u28 28) u95 95),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4730 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,(R Z5650 u60 60),Z1070,Z1070⟩,⟨Z1903,Z7061,Z1903,Z1903⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u76 Z480 76),(R Z5054 u60 60),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1244 57),Z5783,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2057,(R (R Z7248 u28 28) u95 95),Z2057,Z2057⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z657,Z5372,Z657,Z657⟩,⟨Z1490,Z6758,Z1490,Z1490⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7480,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4408,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),(R Z5540 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,Z6913,Z1788,Z1788⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7751 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4950 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,Z5671,Z1114,Z1114⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7106,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2843⟩,⟨⟨(R u107 Z532 107),Z5253,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5834,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2102 57),Z7277,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3211⟩,⟨⟨(R u7 Z707 7),(R Z5406 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,Z6787,Z1572,Z1572⟩,⟨Z2336,Z7541,Z2336,Z2336⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z772,Z5438,Z772,Z772⟩,⟨(R u1 Z1677 1),Z6835,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2439 107),Z7608,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4571,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5587,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1827,Z6956,Z1827,Z1827⟩,⟨(R u116 Z2697 116),(R Z7787 u95 95),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5000 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5707 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z7154,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2874⟩,⟨⟨(R u76 Z592 76),(R Z5305 u60 60),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1391,Z6713,Z1391,Z1391⟩,⟨Z2177,Z7406,Z2177,Z2177⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z5469,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,Z6860,Z1720,Z1720⟩,⟨(R u57 Z2515 57),(R Z7690 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z296,(R Z4701 u60 60),Z296,Z296⟩,⟨Z1023,Z5628,Z1023,Z1023⟩,⟨Z1873,(R Z7004 u95 95),Z1873,Z1873⟩,Z2719⟩,⟨⟨Z457,Z5042,Z457,Z457⟩,⟨(R u84 Z1221 84),Z5765,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2030,Z7214,Z2030,Z2030⟩,(R u57 Z2940 57)⟩,⟨⟨Z635,Z5348,Z635,Z635⟩,⟨(R u76 Z1436 76),Z6740,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u107 Z2236 107),(R Z7454 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4248 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z884,Z5513,Z884,Z884⟩,⟨Z1757,(R Z6891 u28 28),Z1757,Z1757⟩,⟨Z2570,(R (R Z7737 u28 28) u95 95),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z326 71),Z4926,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,Z5657,Z1075,Z1075⟩,⟨Z1914,Z7070,Z1914,Z1914⟩,Z2825⟩,⟨⟨Z486,Z5202,Z486,Z486⟩,⟨(R u121 Z1265 121),Z5787,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2075,(R Z7253 u28 28),Z2075,Z2075⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5378,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6764,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,(R Z7503 u95 95),Z2295,Z2295⟩,Z3446⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4416 u60 60),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z910,Z5550,Z910,Z910⟩,⟨Z1792,(R Z6923 u95 95),Z1792,Z1792⟩,⟨(R u116 Z2644 116),(R Z7759 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4955,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5685 u60 60),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u110 Z1952 110),Z7123,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2852⟩,⟨⟨(R u76 Z574 76),Z5264,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5854,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7289,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z716 7),(R Z5410 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z6802,Z1606,Z1606⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7557,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z779 u12 12),Z5446,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),(R Z6843 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 Z2459 48),Z7623,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z267,(R Z4583 u60 60),Z267,Z267⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5593,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1836,Z6976,Z1836,Z1836⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7798,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5010 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5730 u60 60),Z1197,Z1197⟩,⟨(R u7 Z1997 7),Z7171,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2878⟩,⟨⟨(R u76 Z596 76),(R Z5312 u60 60),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u84 Z1422 84),Z6718,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2219 107),Z7418,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4082,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z5494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z6866,Z1726,Z1726⟩,⟨(R u57 Z2525 57),(R Z7698 u95 95),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4707,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1046,Z5640,Z1046,Z1046⟩,⟨Z1883,Z7018,Z1883,Z1883⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z467 76),Z5046,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1225 84),Z5775,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u48 Z2041 48),Z7223,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u57 Z2947 57)⟩,⟨⟨Z646,Z5358,Z646,Z646⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6744,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u107 Z2240 107),Z7461,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4306 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),Z5521,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1761,Z6895,Z1761,Z1761⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7742 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),Z4933,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R Z5661 u60 60),Z1082,Z1082⟩,⟨Z1922,Z7075,Z1922,Z1922⟩,Z2831⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5218,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1274 121),Z5825,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u112 112),(R Z7262 u95 95),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u110 Z682 110),Z5392,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1556,Z6774,Z1556,Z1556⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7524 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4463 u60 60),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z938 u20 20),(R Z5564 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1799 107),Z6933,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2649 116),(R Z7765 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4966,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5695,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 Z1959 110),(R Z7132 u28 28),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2856⟩,⟨⟨(R u76 Z578 76),Z5273,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5858 u60 60),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z7300,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),Z5414,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6811,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7572,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R Z5452 u60 60),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1703 65),(R Z6849 u95 95),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7647 u28 28),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z285,(R Z4642 u60 60),Z285,Z285⟩,⟨(R u84 Z1010 84),Z5598,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1850 116),(R (R Z6992 u28 28) u95 95),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7814,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z5017,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),Z5743,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2013 71),Z7185,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z603,Z5328,Z603,Z603⟩,⟨Z1427,Z6725,Z1427,Z1427⟩,⟨(R u107 Z2223 107),Z7439,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4114 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z5498,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,Z6880,Z1740,Z1740⟩,⟨(R u121 Z2542 121),Z7713,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4722 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z5646,Z1054,Z1054⟩,⟨Z1894,Z7056,Z1894,Z1894⟩,Z2757⟩,⟨⟨Z476,Z5050,Z476,Z476⟩,⟨Z1232,Z5779,Z1232,Z1232⟩,⟨(R u48 Z2047 48),Z7240,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z2957 121)⟩,⟨⟨Z651,Z5367,Z651,Z651⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6751,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2270 107),Z7469,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4362 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z5528,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,Z6900,Z1765,Z1765⟩,⟨Z2613,(R Z7747 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z334,Z4946,Z334,Z334⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5667,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1928,Z7090,Z1928,Z1928⟩,Z2836⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5245 u60 60),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1280 121),(R Z5830 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z7268,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u110 Z693 110),Z5396,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1563,(R Z6783 u28 28),Z1563,Z1563⟩,⟨(R u110 Z2325 110),(R Z7531 u95 95),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4506 u60 60),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z945 84),Z5578,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1808 107),(R Z6937 u95 95),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2657,(R Z7771 u95 95),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),Z4979,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z5699,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z1968 110),(R Z7140 u95 95),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2863⟩,⟨⟨(R u76 Z582 76),Z5287,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5862 u60 60),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2151,(R Z7355 u28 28),Z2151,Z2151⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u71 Z740 71),Z5419,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z6817,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u48 Z2404 48),(R Z7591 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3611⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33371 ok33371)
