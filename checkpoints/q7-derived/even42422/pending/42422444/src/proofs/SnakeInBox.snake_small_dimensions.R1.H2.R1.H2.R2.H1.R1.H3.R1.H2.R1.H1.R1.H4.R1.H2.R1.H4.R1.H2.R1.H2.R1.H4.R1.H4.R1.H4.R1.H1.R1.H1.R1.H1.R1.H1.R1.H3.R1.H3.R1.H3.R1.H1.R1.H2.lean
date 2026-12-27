import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s30694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 109963377180726) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 8634112170965712289876) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857655943338) (lf 6272586616372495335436) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9740205143287027277830) (lf 12214919222) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460059277) (lf 1116987273641361452) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 1103478675795738646) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 1044916484390387732) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 136348502523962) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 1116998268757737524) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454554312) (lf 5460866824533992112136) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293455) (lf 792721500045443104) (lf 3293455) (lf 3293455))) (node (node (lf 10404368998033136959498) (lf 1008906378532012056) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557171361) (lf 1117012562409111610) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139264549) (lf 6272640657369000624136) (lf 57731139264549) (lf 57731139264549)) (node (lf 3350935) (lf 1044931877553094704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 109964048269376) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175256455500754599946) (lf 8486529214475047567450) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958095) (lf 101164465651724) (lf 1958095) (lf 1958095))) (node (node (lf 1155085) (lf 15301640203) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 7822320301741961707564) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 134700912476192) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933496) (lf 738672806958759958) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 136347495612468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 6493920521460625080328) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 909815091028377632) (lf 3195163) (lf 3195163))) (node (node (lf 87971266199692) (lf 1053952271081603096) (lf 87971266199692) (lf 87971266199692)) (node (lf 13624713411) (lf 1026926274868330560) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 882806691161735176) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 1044953873154637912) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 105562176487435) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 136352864600136) (lf 127005875298467) (lf 127005875298467)) (node (lf 1605772) (lf 1103472077786349576) (lf 1605772) (lf 1605772)) (node (lf 974931) (lf 7969714097152671875092) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 109960223064116) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 8265123224305089069100) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511405016791359471638) (lf 1103478677137915946) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16510599358) (lf 882787995034877974) (lf 16510599358) (lf 16510599358))) (node (node (lf 30238247673875) (lf 12214255640) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559213) (lf 8412616117599299239990) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 7231799291609604079624) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 101166076182564) (lf 3326247) (lf 3326247))) (node (node (lf 10805829787) (lf 1026943867054456856) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 1008916274136924232) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266394278) (lf 1071931485487415304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359063) (lf 127550328799302) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 109960223064088) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981793255562) (lf 136354072559706) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750363153) (lf 1103469879031496716) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 972878684514615316) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 981884783385329718) (lf 1695919) (lf 1695919)) (node (lf 3557187603) (lf 1026920777309929524) (lf 3557187603) (lf 3557187603)) (node (lf 48933972287513) (lf 122058139721822) (lf 48933972287513) (lf 48933972287513)) (node (lf 3547567) (lf 765696604417376282) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 94563771711512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575583) (lf 1026926274868150330) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 7010483398720960593928) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 101166210482214) (lf 3375413) (lf 3375413))) (node (node (lf 10625756950164884619280) (lf 125355869110316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217821735768159698950) (lf 9150639012831959007304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 828743704692031500) (lf 16712016101) (lf 16712016101)) (lf 3391845)))) (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 1117012562409111638) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 720652911562194956) (lf 7315693613) (lf 7315693613))) (node (node (lf 109960357789828) (lf 12886007872) (lf 109960357789828) (lf 109960357789828)) (node (lf 846773498580123812) (lf 8633895976193365557292) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 51133264076869) (lf 134700241305622) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 6125039690877872898070) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 981890280943468608) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1008916274136809524) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 6124949611188743929864) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 101165807747104) (lf 3227925) (lf 3227925))) (node (node (lf 14698111123) (lf 5771837464) (lf 14698111123) (lf 14698111123)) (node (lf 869299194305118368) (lf 1035953265466703930) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930162274341) (lf 7969741112153366380552) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506497) (lf 972881985465417790) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 123158187999296) (lf 125355869642914) (lf 125355869642914)) (node (lf 15772278987) (lf 8486529217773582450784) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 1044912086343794700) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611021453) (lf 16644104312) (lf 11611021453) (lf 11611021453)) (node (lf 11879702699) (lf 8412616112101741101100) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070629994644) (lf 1103486373316771876) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007675) (lf 747680006884605974) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 126452897726550) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 1117012562409111604) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 666607516339306504) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 6272640672762163413028) (lf 3178785) (lf 3178785))) (node (node (lf 103364831641740) (lf 1008922871206674456) (lf 103364831641740) (lf 103364831641740)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 972878683709308936) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260747) (lf 1044939574134489150) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483200005) (lf 123154362793995) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 125358553464916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 101164197568520) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 738671708118220820) (lf 1007667) (lf 1007667))) (node (node (lf 1187975) (lf 119855827861556) (lf 1187975) (lf 1187975)) (node (lf 1369129474381414416) (lf 9150566939844758159404) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 66526426882133) (lf 1103486374122078256) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 1044917583901933590) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 14227767320) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 9150539923744552026166) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 8191029983444245594120) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 1071957877390688292) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 1117018059967332376) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 1117002666804428872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 1044909887320621064) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 999917870841004112) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 9328836632) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 136354475212896) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 1103500665357533196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991349) (lf 855765298430066708) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 1026920777309929483) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 5771837492) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1103509464806129726) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 972878684917268506) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 1053936877918584856) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 981894675969933370) (lf 1581121) (lf 1581121)) (node (lf 106993846205060452603936802) (lf 720650712538939400) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522869) (lf 1071957877524906022) (lf 3522869) (lf 3522869))) (node (node (lf 12953329809) (lf 12214255668) (lf 12953329809) (lf 12953329809)) (node (lf 57729259987013) (lf 1035944469373567060) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227)) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 13422362682) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 1117015860944044118) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648378493358686254) (lf 828753600296828940) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 106507) (lf 14228185172) (lf 106507) (lf 106507)) (node (lf 846773498580074636) (lf 1026915279751823404) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 102762974726248130400632900) (lf 1103509462121775126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 720658408449245206) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 109960223178824) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 116554004594740) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 630578719320277000) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227927) (lf 1071957877122252832) (lf 3227927) (lf 3227927))) (node (node (lf 12684894363) (lf 105558888153112) (lf 12684894363) (lf 12684894363)) (node (lf 4765294659) (lf 8043681241621995257920) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 828755799051681800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195205) (lf 12348686406) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 136352327729216) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314800843) (lf 9150639026026098540640) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040927409) (lf 675621313334919188) (lf 16040927409) (lf 16040927409))) (node (node (lf 1155205) (lf 94563771711499) (lf 1155205) (lf 1155205)) (node (lf 11745452199) (lf 954857684774584364) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 1103503965503078436) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007229) (lf 855785094336987158) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122323) (lf 1026943867054456839) (lf 46732801122323) (lf 46732801122323)) (node (lf 16644513974) (lf 1117018059967332404) (lf 16644513974) (lf 16644513974)) (node (lf 52232909938767) (lf 8191020976244990836744) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326241) (lf 828755800930730020) (lf 3326241) (lf 3326241))) (node (node (lf 4228128799) (lf 1117009263874179096) (lf 4228128799) (lf 4228128799)) (node (lf 11953940559313576148996) (lf 8634103152771341254720) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 65427854647335) (lf 882780298453483528) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244369) (lf 999906875724578884) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 1138712) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 14630469718) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1103492968507588616) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 828755799856988180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302667) (lf 126452897726516) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 8486529189186280128556) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 1103503966308384816) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 6272613645666841002010) (lf 3260675) (lf 3260675))) (node (node (lf 84023517438318590189256710) (lf 15301640216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211743) (lf 1116992771199778870) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517664) (lf 693629114103578632) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 972867685371740196) (lf 3440941) (lf 3440941))) (node (node (lf 14966579351) (lf 100067101294636) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 8634058121173113978952) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 8560289124092278980616) (lf 66527500755017) (lf 66527500755017)) (lf 3342687))) (node (node (node (lf 1237127) (lf 125351036649483) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 128658296356966) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107603027) (lf 134702523645972) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 81369229738004) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 109960223064122) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 128649974464564) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930389) (lf 1103512763743715396) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 738678305187987488) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233365) (lf 116553870114840) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926222913568) (lf 116554004594746) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 6125057697579801018376) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 972868784883367974) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453079184) (lf 14227767348) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453641) (lf 8486484175180238897236) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 8559955859918876213260) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3228009)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 15301640250) (lf 55528894275619) (lf 55528894275619)) (node (lf 118760746287240) (lf 1117021358502264918) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040943823) (lf 7969759128750899150860) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155211) (lf 14630838362) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 8043645201829859950636) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 1103472079396962336) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988130267224) (lf 8560009908611962896406) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10134659219) (lf 1117002667811340360) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1035944469373550644) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244874) (lf 5534689829625983565832) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424537) (lf 87966299504672) (lf 3424537) (lf 3424537))) (node (node (lf 10805747853) (lf 109956934729752) (lf 10805747853) (lf 10805747853)) (node (lf 5033746499) (lf 8412670166292385923136) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 792708306576998408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 130854232637510) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 94567060045835) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 123158724870216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13557596300) (lf 666607519896076296) (lf 13557596300) (lf 13557596300)) (node (lf 15973810352) (lf 828747003763834900) (lf 15973810352) (lf 15973810352))) (node (node (lf 253963) (lf 9060171828) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907479) (lf 134701315047462) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577716415) (lf 972878684648833046) (lf 16577716415) (lf 16577716415))) (node (node (lf 10182981044251920580612) (lf 1117018060974129252) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957909034) (lf 1116992771199549494) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321375) (lf 6051207670890045292552) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 792723699068698660) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 126450683002904) (lf 6375596059) (lf 6375596059)) (node (lf 14295834821) (lf 8412670170690432434248) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 74772159971336) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391829) (lf 1044942872669454404) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 100064618266648) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 16643981398) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 1103500665089097736) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 882806691967041556) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 900819990092513334) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 9150638997438796218412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 134703731900490) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 6494019610548032061466) (lf 3326211) (lf 3326211))) (node (node (lf 819742003734659206) (lf 94561490010136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893667069982) (lf 8486529194683838267446) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101313240) (lf 6051252706886319079432) (lf 15101313240) (lf 15101313240)) (node (lf 3211569) (lf 855785095410728998) (lf 3211569) (lf 3211569))) (node (node (lf 53328528744465) (lf 116559775957036) (lf 53328528744465) (lf 53328528744465)) (node (lf 98530627489893313900199942) (lf 9150593976835685220424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 6051198665889813790732) (lf 15638257893) (lf 15638257893)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 11543830572) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511147) (lf 900814488306352172) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698586323) (lf 720658411603361814) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 1071938082557181972) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 5771837451) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 105558888153140) (lf 34638307680295) (lf 34638307680295)) (node (lf 123159866671304) (lf 134706147213382) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162383) (lf 8191102054232423186464) (lf 3162383) (lf 3162383))) (node (node (lf 10330573015638421454856) (lf 136347495333912) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115691389105) (lf 123151745466426) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 738665110377365512) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 101166881488944) (lf 3522875) (lf 3522875))) (node (node (lf 6644080675) (lf 15435874356) (lf 6644080675) (lf 6644080675)) (node (lf 48933703852101) (lf 9150593983432754987092) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 6272568601973985820684) (lf 131407411765419) (lf 131407411765419)) (lf 3441003))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 116560447045686) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 9150621005030519259220) (lf 57730333810761) (lf 57730333810761)) (node (lf 129207784521898) (lf 7453178237092054122508) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 79174032212100) (lf 12214255627) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511141) (lf 7379517379178834346028) (lf 103915728511141) (lf 103915728511141)) (node (lf 981901281160872082) (lf 134702523662358) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986667575) (lf 1071938082557263892) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 900825487650652224) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 954873077803057204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 792721500716531744) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 1053942375476805656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557105825) (lf 1026943867054456890) (lf 106115557105825) (lf 106115557105825)) (node (lf 55531981545509) (lf 828753600028393480) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375425) (lf 972874282441506864) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 116561118134336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175328513094792527882) (lf 8634103167064992415834) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1958063) (lf 972878683977744396) (lf 1958063) (lf 1958063))) (node (node (lf 9887652990688889487364) (lf 15301959780) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 900814489246040108) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109380) (lf 1103475378200330276) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1121531563521802424) (lf 738672807629848598) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 1117009264881107028) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1008926169741606964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 828743704423596040) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 972865486348484640) (lf 3244315) (lf 3244315))) (node (node (lf 103364831690900) (lf 1117002666804314136) (lf 103364831690900) (lf 103364831690900)) (node (lf 14161584323) (lf 1116998268757917760) (lf 14161584323) (lf 14161584323)) (node (lf 1099005867796758692) (lf 101164197134344) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457353) (lf 1071975470918910040) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 109960223064075) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 14227783764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1103473177297993736) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 8191075026037589147668) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 109955995041803) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 8412697176895033917484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 134702523826218) (lf 1777753) (lf 1777753)) (node (lf 15973728446) (lf 882787995705966614) (lf 15973728446) (lf 15973728446))) (node (node (lf 47830433718291) (lf 475160) (lf 47830433718291) (lf 47830433718291)) (node (lf 1581245) (lf 9150485880549023481910) (lf 1581245) (lf 1581245)) (node (lf 53332690051153) (lf 675614715594063880) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162411) (lf 101166076264484) (lf 3162411) (lf 3162411))) (node (node (lf 10805829783) (lf 1035951066443415576) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 1026930672914841672) (lf 14295801989) (lf 14295801989)) (node (lf 1071984270166999206) (lf 909801896888844296) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490135) (lf 999917870841004102) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7231862348606289805445) (lf 116557292929048) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 125359358771296) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 134702523580428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 999900282278887444) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 1008906381149601846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 105557411708980) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 134705745166440) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 8191120065332397817882) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 1008900880973791256) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292335) (lf 1116998268757737530) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 7231844327605877866504) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 972878685722574886) (lf 3391797) (lf 3391797))) (node (node (lf 87046201075363972919787536) (lf 126455380754476) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 981901273039814740) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 7010429357724455305228) (lf 15638241481) (lf 15638241481)) (lf 3424613)))) (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 128655075131446) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527527676485877828) (lf 1026943867054456918) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 828752500785184780) (lf 1957999) (lf 1957999))) (node (node (lf 109960827576454) (lf 12885426187) (lf 109960827576454) (lf 109960827576454)) (node (lf 792728653582860428) (lf 864785690750566444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133264076821) (lf 134700241387542) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023655) (lf 6493974572352735019030) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 1026926277217255488) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1026930672914726964) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 6272523563778688778248) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277077) (lf 101165807829024) (lf 3277077) (lf 3277077))) (node (node (lf 981871590588432522) (lf 123151745237016) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 869299194305052832) (lf 1053967664244621370) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 107598678076773038304280644) (lf 8191102041038283653128) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 1071961177267748926) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 125357211287616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504387) (lf 8634103170363527299168) (lf 14698504387) (lf 14698504387)) (node (lf 16040943791) (lf 972854491232206860) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187981) (lf 16643981323) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 8486403088396713525292) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 134701180829732) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007725) (lf 6494019608349008805910) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 136348502523990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 1026943867054456884) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034767) (lf 7453151213295266594824) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 828753601907441700) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 1026937269984591896) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8634085138372831739968) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 999900281473581064) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 972881979022901310) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 126452897726475) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 126458065109076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 1103486371437723656) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 828753600833699860) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 119852807651339) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 8412724198492798189612) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603545) (lf 134701986136112) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 972859988790345750) (lf 3219847) (lf 3219847))) (node (node (lf 47832446984211) (lf 704536) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356244527) (lf 1008906378532274230) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332689952801) (lf 8559964864919107715080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 90165322760228) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 1117019159478976536) (lf 12819095707) (lf 12819095707)) (node (lf 47833655337027) (lf 8265123239698251857992) (lf 47833655337027) (lf 47833655337027)) (node (lf 1908841) (lf 8191327221019652587528) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 1044953867785797712) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 119855827861528) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 126459138850916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791027728) (lf 1103503963892465676) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 958565) (lf 882786895523250196) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 100067571941522) (lf 119852807700532) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426767385) (lf 134703328313412) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 972862187813519386) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 1116987273641295896) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356162593) (lf 1008916274136809530) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 7969714090555602108424) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 91264834388006) (lf 3359031) (lf 3359031))) (node (node (lf 15100813457) (lf 475188) (lf 15100813457) (lf 15100813457)) (node (lf 40136939708425) (lf 1053958868151484500) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 666609716033650700) (lf 61030076604459) (lf 61030076604459)) (lf 3359079)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 14227767354) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595131529) (lf 1035953265466703958) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503516619794991923246) (lf 747674508655378444) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 221195) (lf 14227767307) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1053936877918699564) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 134702523695130) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 720658409120333846) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422740499) (lf 109960491614280) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841255) (lf 981901273039798324) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 630578719991365640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 882793492593016864) (lf 3277079) (lf 3277079))) (node (node (lf 10403094669) (lf 1026926274868150296) (lf 10403094669) (lf 10403094669)) (node (lf 5033730115) (lf 8412616123096857378880) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 765686708141637640) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227973) (lf 118759604551750) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 116561655005256) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 9150639028225121796196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1949928) (lf 7969669061156398088212) (lf 1949928) (lf 1949928))) (node (node (lf 1417357) (lf 981879282806915083) (lf 1417357) (lf 1417357)) (node (lf 12819226795) (lf 8043735273822407524396) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 1103478676869480486) (lf 47834326425623) (lf 47834326425623)) (node (lf 1999036) (lf 882806692101259286) (lf 1999036) (lf 1999036))) (node (node (lf 29138736029701) (lf 1035951068658057312) (lf 29138736029701) (lf 29138736029701)) (node (lf 136352328261814) (lf 1117019159478976564) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393756454942) (lf 8559955857719852957704) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 765702101304426532) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 119852807929880) (lf 6375612447) (lf 6375612447)) (node (lf 14295802051) (lf 954873077937373256) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798918) (lf 882780299124572168) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293521) (lf 1044942872669372484) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074084997) (lf 94567060045848) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 15033172054) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 74774643081224) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 828759098391920660) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 136348502523956) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 8634103141776224976940) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882121) (lf 134702926594110) (lf 66526426882121) (lf 66526426882121)) (node (lf 3285391) (lf 720660607472500762) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279848181766) (lf 15435874328) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576148527) (lf 8412697182392592056374) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738332016672) (lf 693629114774667272) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457325) (lf 8781695104366632828964) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 11543199788) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 9150566955237920948296) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 5534689831825006821388) (lf 66527500738633) (lf 66527500738633)) (lf 3408225))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 136354877866086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107619411) (lf 1103489670777962516) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 972858889278636052) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 109955995090955) (lf 5435957257) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 136347495383092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136903762026697) (lf 16442327110) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 5771788312) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691421881) (lf 1026937269984591930) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772475619) (lf 6272631650169745866760) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 8191327237512327004198) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 14630469684) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 9150566961834990714964) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176132714901618730) (lf 8781316788803793485836) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 15435874362) (lf 29140078338053) (lf 29140078338053)) (node (lf 127556839309448) (lf 8412724223781565628506) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943791) (lf 828759097855049740) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 14630871130) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8412580083304722071596) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 134702523744288) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775325369) (lf 8781370837496880168982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 1117002668079775816) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 1117009263874179124) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244826) (lf 5903624711100845686792) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490073) (lf 972865486348402720) (lf 3490073) (lf 3490073))) (node (node (lf 12684894357) (lf 1008916274136809496) (lf 12684894357) (lf 12684894357)) (node (lf 5570617411) (lf 8634031095177303195712) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867797004484) (lf 7969786148149640167432) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3227975) (lf 972888582535184458) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 9060122635) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 125357748158536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13557596300) (lf 1103464381204840456) (lf 13557596300) (lf 13557596300)) (node (lf 1900720) (lf 828750302298767380) (lf 1900720) (lf 1900720))) (node (node (lf 385035) (lf 3892740107) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1008900880974135340) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 134701315129382) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040845503) (lf 999900282413105174) (lf 16040845503) (lf 16040845503))) (node (node (lf 14295408787) (lf 1117019160485757030) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957909018) (lf 8043645207327418089526) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070927) (lf 6124994647185017716744) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 792723699739787300) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 128649974693912) (lf 4228112407) (lf 4228112407)) (node (lf 15369576645) (lf 8486457146985404858440) (lf 15369576645) (lf 15369576645)) (node (lf 131407143526567) (lf 972852292208869384) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 8560262135479863541828) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 9060171800) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 123159932829786) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 1103503963624030216) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 101165002440724) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 954863185621057590) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 900819985864507444) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 16443179088) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935))) (node (node (lf 86871553228934) (lf 94561892663320) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732412989545260630046) (lf 8634103147273783115830) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101313184) (lf 6125039683181291503624) (lf 15101313184) (lf 15101313184)) (node (lf 3244337) (lf 882806693175001126) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293657) (lf 11543429164) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 8486529204579442917448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 6124985642184786214924) (lf 128108608659657) (lf 128108608659657)) (lf 3539297))) (node (node (node (lf 9739988966106397196292) (lf 11543863340) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 94563771777068) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 720658412006014998) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 909808493958610964) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 125351036928011) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 981890277923356724) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007636) (lf 134704670638160) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211535) (lf 828755800662294560) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421438472) (lf 900819985864507416) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691389089) (lf 125351037157434) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 738665111048454152) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 972878686393663536) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 15704342580) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 8486529211176512684116) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207851638955) (lf 6493929530858903093260) (lf 129207851638955) (lf 129207851638955)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 123157516910646) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 9150639019429028773972) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742821) (lf 6272613637970259607564) (lf 7315742821) (lf 7315742821))) (node (node (lf 900799099506311300) (lf 1105978) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1103486372377247766) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 6272586621870053474326) (lf 2040055) (lf 2040055))) (node (node (lf 11879587985) (lf 954868683179196480) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 109956934729780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 5903588682303826657288) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178773) (lf 855785095008075808) (lf 3178773) (lf 3178773))) (node (node (lf 10671579283) (lf 1116992771199516696) (lf 10671579283) (lf 10671579283)) (node (lf 106115288670369) (lf 1035951066443415610) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930430971941) (lf 747672309632122888) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408193) (lf 104465953243198) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 12885606464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 9150612001129799385178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 855760899712466956) (lf 16040943847) (lf 16040943847))) (node (node (lf 1206973497100812292) (lf 15436144742) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468967) (lf 8043681230626878980140) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109332) (lf 1103478676735262756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1007723) (lf 828753600967917590) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 123154362794070) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1026940568519524404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 7010429355525432049672) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 1044923081460154400) (lf 3277083) (lf 3277083))) (node (node (lf 103364831690892) (lf 116554004594712) (lf 103364831690892) (lf 103364831690892)) (node (lf 15235326147) (lf 8412697187890150195264) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 909828288926007304) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 104458973921342) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 116557292929035) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 119860995244116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1103478674856214536) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 8560009907512451268628) (lf 1007715) (lf 1007715))) (node (node (lf 81605370723245044590002182) (lf 116557292929076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 8486484153190006341676) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287348821) (lf 1103509463463952426) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 82468741365782) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 12885426200) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548461) (lf 954863182332723254) (lf 1548461) (lf 1548461)) (node (lf 53332690051105) (lf 675614716265152520) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 972878685588357156) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 1053965465221333016) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 1035937872303800392) (lf 15369543813) (lf 15369543813)) (node (lf 1108013067185963174) (lf 972852292208951304) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3277145) (lf 1044953867785797702) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 116557561364504) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 126458870415456) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252492816) (lf 1103489670241091596) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1728691) (lf 1044936278552674324) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 1008906378532012043) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 109955995090996) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769417) (lf 134706147819630) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 101165405093914) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1026915279751708696) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 954873077803057210) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 720650711867850760) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 999900283486847014) (lf 3424565) (lf 3424565))) (node (node (lf 12953329823) (lf 128654404042796) (lf 12953329823) (lf 12953329823)) (node (lf 44535120453701) (lf 1008922871206690900) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016073) (lf 7231790286609372577804) (lf 16712016073) (lf 16712016073)) (lf 3457381)))) (node (node (node (node (lf 548871) (lf 3506547) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 136351656640566) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485861384) (lf 1035951066443415638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61030076833871) (lf 738667309400621068) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 109960827576452) (lf 13422878792) (lf 109960827576452) (lf 109960827576452)) (node (lf 846773498580123788) (lf 900814488306401324) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972254741) (lf 1103500666028621846) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023607) (lf 828750302432985110) (lf 2023607) (lf 2023607))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1035937872303685684) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 6493884492663606050824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162391) (lf 972878685319921696) (lf 3162391) (lf 3162391))) (node (node (lf 10805797013) (lf 136347495383064) (lf 10805797013) (lf 10805797013)) (node (lf 869299194036617376) (lf 1117021358502264890) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 107598678076773038304280612) (lf 8560036922513145774088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 107764488126532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 126456722931776) (lf 125355399856260) (lf 125355399856260)) (node (lf 15772246211) (lf 9150612004428334268512) (lf 15772246211) (lf 15772246211)) (node (lf 16040911055) (lf 828744804740546580) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611021453) (lf 16644137080) (lf 11611021453) (lf 11611021453)) (node (lf 12819243183) (lf 8633977040986658373676) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 134701180911652) (lf 52232775720983) (lf 52232775720983)) (node (lf 893021) (lf 792716002487304214) (lf 893021) (lf 893021))) (node (node (lf 1220629) (lf 136348770959446) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1035951066443415604) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001999) (lf 666607517010395144) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244321) (lf 747687702794911780) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 1035944469373550616) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 9150593972437638709312) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 855758700689211400) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 107757508804676) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 136348502523915) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 128657088397396) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1103489669972656136) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 747678906701889556) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 119856096297012) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 8634085127377715462188) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 134701986218032) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 1044917583902015510) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 14630469656) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356244511) (lf 1026920777310191670) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287299617) (lf 6272586614173472079880) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 972867685371658276) (lf 3375405) (lf 3375405))) (node (node (lf 14966579355) (lf 1117021358502264856) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 8412697192288196706376) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755045) (lf 8560262102494514708488) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 1071975465952673872) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 123154362794008) (lf 581639) (lf 581639)) (node (lf 59926672416805) (lf 128658162139236) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 1103464382010146836) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 882786896194338836) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 5435957261) (lf 5435957261)) (node (lf 29140480991253) (lf 123151745237044) (lf 29140480991253) (lf 29140480991253)) (node (lf 103971162662587912732344344) (lf 134703328395332) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293449) (lf 828752502127362080) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346057) (lf 3892740120) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028272) (lf 1026930672914726970) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 8191075019440519381000) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 972868784883286054) (lf 3522871) (lf 3522871))) (node (node (lf 15101075617) (lf 12885426228) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852103) (lf 1117009263874195540) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609034) (lf 7969660049559096819724) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 14630469690) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 1117018059967332438) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943847) (lf 828755799320117260) (lf 16040943847) (lf 16040943847))) (node (node (lf 352267) (lf 1106006) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1116987273641410604) (lf 3288719403) (lf 3288719403)) (node (lf 102762974708232082422267924) (lf 1103500666297057306) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264583272) (lf 7969714098252183502870) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570224147) (lf 1008916276754251848) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 1008922871206674484) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 7969624018563054534664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 882793493264105504) (lf 3293463) (lf 3293463))) (node (node (lf 12684845205) (lf 1116998268757737496) (lf 12684845205) (lf 12684845205)) (node (lf 5570601027) (lf 9150485886046581620800) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425541) (lf 7969759126551875895304) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260741) (lf 122058139484230) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 9059893259) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 13422477384) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713357) (lf 666607519493423112) (lf 13624713357) (lf 13624713357)) (node (lf 15973810352) (lf 8191029990041315360788) (lf 15973810352) (lf 15973810352))) (node (node (lf 139275) (lf 100064618266676) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 8412670155297269645356) (lf 16040452267) (lf 16040452267)) (node (lf 65427317907527) (lf 134702523793446) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577847519) (lf 101165136658454) (lf 16577847519) (lf 16577847519))) (node (node (lf 46732801155093) (lf 1117015862219309152) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644571321) (lf 900819985864540214) (lf 16644571321) (lf 16644571321)) (node (lf 15101321435) (lf 8781316786604770230280) (lf 15101321435) (lf 15101321435)) (node (lf 3227941) (lf 7969759141945038684196) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 123151745466392) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 8043735289215570313288) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 7969876220142187741192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 972885277557784644) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 94560952975371) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 15301640278) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 134699301863432) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 792714902975676436) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 100064618299446) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 9150611975841031946284) (lf 11879686289) (lf 11879686289)) (node (lf 48934106505241) (lf 134703329247300) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293443) (lf 6272640667264605274138) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279781031942) (lf 15704342552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96111964126363120197550110) (lf 9150566945342316298294) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944727638820388896) (lf 7969687068957837836296) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 828755801064947750) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 105564659515436) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 8412724213885960978504) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196222757368004680) (lf 5682263784414951669772) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440993))) (node (node (node (lf 1122313) (lf 136348502523928) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786243596) (lf 136355146301546) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839151171) (lf 81371712847892) (lf 5839151171) (lf 5839151171)) (node (lf 2007253) (lf 999880487445512212) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 116557292929082) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461588500) (lf 900825483422728244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136904298930377) (lf 134704670638150) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244301) (lf 747685503771656224) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233353) (lf 123151745187864) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691421873) (lf 1035944469373550650) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 6493992579054663139336) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 828759099868315690) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 15033172020) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 8412724220483030745172) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 5903633720499123699724) (lf 131407411962059) (lf 131407411962059)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 15704342586) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557845983368) (lf 8486511200076538052698) (lf 127557845983368) (lf 127557845983368)) (node (lf 1958119) (lf 7969786150348663422988) (lf 1958119) (lf 1958119))) (node (node (lf 1400971) (lf 15033491552) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8633941012189639344172) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 1103489671583268896) (lf 119311307530389) (lf 119311307530389)) (node (lf 136904835801273) (lf 6272631657866327261206) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013707411) (lf 116557292945492) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 123151745466420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 6051198663690790535176) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522841) (lf 999887084515278880) (lf 3522841) (lf 3522841))) (node (node (lf 12684894349) (lf 1026930672914726936) (lf 12684894349) (lf 12684894349)) (node (lf 6644359235) (lf 9150539929242110165056) (lf 6644359235) (lf 6644359235)) (node (lf 1099005867797004452) (lf 8191147077034557440008) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260743) (lf 118759604551760) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 100064618266635) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 126457259802696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1654924) (lf 1103466580228128776) (lf 1654924) (lf 1654924)) (node (lf 1007735) (lf 720657308937617428) (lf 1007735) (lf 1007735))) (node (node (lf 647179) (lf 105562176487476) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 1026915279752052780) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1103500667102363686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510730462) (lf 1044936278686892054) (lf 16510730462) (lf 16510730462))) (node (node (lf 14295408773) (lf 11543085080) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957843482) (lf 8412580088802280210486) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967070879) (lf 6493929528659879837704) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 7969786163542802956324) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 136347495612440) (lf 6375596055) (lf 6375596055)) (node (lf 13490495621) (lf 9150539933640156676168) (lf 13490495621) (lf 13490495621)) (node (lf 135805726941351) (lf 999873890375745544) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 118753162035270) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 3892510731) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438154) (lf 125358956118106) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040845519) (lf 666609718516678668) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 909828289731313684) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 100064618528822) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 100061329932340) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332377) (lf 134704671424600) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 765696603746287642) (lf 3449251) (lf 3449251))) (node (node (lf 100065692762246) (lf 900814488306286616) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575607) (lf 9150611981338590085174) (lf 12953575607) (lf 12953575607)) (node (lf 15101264032) (lf 6493974564656153624584) (lf 15101264032) (lf 15101264032)) (node (lf 3309873) (lf 101166210400294) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293649) (lf 119858310889516) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821732469624815622) (lf 8634103157169387765832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 6272559594774731063308) (lf 16712016103) (lf 16712016103)) (lf 3309923))) (node (node (node (lf 79791760533807327459983364) (lf 1105972) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 981879282806980652) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1103472078725873686) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 972858889278717972) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 126452897726522) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1008911876090232884) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204616) (lf 134705073340496) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244303) (lf 765699902281170976) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 954863182198259736) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 136347495612474) (lf 106115691323553) (lf 106115691323553)) (node (lf 8634112179769926238370) (lf 7969732104954111623176) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277119) (lf 96762392526896) (lf 3277119) (lf 3277119))) (node (node (lf 3422871587) (lf 16643981364) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 8634103163766457532500) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857656139978) (lf 675616914617319436) (lf 130857656139978) (lf 130857656139978)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 125356540198966) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 1026940568519524438) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 720652910891106316) (lf 7315742765) (lf 7315742765))) (node (node (lf 900799099506311300) (lf 475147) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511117) (lf 8412535047308448284716) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995625029) (lf 1103489670912180246) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 6051252714582900473878) (lf 16712130791) (lf 16712130791))) (node (node (lf 792721505079361672) (lf 105562176667712) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11437512780695877238806) (lf 981894675969933364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 6051162634893771505672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 882806692772347936) (lf 3195157) (lf 3195157))) (node (node (lf 14698143899) (lf 109955995090968) (lf 14698143899) (lf 14698143899)) (node (lf 869299194305118384) (lf 1117015860944044090) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139018789) (lf 747672310303211528) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 104465953325118) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 119859653066816) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698537163) (lf 9150639022727563657306) (lf 14698537163) (lf 14698537163)) (node (lf 131407411994831) (lf 972854491232124940) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1206988890464952330) (lf 15435874315) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 7449600047) (lf 8265042159511796252716) (lf 7449600047) (lf 7449600047)) (node (lf 1098995421161226388) (lf 134702523777060) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007707) (lf 747680006213517334) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 123151745466379) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1035947767908483124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7231790284410349322248) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 8191327234213792120864) (lf 3293467) (lf 3293467))) (node (node (lf 103364428988556) (lf 981901273039798296) (lf 103364428988556) (lf 103364428988556)) (node (lf 14161633475) (lf 9150566950839874437184) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 101164197216264) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 972881979022819390) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 9060401163) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 123159530176596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 134702523547656) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 828752501322055700) (lf 1007699) (lf 1007699))) (node (node (lf 1187979) (lf 9060401204) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430800) (lf 8634058105779951190060) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106603593) (lf 134702523875376) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 972859988790263830) (lf 3187075) (lf 3187075))) (node (node (lf 47830836387863) (lf 13422362648) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 8412670160794827784246) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 7969669054559328321544) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 999900283352629284) (lf 3244331) (lf 3244331))) (node (node (lf 14966595743) (lf 1117015860944044056) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1053952271081717832) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996326) (lf 999873890375827464) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359067) (lf 1044957166320730182) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 9060401176) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 128657893703776) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791076880) (lf 134699570298892) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1108019663920054450) (lf 1071957876316946452) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1140957193) (lf 1026920777309929479) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 116553870164020) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 1103500668712976446) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 101165405175834) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346069) (lf 1035922479140667416) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144030826654) (lf 109956934729786) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024067) (lf 7453205256490795139080) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 1044936279760633894) (lf 3473717) (lf 3473717))) (node (node (lf 15100813471) (lf 136350985551916) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964805) (lf 1026937269984608340) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020816129425608) (lf 666609715362562060) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3539315) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 12885426234) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906181) (lf 1053965465221333078) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503516619794991923246) (lf 7969732107153134878732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1138699) (lf 13422362635) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 981879282807029804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132995510293) (lf 1103503964563554326) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 7010483406417541988374) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 1116998269764829248) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 1117002666804314164) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 828739306377019400) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211543) (lf 999900283084193824) (lf 3211543) (lf 3211543))) (node (node (lf 10805797005) (lf 954868679756480536) (lf 10805797005) (lf 10805797005)) (node (lf 869298094524989600) (lf 900825484362317888) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 107598678058756990325784612) (lf 6494019600652427411464) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178821) (lf 107764488208452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 128655746220096) (lf 125355869642884) (lf 125355869642884)) (node (lf 15772377291) (lf 8634112177562782056544) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 675621312663830548) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988677) (lf 94561892663307) (lf 11610988677) (lf 11610988677)) (node (lf 16040468655) (lf 9150485875051465343020) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 1103500666968145956) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711434936395595868) (lf 792716003158392854) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 29138736029715) (lf 1117012563684425818) (lf 29138736029715) (lf 29138736029715)) (node (lf 136352328261814) (lf 1117015860944044084) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001951) (lf 7969660047360073564168) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 8560036937906308562980) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 1053958868151468056) (lf 2214846487) (lf 2214846487)) (node (lf 11953868501719538221060) (lf 8486529200181396406336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808136231) (lf 7969849198544423469064) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 972885277557702724) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 1105944) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 134699301781512) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 747678907372978196) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 125351036878859) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 9150593961442522431532) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769431) (lf 1103500667773452336) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 8191327228716233981974) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 15033171992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356211759) (lf 1053942375477067830) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600517712) (lf 828747002958528520) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 1044925280483328036) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 11543150636) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 8486484168583169130568) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 8781623031379431981064) (lf 57731273498697) (lf 57731273498697)) (lf 3318163))) (node (node (node (lf 1122439) (lf 125353386082328) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292772) (lf 136354743648356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 1103472078591655956) (lf 5839167571) (lf 5839167571)) (node (lf 958517) (lf 909808493555925012) (lf 958517) (lf 958517))) (node (node (lf 2214731785) (lf 105562176487482) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703204) (lf 125351036928052) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709622493385) (lf 1103500669115629636) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 738678304516898848) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 109955995041816) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 1117002666804314170) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 8560009900915381501960) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 1044926379994955814) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454609) (lf 13422362676) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874311) (lf 8412697198885266473044) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609002) (lf 8191020978444014092300) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 15033172026) (lf 29140078338083) (lf 29140078338083)) (node (lf 127557845983428) (lf 1117019159478976598) (lf 127557845983428) (lf 127557845983428)) (node (lf 1958123) (lf 7453250294686092181516) (lf 1958123) (lf 1958123))) (node (node (lf 614411) (lf 704523) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 7379562415175108132908) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 1103509462390210586) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 8191075027137100775446) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5570256915) (lf 1026930675532202056) (lf 5570256915) (lf 5570256915)) (node (lf 105015642742935) (lf 1026937269984591924) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 8559919828922833928200) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 8191237162221244547104) (lf 3326231) (lf 3326231))) (node (node (lf 12684845197) (lf 954873077803057176) (lf 12684845197) (lf 12684845197)) (node (lf 6644342851) (lf 954868679890862144) (lf 6644342851) (lf 6644342851)) (node (lf 125909316706469) (lf 8560054936911655288840) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 127555697705030) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 1105931) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 119860189937736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1654980) (lf 1103463281693196296) (lf 1654980) (lf 1654980)) (node (lf 1949872) (lf 8559964871516177481748) (lf 1949872) (lf 1949872))) (node (node (lf 385041) (lf 100059182432267) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 8634031084182186917932) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 1103486373450989606) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577847487) (lf 101165136740374) (lf 16577847487) (lf 16577847487))) (node (node (lf 46732801122309) (lf 1035953267681312868) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 1026920777309962294) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 5903633718300100444168) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 828759099465662500) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 125351037157400) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 8265096218100487585864) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643239) (lf 8560172030501967134728) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375445) (lf 999906875724660804) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 9060122648) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 15435874390) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 74775045734408) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 792714903646765076) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 864791193073483830) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 8634112148975479734316) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882073) (lf 16443179078) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 16643981336) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732417495893935505438) (lf 8412724203990356328502) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025179297) (lf 8191047997842755108872) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 828759099599880230) (lf 3178801) (lf 3178801))) (node (node (lf 53328528793625) (lf 109962706092076) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687948871) (lf 8634085142770878251080) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621353597059760200) (lf 5903624713299868942348) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3490145))) (node (node (node (lf 40133852209157) (lf 136348770959384) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 864785690750517292) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 81372115501076) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 1044916484390305812) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 9060401210) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 954868679756480564) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554312) (lf 134705073340486) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 747685504442744864) (lf 3326221) (lf 3326221))) (node (node (lf 10330573015638421454868) (lf 125351036878872) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691421857) (lf 1117009263874179130) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 828752500516749320) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 7969786166841337839658) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 15301640244) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 8486511196778003169364) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411962027) (lf 6051207673089068548108) (lf 131407411962027) (lf 131407411962027)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 55528357404677) (lf 16643981370) (lf 55528357404677) (lf 55528357404677)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 101164465569804) (lf 16040911055) (lf 16040911055))) (node (node (lf 1663115) (lf 15301927012) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 9150449846254446313516) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 134700912394272) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521933528) (lf 6493992586751244533782) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161191059) (lf 1008922873824018516) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 125351037157428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 6124985639985762959368) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 1044923081460072480) (lf 3162395) (lf 3162395))) (node (node (lf 12684796045) (lf 1035937872303685656) (lf 12684796045) (lf 12684796045)) (node (lf 6644392003) (lf 1008911876090413120) (lf 6644392003) (lf 6644392003)) (node (lf 9003056068993060733092) (lf 855785093397463048) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293511) (lf 999917876880851032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 9060171787) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360931) (lf 128656283091016) (lf 100617059360931) (lf 100617059360931)) (node (lf 13557596300) (lf 1103469878763061256) (lf 13557596300) (lf 13557596300)) (node (lf 974947) (lf 720657309608706068) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 105562444922932) (lf 385055) (lf 385055)) (node (lf 35737416622125) (lf 1116987273641639980) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 1103503965637296166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510730430) (lf 1071957876451164182) (lf 16510730430) (lf 16510730430))) (node (node (lf 116558232961156) (lf 426008) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 900819986804178998) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008928926708908190) (lf 828744803935240200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 882806693040783396) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1117012562409111576) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 981894675970048072) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365787996386) (lf 1044909887320539144) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3539285) (lf 122052099571782) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 105562176487448) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 126458467762266) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 1103463281961631756) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 101165002522644) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 100061329932299) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 981884780365135924) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 134705074077790) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 7453250302382673575962) (lf 3514795) (lf 3514795))) (node (node (lf 100066162565254) (lf 954857684640038936) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953575599) (lf 105558888153146) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 909828290939273254) (lf 3326257) (lf 3326257))) (node (node (lf 10625612834976808763408) (lf 123156845821996) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 6493920523659648335884) (lf 15638257865) (lf 15638257865)) (lf 3375461))) (node (node (node (lf 9740205138888510980100) (lf 425995) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1026915279751774252) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1103473178237517846) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 999880487445594132) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 128649974464523) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 1026926274868150324) (lf 65425170161703) (lf 65425170161703)) (node (lf 136354476007624) (lf 1103509466550960216) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260687) (lf 828759099197227040) (lf 3260687) (lf 3260687))) (node (node (lf 10404224882845061103626) (lf 100061329932312) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115557171377) (lf 1026940568519524410) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 8191093033839028895752) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 972874282441424944) (lf 3309887) (lf 3309887))) (node (node (lf 6644097059) (lf 12214288438) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857656139946) (lf 675616915288408076) (lf 130857656139946) (lf 130857656139946)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p30694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf4374807e8e071c0c062512f89421402896c06702d20542895c5eb084944a617b82429fe7152c7f94797a0c61e5a893c6e90f6144961fb86cf80ce1b3a891c6f9018942168428236a2431a74197480990522024328511f8a8211a2864c0ef21914476033803f00f5446e169838aa2331ba43ad408180ce020288bc03b014544560b480ef052e4252889c36b058d44462a58468a12b019c85b87cf0e7e08d400a8007212942de03386ed0e2a42da853d0a704751df63ff877ca21f42bc39146cb8036031436586c88e931f3c3a4510d8232442a0aec07102b9442e03881d102b50d560db809306a94416038811922091e4e4088792a21308a411682030519441e03891058386056a3d0c7810f411c9e193833086ab0d540bf877f0f9e1c9a36dc6db0189440e1018226a2031bec06246d3866e0314369817ea1ff0e1419a4ff3818a11a47f986f8a1fb0abc31950fba1c20dc287cc0ff05b143de86581dea143080485050e982d243a2879c06701ce43ca87ac691066943ce051807d21e31ba437a50ef8222053a128c33704a1143629084730a52143283cc07320f143b6059828ea1d70254128477190521dc2874c06701de06bc0ef814f215e1cb2873c06f00a241d2872c7b50f021bda871c0ff050a0b62870c8170f0d437e3e786d4a1bb1a5486dc6af102a20a441350d980e204640ae46df8dbe1ef283cc2ab20f11f2641487c8902f206440b50d78e0203123dcc8290f711dbe33782df05e11b8e1b686e30edd435616f82eea1a717347ef50d18cd20b7c19d876f1066204c34a50c58cde4312843c071039e421a862c2df2189433e15e86368e8b031436587448e8720843a1501f80a6407a39dc8110e7543360e7830d02bd432e39686e990221ba20afc07102bd42fe03590bea19305a40ef50c780d203148568154a18b0bbc827833aa18720cc3b750c1874211023acc66f05de419c34a46f38de61d6416250bf807a01ea85cc8230de541f683e82c49fcb19443578fe5100d423e328908f0fbd42ae4118744a14f42ac39d473780d642e236dc6f910421bc236bc7a1018a1b6c38146c78e6e1cfc36386d70dca1e7c853479b8dfa0312367c0c50df21bf436386cf0dca1e6c853d0a700fd42f6408879aa1771cfc3e7879ea17307ec11b50b780f600140a750b581460b0c379875990461d62859c051010542c685680c4a15342a406250af90221c42856c7112157204437e50a98dfe404c0a7475d8dae1d72853c00907b51c36410870ca14b01a401f80ef02d2428e03d907b818a41ec37250a1856e01cc18582428e4b1ffc392509f843a29b2848d0910e6d42760da814ea137208439b472190461c823d4c8210f2d1b4e39086cb90461bea006c1810e421c9436586d30df61ea4062800d0841426639481e0a11b4234380509781960b6239ec0fb01051c4e38987ff0e7942560a7807b21271c34848c8210dc91c1e4118706a11f20cc403422f813a08ba806c09f2019423611a908b8dae1cfa844c04f01051fde41487f6a10f0c340ac50858e7e031436b8700845f0acc12e42298452008c1175083882202220c5c09b031542060fd8234831704840c5507f858641f6062875720f7208437c50798402090a044c06f011141de250813e904b209435750758202020a839c09b031541c630e86be8edb19d41dc84a28dc31b843b6504fa09e1dba106c20b041a199a818c34320611b7e36f881ca0df0d0c836c6750d6541ae0558440a0d319e42e88692a08b41143b75067902a1d8e41487628dbb205c36e878706d9419615e836ca0c71b1c830c7ad08c9417e33f83d309794176344867106521a8a821c6712085416e10380368dc71b8c3c1505983b60dba82bc36f060a41563c1876b90661daa829c7b910521f4a828c1db12c91d963b2836f0dba1e1a827c8330ec1403e357900f0ec91a5e3348696a09b19c4359504b82920c12405c80b0ca11eee40c87baa0931a1435f471b8dbe1c6a823c7b70f8f20cc3e350459066204a821c5dd0d3d410608282d8a07f19c42f2869ea07b07b42ae503b8f6e1f0641987c0a07340d4333503790321d92167c2d7059e038a81ac031006615f2819c211056a096a818c1e901560692817c68309a2052425f502d8caa3fa2815c2b304b140a6158825aa04f0f0421b5025885e10da2cdc6730b35408e33684c708de124213ec20304fa0962810c06f0206020a80fc06f082a022280ed01d1b8a0fbc6dd501d880637241f98db8a0371cdc4108756a033032c067853ea02f0d04359440388060fb46df408580de040404250158f3a404e3ff8712a0231abc3f1900f903220aa103c205040e199a806c459086500061f68000a0171a7428050098c6618ec157900788ba038a802c11f0905400e0e3853ea00304047ffc06f01053ff6080806f082202127fdc6710d0a1a8a7fcc06f0206021a7fbc06f0826021a000c44700120004255854707b23fd623187971fe720843d64ff18d5e0db441388290f093fbe32b8fed868a1aca7f5c6571fd30d0c3594fe78a161abc3e38fe5906620927f1c2b504b93f8610482589fbf19a434a858d1fbb20543f0c8290fc13f6e334867b09ae1a5a7ecc6690cfa1a5a7ebc47b08fa00da7eac6690d2e190c1774fd38d520b8c1a483389fa30824158824a9f9f1484353852908e6142a349c6690d25) (ReplayFast.packedGroup 6 0x1c48ac51aba22601f28d4c6f10149469e0e98366a34b0a1c359500783a6401a3a3c1f704a61d1c11251a387220f6230cc61901c53f8e0378fe2a3430d14147472b814a42e4395519f87221b228cec23700320f6a803c2bb200d466e38486f4a3331bd4052519785be0ce28cad0d5209e0ce28c9c54d03c10cb617b832ca31f1f6438186e50f42463a235d12708d5464634e84fca31f01fc8c6c00907b1462e25b8154a1331f6484c5189891a04e28c3c151221e06028bbd17706cd461638586d0a3070bdc1b351818eba0b1a8bfd17b21a945f6374807ea25b03c4202912ca2f71b643b051798f420f6a8bbc2bb0d7945d62d5917387220f6a8b8c37b065545be2d583dea2db16641e447dd8f861f728aec1cf02bd452e1b48366a27744ec03f51438d5e1e2c1b743a5874a0e8c333513983721f62899c07b21264272896c44b08c944ae3b587608e8f1cd43a3512383361aca88bc0511ffd42ce14b80eb81d6011413590b2a22b04640ad51138dce42e405246f38de6028a888c73b046943ce0cf86b2a1a305a484e50c587c613fa192c19d0d650c7618e865f064942ee85d83da8dfb01cc37e50b588ae1842006c097001942ce04890b48db7024436d508580d64212853c06b214d429633e90d0a03b0a5c8994833889a452a363c06d0d8d20c60d790a484a30254128482f88924442416c299222520ae04b912a90530a8c8a14823812243ca410c5cb203920660d7915c902306bc896480f835e4452405c44722712016048911690071aa48624403880a100a03fc06700fd01ee033807a80fb019c03e45f38d4a17ca2f8c6a50be117be35285ee8bdb1a942f645118d4e1442285c6a70a15163e335858e8b2319ac2c8417f812605fa11ac06b0469094e04a82528303024c0c041838126060a1eec06d07b90f6e03683da814702440514423812e108a1ecc06d07b10f8603683e087bf01b41ef423980d608e211ec06b047908de0358236847701ac11d415580d205520a8c06902a1054e0348152829f01a40a74421812e1082052c0910149029e04880a685e719bc17942f18cde0bc217ac66f05e912563368494893319b424c44978cda125a249c66d09250bbe33782ee84ab025412a4425812e109234ac6690d290ce635483388a1f1a9c287433f8d520cfa19ec6a906790cee354833a8d3319a434c44918cda12422c9c66b0b25162e335858a8b1b19ac2c6480180e242ca3fec81910151c6640c87188fc720643f147fb9052203a3a7c8290e9d1b3640886cc8fe320443f8473590221cd2384c8110e111f6641091228d8b2084362478d90421ff23c5c78d0f151de63c687788ed31e343b447558f1a1d5238ec78d0e391f5e3ec87d68f971f643e547c38fb21f0a3dec7d90f791fd640287fa8fdf20143f747a3900a1e8a3f2c8050fc91b6641986d88fd720cc3fa47d190661faa3c0c78110051f3e3c087d08f6b1e043da45698f9e15a23ffc7cf10011fce3e787f28f9b1ffc3e647c58ffe1f12397c7ff0e5d1b2641186c88f23208c3c8473390461cca357c8310d5d209e41786ae901f209c357480d905a1aba403c82b0d5d194640786508fbb203432846d9900e19422b4c7dd0ad1006e36c801a8dab1b5400d46d18da2006a366c6cd00351b26364801a8d8b1b1400d50f781de019c87b508180d6420284ec11100d24272894c1ad2251435633790d48a1b1a9c2865033813a40ca814c09d205140ae04e902a84fb027413e459d8ce61672121c0730485092e039824a848f01cc123424580e60912124c0730491098604e826084b3027412c425b813a096a12ec09d04b93f8604e8fe084bf027412f469f8ce21a7a252c675094905860388160811701bc045415b80e2056a2d1c6730b45167e339859e8b4319cc2d044a98cea12a2251c6750945129e33a84a6810f01bc04346a18ce21a82351c6710d45410e34390429ff3014c7fc4ffd80aa3ff27e8c0731fa143de87b807aa253024c89445798af200da3a9c8050ea542fe07890bea2d70d04144415980e2070c0ac5169853203d41b582c2a0eb01c40e19074a1df06dc03582fd21dd459e3d68466a2cb1a7427f51638c2e1b0a3bfc7cf0efd45860dd90948f571e043d5515f8de21c7e410871ea1bf0244075826b008a028a39fc01b21be1cfa8aec10b02c6053a8adc54d08c545660e180e2a11308041154fe3820642223a2c74504a91bfe04e8fe28a1301bc02980868a0b14242828fe4818b1bfc062473d809e01bc39e515780a64002894c10d02fd40860299020810700a40118082a0eb05640109074811b015404647118a96119a385c7ff0e151bf603380c500ce1bf440887112252053a8aac095218d454e3d486e4a297019c04b86d7226d1bee062839922961bea8a8c099013e10f2895c3992255429e85380c4a1030a7484047a590461e928a7c09d0552038a37cc067018a1be441086e500fe001c842514d85aa038a8a5c8230f4a1082856c0c5215a0542219c09f08654526050843ca28f01cc15580e2a28706dc0499142a28b0bf484a514382220bf48635141855a18da89fc0ff08811c0606287010f9e2004308513d855618da89dc6e90e8d44de2228067073244da89cc067226f0fc41ed513581520a42831c0c520c61be2899c0f108a616ac8925131a262031236dc6db0145423684680c4a263)) (q (ReplayFast.packedGroup 6 0x4d741e988a4a6bb01c40378eb51b4605a4784535b90e621841e98866a6b3213c44a814911014d5e038806f1d6e369c0b48f0aa6ab01cc30e85c6a6a701cc9a8c56b0b89417e00e802904591f7633f87dd20bd495609a9254a69f1054045534d9ffe008c121534b8dd61e741f883d9001201f29a4c29721094d1e3638236a0ab41541b753458cc2199410953438392056a9a0c39107ce0f6299fc2a5046d1d2e231917d0f61013e027874aa1070154841533d88420ebc3c987a6a677037c06781f0a67304340c053378d1a1afa28ac51520e54cd62838182a66706d40888154a66301a40de90d6a65f0ea4333532d853a08f2995c1bb02a9461e0da811102c6461a3a5c0fb010d094e129874b0f02183a994c1db21c21a62993c1a9023641ca992d0c108794c8e0be833aa643227c10e887ca63f01cc122802f01c54c7640a87e10b154c6e30e93198d161af298bc6790d254c560288088a62713cc3b65311875a4b2e2b1858a8c83190432192caa61f1a341ae86c0a61b0714938530b885e10fa2edc56b0bb54c261a280b30519403e337900ea60f360c7ad83eb1eb94246848807e8f6f1edc3e084be8bb7176c2cd50718d1641c2982c26b1c29147604f809b0a394c0e14e87d8a5f30264016801f01364b1497c5301825a0682413c8270aa14bf683792fca5ff1ef424852fd86864bee04c802d003e026c97cc13f034d4bde10e90d4a5eb14fc8b152f38a7e1b0a978c60b068e1afa977c8150ec61dba976c2f125d71da440f8696a5d3026400f809d005e08b414752e78b1a4b963f28766a5c70b7417852d58686026404d92d4a5c340dc86a52df87021aca807d00f21a94b7633986b2a5b720543b190d4a5b3158c2c652d7813e026c29a851ca5ab07b40d252d3849e17ba968c4dd259f11c424952c5813e026c962504b8d06412a966c46f0996124a965c49325930bc43dfc7690f7d4b1e04c809b03494b1623c851ea587007c0178226a5831fd43ba51ef889a47ba95fc28f257b007c017822ca42348442f746e1860a1b8434a52bb8d521fea95cc09f013a46c2953c6a9254d4ade33e92b6a5671da495952b7860a1a5c370c6e1103d43c601d807d21e22012895d12b0609415e33e82e30692415a3ddc7bb100d490e9218490a56b185c31b52b3903e1a52958c2b104120912957c4010b0e28ea956d093029d4aae15592a2a55318fc32584bca54f181c127882521860ce2952c20f0422199a951c20104894a8603581f50d894a7e082838505b14a762d783dea53704448565299812e113c3ec5297854606fc3cd4f3b81e203cc79d5295820a4a4e0e280e2a52304140e380e2a51f0aa413b820304b14a367848f791f0a0714156928b86fa0d9a944c111036a01a4880879b218e1b2439d83d504793f563c287870ec6205c7ea52879fba1a52942c5630b214a0e33490db1fb1479e8f383d8a50337b40b68dd28d470cac351527f81fa37aa8a9c44707e2454c1ef527d8a0e108293dc05d027d49e60da811102fd49de1568366a4eb0ab416c5127a24e1192939d0f10145209e3eb8826a36f039c8db518980964622938c09d0566038a937c10b02223752936c12720e549ae36486e6a15b01a4856510f836a05fc8878150a2bf457c05152698b3208b2933c061006d499614a81f704ca094a931c4550b4e0f6a379c26b0de549860e4812102c142c60d790b102a5497e0e582b306cd4976292854f0fa61f543dc88170932124c1f486410d25496e81b8786a4b302cc0d452578ac2163292ac46f098a124a3e8c7d10fbd494e1dc84a8a4a311e43b6524f88f2128a926c4f1247d492e3f187f8a49319c47f652478d3e196c2ce524585ba1da417752438f7a209a920c5210aa148fe23c84a4a3ff18148ff523d88f2129a91dc5e30b3548e61df84a88e9b1fac3a65237885e147a91ac55f24670f042d052318ee640dc3b7522f8ada17f2916c42f0a3148ae1d584a2a45315c401b5227903a1a5a3ddc7bb092548961dd8440a4471e443d75221902a1a5a90fc13d094d48762b8856f006d4536166914ca3f3148c8fc521b8c46188490b855aa433188c07150e1a1c20dba90bc1eb03ce038a90ac1d50ab514462398510a42713248fe52118fea203213ec2b304f9483e357863d0d2d48362b6859ca417436c349520985a618da903c6170d7d481616f833ea40713cc81f52018406096a8ffc097012a47ea8fed0db0d2d47ee2b185f0a3f311c428751f780d61e7c85e908b0f36004411b51f5813203f407151f38042089a1adc33706b543068608432a3e3017411651ef87320fdc8f6c3db22a7454c03f51eb8ae617f28f4c04107d60f6c8f3d15300f905660908158a3cb169c30751e382063fde02a8ff6a3c306ec17e814ea3bf014c20a8086a3bb1b9403f45798af615e28edc5030a7d47662be8666a35300ec8d451d78e7a06828eac68d0d79474e04a829f0da51d1604a829f066e1d12848d091046d43be17e90ef0e2608d28e8c3830d65473e1a282d8a39b40040e1802102b5472e31086bca3930ab4082837d05b1471e238850aa38b07d488e91c3a12208d28e0c6e508921f628dfc071039e038a8dec37f0d6546ee17b815ea35700ec1fe91aaa373101403e86ef0f6a11a28dbc03b014946d60108ffea36715b42cd51b18c2e18028d7c521100d46b615782d8a2b3) (ReplayFast.packedGroup 6 0x1bc6c282a50546370435d8dac88c3145c2304e9b88be01bc4838dba9b9f02cc22048fd86f607c222fc49908be01bc1f783f107da43146e648eb8d164d5222fc3e507e20fb41f1806f08be23ac6da484b8732108222fc3e3093223f427b845e8f6f06d494d446181ae009c839445f805600741f188fd079216642ec83f107de0fb422f8461093201bc6e58d7d00de01cc6c480711a8e3a6c35d93891242212c49d8dcf0d3206bc40e87d70f6d3a6e039806f1b1207d40388d4700ca36bc0dd82fd054620dc84648fd87e20fb422f846101b6036406b807300e201bc0148675120e372c6a38d890a7e48fc35981951aaa024c0da8dcf0c2e187435d82611b5e3654414833707a623f26e7c07300de36240328dcf27120a943804e8f902a36963b182ee921b4bbc34c490787c623ae24c84fe91c7035c06481f127051f6e052919b02711b5e0378091012e343c21a8da48933035c064806f0fb624349c884990d3a1b5c1f188e303e223ac1f883e51b4212849c185dd26b523ae34e935d109d238e1f1806f00560074471939d1b45238e1f1806f005600741f883e52735210e81d8da28daf12642f28861121a126434e939101ae03240398071004e00740f89383025a1b5c18e813f068e13cc478890326d623043b2876e8daf12642f280d7272203240f8890d09321a743ed807300e201bc032884326d623647848ef31abe3a34787844705fa03cc0a281491e0a1aec78882a50dae4a72363c06f1a660fbc6944499921a3f0c24c84f311191266363884f0932238c0b28169121a130c03784f908360eac44e889108de12543dc87d30f6f14942a8449991c6213c363816502d23f0c48684c300de244449284f3083624741d585250aa2414c24c46c791c63f0c06b93910192213c0f8890d09861f6c03789070d8e4dac0b784f308364d941d5935f0d0611bc3db84948d8f03cc03980711d2e3a647488e89088e16ac3638d6111d608da6b0c019000e47b2483c7db11c603cc7e180d72722032442781f100e601c49b98e971d323a4474484470b561b1c11d88eb854a0a8c74d86bb1d1d238e06b93910192213c0f8807100de238c9b98d3691c73f0c06b93910192213c0f8890d098601cc03788e305ee05244888907124a4d7c279841b271635bc6ad8d6507561a142d582fd060223ac9908d6091c7035c9c880c903e2238c342806f1ade35940398d5b0b564d5445248e39f864e44427890d00e601bc013801d26d6058c47184f30d1204fc6998d1f1a5216ac9aa937e9f87035c9c880c9109e07c43ed807300e23f0c34293a9274e4d7c9d5814911c64e942e285c70cc61aec19353ab80e201bc6a583ef1a854ea6038840707e23b240b48f1ea74b035c06481f1112a22949b983d3274a4e9e0378d6f07de35929d2c4071e3d4e761f883fd0bc20f247c6539ba73a36829c9d39307e20ff4735539380de34a41f28d26a70701c40379382828305140a086caa0770fc41fe8f8c92671b943d483d891d723ac490893312521494237814920754d6634483290d413f0e0378dd11f8e101c6de4fa78d0a1a826e8c3f107de3742486d39b00de4e4c3ed80711ff6243482e8fa726b2351a7d3d05d00e601c41f88fc31d8e3db41bd8fa711030bf4440490d81ae03240f88fc307c601bc6dd890d20864d6a486c0d7019207c40378d6b1b764d7c1e9890d208624ca486c1db208624327e1d3a3109d372e0378dcb07e23f0a9d1c07107e23b1c0b48f1aa743447437282330fb14e7e2378490a73701bc9cd888ca73b17841e451e9872247a29cdc5e508394e66039806f07da10146c25397a2f60bba9cad2e505dd4e260378dcf0b5e36ea7e6d11905893eae0388ecb1f7a0bf42d78fab0d763f323edc7db109d4c8635d85c68fb74e449c4832b01ae03240f88685264201bc9c987db26e635aa3edc07300e22274444887d26e6154c74a87d30fb605943b1878b05e20dbc16d8347064d4e4e342903f122b4e4c48a892509ce244248ac4d109aa24529c9c86d10c2133443353918ce23fa29c7c16d109d4e36038806f1b9635242578dbca717035c064806f03b607c46b65389a6423fea9c3cda902d634fa9c1d3812706348c038806f270b058c69f538380e24e040378d5ea7034e040b4816f1c594e0671d81651d194dfe48681db12651c4e11e871302a94df66a281631a594dee013801d027d4de60b28eb6a6ef035c064834303e14dd6038806f1a9235b40b18d30a6e722740ed8888a6e3035c0648fe903e14dbe1a280b3052149661a2925891c7238c0ed88d6a6db1d8c178536b922a21840ed8902a6c305a40b78e30a6bf24940ed8906a6434d7c34e84c300e24d849908329111a4dac9ac8ec507ee3b329b5c07100de4d646a25369a6a621ba990c84f113a22240ed85530fa61f6c3b1878b113a222442781db0d0a03640398071005221f4195837106de221415e834721aa18d419382150c2e198c130859d26124c8443c5361a6be1a7426184f326c14d9e42b90d510b523d647a88b9026a216a9b1c7bf0edd4d86037841b26c20ca49b1536590c6247c0ed8904a6c7009c00e813f01ae03240f8884f113a2244444887d03b604d471f53618756225444e889111024d64341852508de40ee25f903b09214d7e34286a10bca1a1435086710bba1acc1a1884f01ae03240f8888d112a))) (q (q (ReplayFast.packedGroup 6 0x28c1e886f50e7608da626c06f18b2313c1f38c4c9a6b1a1434f4c3581b201bc014826304b230d468382651a1530d6133826b1ae5171e015801d0cea19cc1e443e9822630d469a83e91cd20f942e34e7f8fb2459a2e3c06f0b8e30e46d045c7804e007483b8e7500de171c6db4e75804e007433a813e9cd3044c61a8d3507d201bc62a8da71b92171e34e85c687d301bc1f783e9187236ca69acc35022601bc6dc8d3507f630e46d84d998a464b3a69ac06f186a368c6df869d00de368c0378c4f0b8d30d626181fd022601c461a83fd08020fac9bd84f11f7e3b142ab8f1902d221d4433867b0d26204c3e084bd08e614d44354c35822607f461a84c326f613c443388750cf6215c42d8d31a5d61dba68fcf0b07e23c2268ecf1307e23c5261cc4a126f530d6013801d20ee01c461a83f11f623b042ab929a986b3edc761855702d23c5249cc0d7019207c40cc83692166389a363c64305e116c640a876325c5102e0398f6d27323daa1e7cf4d080a3d2a0ffc1ff080a101c7e241ff9f7a10247e0411383fa044c0378d291ce2101c20283fd01e64e4c1f1806f1a5201c47178e751ce6155c71e81691cee396c34e80731c9a21d427e883500ca0f04433886f0cf61a4c40a88130fc21f0495484bd0b1e11d423b803f03ea49ac88e41fd88162272089c11307e20fdc740840b113a044c1fa83f707e2102c0388e7f1cbe39f434e85571c7e03bc9b08c7518ee01cc7278e5f00e238c40328867106a21d41e984b309760f3c3498813022a07f415282a31d061aec734411380de34c420583e30226126448a84ff1a5d044e03780731a3e01c468c8d2300ca366468d81af1f5634bc69693930d8e111c1f783e501ee1a7408983d3096612ec0ff82fb03fa0c0604880971a0210d469542fb80de01cc68f82a5052e34d43188d2083fb06bc06290d70e5e422c0fe41ff80de34bc691869d187201cc68f8c3503ea07fc08a8d1d0fbe204c2cc858f0d2624e20fec1af047a0bdc0a4833306d2078a08ac1ff03fa1b62089c06f187201cc68f80711a3230d4032884712560bec18082a305fa1e6c86390bd002e044c08a83e10b621f562d69068860301bc3ea8d3485f716bc152879b217a0f8400b839d0736431c18082fb20d31a4c7dcc6d910253eae0b58f11895e219a6ccc5571a4b34bc1f68d2c8fab1aec692440b80de150420584991b321f548628d2e9b871e7485e90130f36003c0a847d58a821264205806f0faa313c2e38da29b3315049af4d5387d236ca3eac7d509324dec33a85c68fab102c3ea806f003a00a46238d770d660d141134d138ac618142c6490790ea1a5c83486990cee21cc2e585d326d11f56205845f0932241c78885530faa1c640bd884e926f17442e9893698af0dfc06c80c9239d241e205845f093201bc4838f111b89241e037845f1b8e369c62a83e30932130c8978db3072201341f48d13120e3664629c6b306fe0cd2483c07100de35140d780731b0e07d46298c5701ea241c0a04d1380de02440498d130326354a0a0c29700ca440486b93490d92422c2d885ad0226045411a86d90282204c3498874920f01cc0378d87052e01c46a280d700ca009c05e83d1089a08dc6e187390d9204446a9851720e5171e35983430669102e48385c70b96102c22f80291f720fd48f8925d0d32205440e881f0ec61f5c3c585530a9e14847d582151f760bd4464924f11893f262b0858a9f5703bc03980711d963dc47e48f5102d206bc01f81f500f643dc372909b1f560db49aac2a322893eae0398f7100e23b2c14b880f1f5608da715c0731ee20a5c0388ecb01ae03240b48f2303e206641b480eb1c5547c624c88a89f7716648f84fb989323c4422f8fbc8b8f23ac2e34e6d9f820fac7dc45c78816117c1f185c71cda10242008fbb26aa33d49b88f1aa6ab12648978ceb26e23c4a7ddc40107c612640389355225e3b040b48fbaa6ab10247de4fbb90ea17444394e6d87c61264788849909fe3f122e3c3e309320fac1fb83f50b8e13fc7dd45c787ea12641f1840b225e0fdc22f8fca8817117c20585c707ee3a0244cc76305e9171e20584991cee171c47588a48b8f174445445c38b8e196c2e1440b88be12647368f110b9622a434c881b103a1e8c3eb840b0a9e0eac2928521112248f444c4e6d88be0fac1fa8e6d26aa0f049bf905f1c914dfe0398e4f00e238c42e5849926fe395c41b88a90d3218c440e8e830fae115415288310aa54dfe01f8e7f00e238c424c937f06d222a434c881d0fae154c9b081af21ed4dfe0398e4f052e03c40fa80711c624dcc71f9361035e44748a286e51cd2426c35d82370b5e3a0a9b9c0d7019207c29aac3f509324d529b2c1af1ba54d7e24c8f109f1f0fac7c7516d805600748b653559152497444853218b32417a94ec6f520471ba403d4e9b8a2e10f26e5c517086a068222fd29d1d360ff4203840508be0f8c24c80db01ae01c427f8dcb1d8e39cc29f8165247e21d443388630d32149436f9022a53b3a6c202845f07c6126494e937709fe33d435952ef8e1a053a94ec12d1d36101c202845f07c6126427f93a310ea219c33d8699102a204c3b187c110ae0bc432784bca53705a478951ed80e23a440b28e3ca3374c7434c508d906e1f62829c42f0bf93f0e14382d89d37126474d8f1189ca13344954f0580e6) (ReplayFast.packedGroup 6 0xc942204d1b87c6346c2e38ec0880334841fe84011f8134867d684071f65346e06c8c9f8d660d1494f47db8282044c3ed8f091a363c046908c9f0db5348601e8e0701ce466470380e7025a47b401e90229a37044c3ed814100e23a44085812d23da01cc77a90bf0dce1ccc383803d0272121478c80731dea0f8c06c802b003a00a41fe84071a3a3c7c8b683c91dde15fc0fa822504c6099412c8efc98eb150468d49159d3641ca3e1c67b097a1f0c91347db8282044c0b7884e828301bc0898da3122a31d46b281411b72150403780711a86058c62780f70fb61aca68dc54b08bd344602180e9014931d60378c4f26e201bc63a8dbb00e2350c2ab8dbd037a346a63ac06f00e2350c0b38866922b044c03780711a86042c0398d851b4605046dc8c751b76059c25684c71b7a157448a8d211b5a4784387870700de01c46a1810b033a04e40218d109a4334841c0806f00e2350c08580d901ae01940c88d5101260d9c17b8f050d763704225819d215203b46884d2782721c2638487229a4301bc0388d43036a06446a84c7580de050408980711a8631d40b181471aca346e0378db90aae36f422480731b0a313c06c806500521acc0ce83451a220964048804301da02946c98ceba6061bc263ac06f1b7205042a080731b0a01c46a180d900ca00a441a8c750aae36f40de8449122a06741a28d1104b203b46c9829d1cfd31d60378db9028215046d181131aca03dc3ed891580de313c35947db80de01c46a181af021601cc6c280d901ae01940f0872d215e20648f082f7216636b2205c04301d21f6a0a0c14102250bee33084a6828301bc0388d43189e0f8c48a8dbb09fe12646dc814126e235920a0c1630a9621b2089c2fb028201bc675814105f6044c2054c3780de358c6b483e51ac9102e03783cf1b6236e41fd8dbe879f30e46db83e51b91044e1e7840b05f605040378113186e31d46b291231a5131d661b806f18ea349c8918d6298eb0f9461b806f18ea448c6b44d1980de33ae6d18da107ca369a63bc07100de35041f28d4498730fbc6a941139872044a63ac06f272634b261bc06f004e007433a813f186d24e67f584a685f724e41fe82fb028239c476080711d8a213c0b491231e31313613580a292730bec0a083cf02263e347358ceb127230e48918f129873149c90a49399f5a101c7d9840b8d3a4312180c81b0d310bee1f883eb022605040388fcb1d8508c625b886682830f3c013801d20ee05020bdc699125505060bd8939022601c40a084b71c6105060bd81131272114c20583e30b8e0f3c261807300e20bec1fb8e810d3a38c47278c7718ea06f41808deb086a39ec1cc86db1cae025c14b80f107ee019473e879b00ee42f40a083e1002a08c486346db81b203248de91a505b10c061f185c70076039c1808e57237a01cc72780d90192019416c863104c63a0c15286da8603039c01d80731c9e019400e8029052e0f4436d8e4904c6166411542fb80de34b20bdc1131272114c20583cf07c601bc1f883ef1a6605ec1e082fb0a82402a17dc06f06020bec0388d19037a036406480651cfe03dc07c8d1b1a420e1416c871d868a4b720bdc93907e2102c1f7806f079e044c0388d19096e114c61c806f1a660bec34e80711a3206f4032817b1a3603dc23387ad25321f646958091086a34020bdc4c303aa219c495817b0e3a207c34c4c39805600741f183c9127201bc1f8811301ae03242a0854b1a3641bc0f8493987c6171c08989391ce230e42a0854b26e238f261cc06f1a52101c73b8c4d00e238bc0de844901e6019461c8e7e99df1ed42334c5783ea08d2626c0731c9a0a5c1528e550c6239e261cc091012e379c21a8e6e927330e41e74849849e3f4a423cd231cb60fc472f440b879e102c61c8e5e8817102c03783cf07e230e4691440b879e30e472d43e98cf61a5a1e7c1130a4e01cc038806f005231347348c57079e102c22983e91092366c6e28d471b1203e414b83e5096e36d44238fbb266235f484581f5046a0bf46d7855901ae032447e8cee9093149c1f185591229102e037852700e236e46dd8d430a8e12b42ac8924879f01c471583cf080a39cc76243cf83fe102c293807100523ef47bf8ec707fa112414b8faf1f760f3c2ac89391e36152c42488309c57149c0398071005207f41f583f507e23ed47b88ecb1f063eec8348f510ab238aa87bc69520ce0bc2859c37306cd41a62298065037a12dc4238e7d81e20a5c3ec90ad0dca001403d4e73895a2252692cc590d65315e62b8d251ce610147384d2587ea0fc473e4c5780de34946944c4d989a315c7344fcb896e2252734ce691f633ec41fa8fc587e23e727d8cf931e2b10147c843e980de07f441083e907da3722626c3e30d66171c6268ec107e20fac1fa8fb49d8333cc1fe8cea83fb0fd40fe4cef80e201bc6b58dc51a8e152c25b892487d301bc4108dcc83fb0fc41fb8fca82273c54760811303fa0fa4677819b0ab93cb60fd90848b274b942c94cef87c60fac1fa86b30b8e33ba760c11303fa0fa478a80711d8210149c78ec49d8333d47604737853a1cda709c0f100e63cb4709803f04d64a744024fab8376451278ac3e903fa044c78a806f189e3b0278ac06f1e2a31647604f1587da01bc62a8ec1a2461572734c06f1b4636a41f68da687a30a5c0fa826b0db6)) (q (ReplayFast.packedGroup 6 0xf440bd83810b960eac26183cd081a1e8c40d8906879b044c03c86d707a205ec1c083cc82f7044c43683e30dae00ac3ed869d0b960f441d584c300f201bc20687a3103611842ab8dc7096e05ea2e2c52308e212421c0c06f02ca35a2015c3d107c61f6c36b8079022601cc03786f30db60594429869b11d600ac1c08d5b0b5624ec1e0893687030f8c2e3807300de361c2d593710aae24a425b8dc680570f8c2e381650d361acc4758073070217142b983e30b8e059434d86b311d6126c03784ff1ad2036c0158557064a064421e88d18a3610ca1c0c68f11a20e0419748d180de35a234dc02b003a0f2446893530d3613f2468c07300de214c46885ab1b0d2346490813511a123ae2788fcb0931214e0378dc8907308c424c46f38226058c36dc07907c623ac9ad43d182260f44280c163109d0f4603c83f107c61f6c36b83d108c245949d34461a6ee171c35943d187a201e41f783f107c6171c3ed86d7022601bc2308501064a345a280c5c726421a74223807300de1acc6298381064a0d140c88d091a0e34341978c351a0601240fa80f9052e0bdc41c928888c30fc403793a708c2012468d446180de0fc468284351ace0e641f185c7274e1a74223810b08c2119e81384fc88c3025c03786db1aba03e42a084670d661ebc82f8d1887a345243ed811300f21b5c28080ed00860fc41f185c700e601bc1e883c10d664ddc6ad93a70d3a314c82f8d5d1ab20a5c37943d1822601e436b87db0a0203b402183f107c6171c085806f09e20f449d385571ba212dc69643d18fb6044c03c86d70a0213c4076804307e20f8c2e3810b00e601bc03284612642155c3598d2d18a612dc6ce8d8b1afe0d1413583d110a5118608980a10ab6118498043d183ea0a5c62683d10dea0514888450180860f8c8c885009a5b01bc2ab86b307020644052832f0dea0bdc857933302aa06f46ab450187c6171c1f8850101da02441f7844701b201cc037806500524e9c6c685570d6637440de8345014a096437893031b2d14061f185010d3a4dc49d34d258dba1a62677c1e119de1cc268dd3211ab13466039806f00ca1e9436484230bd2346468d81fb03ee35c268dc07300de36040fa8d729a330364014828104b533b60d780f5215933ae11385a098eb0bdc92f43cd87c60fac1f88c7507ee00f4085807300ca347477b8f2519d6382404880e726423bc40fa83cd223a0f2c9354ceb99d64c847784ceb80e63bdc01e806503ea10d436d8f211e06025c1cc926b217d0f360fa809101ce4474372870d21364a840a883cd017e08da63ac5c719d91f6e3ed811310db059442747db82261f6c03c81671e211f6e67587db00de35ac6e28c750aba21b23edc6d700f201bc6e28113021633ac2238d190fb6349268cc07300de3624032838506f6366c6d7829701f20bf40dd883521511e263eb87889a2b1974332832699d7044c36b806f02c635ac62c92df00f201bc08981631ad637143ed806f1a491f6e223807300de362408580d901ae0194014819d03220d1468a8d5504b2024402180ed036a365414e81fb23a64a248c18dae8daf044c037884f0dae1f6c0b281671b511f6e36b807900e201bc69f83f51d711b5e089884f00de01e403886d71a7e0fc49bc46d78226213c0b28d190fb601bc427811302ca311c096938300f2369c2238d1b11c6155c6d581bd0dae1acc039806f1b0603640328029033a0d14687825901da02946758d909a37346c4278113025a34ae0f693829a37213c089812d27064ddc0378165188e1aca3edc06f109e044c0b28c47025a4e0c02183251a1d1c1e0c886b288bf3fb416c440983660782196c1bd028312dc0a84079828201e4196903b1f210cb60a08079065a3e5c2038f90865b044c03880791d6a05040b2801d00523e44079832d0dca44749348f40865b01e40a0811300e23ad40b2810b0fb60cb47c880f30812155c7ca81bd0892117c1a381d50e1a053c17b928d00e63d740328297211910260a08079022601c475a81651f2203cc0398f5d00ca10247ca81bd08921c1c7bc8297217e4234372470780f2050408980711d6a059408587db1f2203cc2048f95037a112422f80d901ae0df43839183029d1c1e0a0807907c6044c01e80711d6a05947c880f302161c3c80987070dd604e488e848522da3d0222fc0711d6a01cc7ae8065063a3e1415182fd107a42a2204c0791f22149c22f889c865b05047d880798fb6050468d8079065a3dfc2028f7c865b01e41f18d2b0b8e1f6c0898141064a0cb40b280731a5a35446b184091aa63dba6b1c16500e63db46a9d0bf0dce42e48db4d519c5210247134d2d865a042c0b280f1007a036406b807b0dca1b9c38690b92642384c14b91e1014a3894706837b23064712196c0711d8e101476240799a56044c0a087db1a3601c4696869d2642213c0b280791d5a3a841968d511bf90cb6038807302ca3a9c01e80eb83ea0a5c0758c4d06d21bd439d832d046935461f185c7064935060de814e9a5b346c06c80d700e634b40b288351a820dec9b985571aa2101c7b58f7d1f7e0a5c07881bd230642526a8c16500e601947b78fc11f023f1c14b80f3217e06f48e04d419a5a01cc6a08f6f1f823e047d4829701e63eaa6a0c073080e3dac7be8fa5052e03c47d54d2d80e23b142038ec89a5705043ed8ec11a43) (ReplayFast.packedGroup 6 0x345e7d58d169f8718147e15087875604b42535077825a48fa834c47900c201742534f018cde3c0236ec6dd0d2941968328bf6a0cf181494392caa0cb133c5f44f7d857a3df282fc47317d9413e30487fa9a730eb469c92ff0fcd411e2378c0893ab08744ea5011a0224b2a819c2430b9140a609a8492a04f13641d68490a04719e4763500b88e23e0a7f2c2dd10124882591c5230a4a2c8a7f0c1350c813f2e26d8b569f8f130c20e4fc38c0e2a6a7e0c4b71bdd3efe3f9879e9f7713f42ac4fb7843a2cce2b0867921a51a0616e86810db129fe302860714fd2cc659885cf16653ece2d1859d078a48a27d8c34720c93db63058f6c9f574b9417a4fa9899e2c427d2d0fd0c753e5e2f0868909f21a7a7c6c4c909be2f027c1c66d24853e0610e8e8f9d1e3f62247c697102a1f843b18d17091e0bd27bfd2c912513df60ea83709ef3138c4bb4f718d0a1af2766c6791d993dbe30586369edb0af431c4f6b8bbe18ca790c21d1e230b741774f05874e4cba781c5e10c65100e2ec8eef0b8618e42019078875300d401283a89e0349143574ceb857a18ea1d4c3a9074233aa77bc673202d36062e693168c8319046c04ef1868e0db2777c56b0bb21672766c5cd0d293b2634686c09d8f19bc8fe4ec588e211bc6034ec38d4a158c3028ec1a0221632747c2dd1d1d3abe269899c9d5b17445354ea984f218da0ffc1ff0d2d3a9e09d80369d47419c34c4ea18a52209a4e0ce9b17aa13ac4e04e9b89ca13a44ce4e838786487a740c7f90fc64b2a73fc4c3245539ee334866b166139e61a48dac923300ac48c49038056240a73bc6690cde234a6b3c67b1acd39ce33f8fe48f131e241b84e71825a0bc2737c13505e139ae87d86969cd318148fd4e57866a329a72ac033004a04fa727c3a9086539368a686369c63116c15a8e309c931a2c2e449218c162482718c261006a10ca2edc3bb0bb5360634b88150ec61ee46c04e2f9d1e1a62715c8150d2938a640a86988d8f1fec4038815206e1b1c34a4d87a06e0bd244cc4dd1b0d07fe44c881483fb07f40ff4e2588e247e482384909c27496c1b84e09804a08b26ffc6530d6537f622d86369ba3481482790d48ffb1ff43fc85f09b9b179431d4dc789ea15626e0c3bb0b4136f603084409b5f0ef422045b18b623f626d6d0e11fb136762f183bb0835366e334866d1635365e0e080e29b2b01a485848c1805623026c9c4d909b62f7a6c8ce5f1c76152c7314d8d84120ac41304d8b8d0a1b026c4c4d909b613145e44d8789b213144cc4d85899e26926c0c4930c9e0bc26bfd0db0d312bc635486a515e135c626c84db161d359e26791fc8e9703cc3a54d6389d24ca23a2c1b70e89358635490a48f4703cc3d142258b9a08926aec0f32695356e080808a9ab301ac94b4d5781e6454a1adc29f06b5355622a91e49aa70a8c877483381e620ca6a8c52524a930e61fb8c389a7b148c9684d3b83724cd269cc605262134b607680a49a3b0ab494a4d1b8222443a68cc0ed2355094614f8250905f03dc417482d81ea20b2415c44d1055208e01d88228db7111436d4d178c0a4a12684c121268520660348818900b039c40247db839a1f6a206c5b7081934162fb90329a070ac47f04c778b5e2192626c093012a481261bc45d056a038a61ac21d04e524ee0f6855a926f08041214929826a4b32492c35d266d24861a39336923f0aac12449078062008411648eb81fe3f0a436c249057244f21eec39107b921a6132916890cb35849a3485383f64cb241cc87710ca1324434482187e21002201c68f0ad616fa0fec1fd104107fe0fe8dc9080637320fec1fd03fd1f6e09485148f4710148ad473583ea0a8c11a422b840608aa38dc4790a351bce2bb80368db70e4c21046d7841240a234dc101269d171e02683fb0b0e0ec2280d1d506cd1186090908688bf041422f4315813e01c418d8315041a199c1d48036881b196c32a8661041a0f461558244879f394c69190211c8d0f361fc804701da111c1c883cd26821e6485e87910f620ebc26e8462879b0fe402380ed099613441d7922308c50f2e0498111036a1b2a1c0c4cb09a2135c5fc423182064d3a112c6790ac24c7434a40eb81d6247c267891c81d7136c264892480f316bc99f402b80e201e401580eb044a0fd41f88eca844b01c40378d4707da35120bcc2630145044e37a8735044903ae01580eb00e201bc6a293ab00f208c408993211a71044e038802b00de03ac6a283e30dae01e411885c727561a740898c531a7a03e41f7844700e634ec2618065009207d442788a9106e225414b83d3079619ec9a482370d261ce4409881d0d921f0438d810f02f206cc25f40eb87c601e4015823100e21b5c089812d007a0fc41fb8ecd01d63a4c9b0884e81d71a7403885c726423a8c6298eaf01e201c40398ea9064a03ac6ff423180e231dc1f583f11d8500ae03c87db00560f341f583f1079e0e0468e855704623eda1e7c7db00f20f34089816507c60f42118c113079a05941188078879b00ac3ed81130dae01e41e68163079e0f8c27e86751a4230da1e7c06f079d0f4641c84fe879b00ac3ed86d700f201bc1e68875079f1a741e743cd80561f6c03c8113025a0f8c039869126b613f4253865d0cc218742e4402b80560e06280811282f70f8c27e402b8fb61b5c015869d0226)))) (q (q (q (ReplayFast.packedGroup 6 0x141c42553bd8cba197c09543b78ade0edc2cd500b8a46402a489c4d709d6244a9ddc4e309be26629dcc5bd0ccd4ede23c847d20e54ed60e09072a76706a40d2811b24f54ec61478291059a0982969c56525a54ebe99f8558a70b186c9d1863684df093c13751a5a34a2b3a9c0d3811abe4e1469153ad84ca0db29d5c47b094d4c161e08faa9eef18542ff4f75a1aa3cf613291969e6b14945274e339eea4c147984e1d813e38ca707ce0f1eee38741348f3c9c3314945094e0f9c1e09941358e189c1f383c1338f34a7530eac22053a7818e034c16c53a5a3f210f29cbc0e1272d4e8e15482af0bfd4e761548258a737093c19c539980aa02229bcc56d0b3a4de4030859a9f1b458426d8f8ca12f037484b5397819e0b628fcc3a9086534b60238d2c840b198c10291f8a72b072c83951f3849e3742720c03123e538ce1d080369a5f351c7208d2f02d238ca9c9c10b02a14e3e16982909a8f4e3c6a3816f1d294e3e0b181651ad54e2e2cc863a8ecb1d941774d9b8cde366a9c4c2b7048906160c281a3038604aa3dbc4b70f6d10ae2158436a0bf0cdc4a14d1f9a3e357a823d05f208e2fca0c3c1870a3545b63478f9d0ccd45a68b69168a6ff0c8c9bdc1250ccd4de62b68603220616729bbc1970d653e761738f9c9f472abc56784d915713e7617480369f3700ac4464f898572091273ec06b1cf93ba62938518932b3e747cd8f631f123e4c6d48fa31dd20a942d781b71065263e4c78994a6e73f5c01b813b09494dc62e889eea6bf0b7c71751f1816610f244cc89923e1470617583a4823f017c09f411d823a047c3334be3824a0c9a5cec2e9063d2e5e0fd874493670cd48e04995932a2e724c7c98f0992263c2718990934f269c26484e3136526be4d784c909c626ea4c7cb9709ae263a4d3c9a709ae2f8a9add35f26b613842658bc8932b2e8c2658994a67f4cfc21e49a589be13ac4d24961a6e22a8c2758960a6e3134c26b895c8b2319f42c8495f92be1324271896092bf2ac426b895e935f2fac26b89aea6d34da426f84c915454da655884d3154110e69288438a6bf2fb44d884d517794d6e4d184c713794d4e55c8abf099625aa2c9c59305dd10e61dc876d095211ec2ae85590332403421c5347849a4d1a9a5d0e708314d1e20f85f0a68715642ae8537242d17b62b185eca4bb052475c4275a4ba09d299fc459218145ee335917aa66b14dc3615333a4361af282fc47120bd4cc62b285ee9acf19a46b3532f859e0e3a887c347256d1bce887858c8aeb15d4379532d877210da994c3b3094d4c8627484cf12c14b9633592e4a52b0c042c64e7f8a4a29122c8c21d0c1219ac94a846d043a19f416e82ef0ece1da43f2881f0b2239fc34b52878fc640dc17a82ef025a193494384a6a2f7087416e917aa63b0eac254531183b6052474652cd8c0a4b32981c4cf09d226ca980c41f086d4bfe304860515b14bb687284629c53136c292866b0c861fec80585871c514bae07c8464a5cb087432152df8c3a18ca180c7e506013a067409284a5b303e414d907ca5a317345324fe58cfa3f92967c605158d123e24784890916345a7b5c61d1ed52ade3048605156d4b363498fdd25b14b2627184c913694aa60ed8d6b02ca3a5294ec41f1cd11a1e34385dd0d41125e3df8496a537188c1679297a27a038a914d2291a694a5616e9396a2f71a0c8bd8f10a48b362c922853ea51b13e469a528986563e9a737c2dd1cdd4a1e1d58590a50b158c2f74d87843a361c13950118d4a404292ec7550fd1496e292852117692c4e29285211625495610e939525b1493e82c925b05e14916824845d1b153a862908ea0a487116429f522b88b63c14219522985de172c97352278d0a1a8a910c63b2042106a761c66b1d85487e09a92c8a42b068c0d2921380ae04fa907c2dd1a7947e62cd8061044d47c68f88bb309a2265a4cdd1f91782132c4cd520b8d161afa8fec41f075610da8fdc1db104d47e626384e1136947c626684e7134947b62398529205d34f609a92c91a794796018803509053dfe09a8f7e9fc3188431946c589c63f822cfc6c50f1e0ec22b5c56b0b3d478633d9212a3ab149c36051d383b60dc28a4c5272635190e8a4876905de192432191fca2c3292c2e88a329c4b0b7433e83029ae335c45878b2f09b22c6a6b8ce251ae213945814e259612137c58a4d898a4638925fccbf91b1245b44d8838117d92fe65fc8f8d23a52fe65f28bf909a62eda7bdceb91ec636a47bd8e611f120a8c17e816501e245828e9cbd9098e30428e7c1351cc147060ad831ca36f116422d8f70963b13fc2514975a35625d426b8b1ca35713a426789729aff19a46bf51a592d6134455f519988ba400a8c8c9bf09a230228b6c4e9099e13944cc5169a2d2135c2758bc0a2d3266c26989b4a2cb0d1c36051538d4e1a946135149903e483a8a2c0e10a7d44f60f4838a9ce311b43278e70a25f04b49764e719ce2129a888c207044d361e6c38750a0171a9c8054fdf844a2b5a6d2cfdf102a19346d2510f8c864e52607cc0f09ae2712780c6091e0143f610e8ac4a1f708744ef50ef855618d2780c21d1e01436e34785770ccd434e10e89e6a18b02c41e18440a17f0b7497650b38cd247f2858c21d13b94296334920aa10f40dc3f182f3210e1642846cfdd0d253eae2b585d90b35) (ReplayFast.packedGroup 6 0x20ec45a88bd03b622e4354884d10be31e47468e911a6e1c1425a84b106de0dc41a3834b203a03c46c5832710ca234c16d87d490bf076c41d852d0a5e00ac0378065004e007425b8d6526ba05943828e3d06de0dc409f84a1069603c4789879b008245f2426c07300e23a2425b8ef48e0b2304268806f0f0a1e1c3dc88171fb6234c279869d118a14949f5939e8a87227426880d701921c142a188b5261e22f40f881db0b111c16382930f11a91c1644e84d101ae03240f8858903b623ba2c4c0711099150e44e84d10a8603ac06b80c900e201bc2c4870503e2351c41f890f03b6213674a84b71e3520fe33d8d308e0b01c4037930f0d8223b41bd867b1a8e34c22c4c02b01d6362c1a385890e0a417481f88d88e0b40fc481458985be227406b80c900e201bc1b4924f03e24aa225dc2df0d5219bc267867b07d234c440a812d0ec61ee491f90d510c60854292846f23c24e7c40485890756157c2d0886e896700ac430887509f611de33d83b9069b130c3488d3109f604b491e42e18056227406b80c900e201bc24c82e110ea215c42c84cf0cf60fa498788151026207c0f8885f10b61d8c3e0878b03ba34c486a847700920d3427d848502721c14385870d0dd601f46b688191a910d360398071271a3dcc7678f27101e47141a5836c85c303ac44e80d7019201c426882e111024e3476781691e4e07c41bd86c085c3126473b802b113a035c064807300e201bc03284fb069a0b84476884d261e243c0f888c91202076c09684a10d52384c74b8d6d1df23c7478b876f01e212cc0a184bb00820e443b0811524d50b861a68675113a13441f4867b05c23fa424c889d01ae032419788d703e221ca170c8150ec6227401580d7019201cc037930f03e223dc09684a11a6223bc41f81db03ba0bc417a8d6d1df23c7478b82e10aa70e448ee434d913a134424c8e7701ae0324039807100de0194469883b116a0fa433d930f1026207440f88bd03e222e43eb878b03b623dc3548e6b06de3a5c2a98d6d1df23c74250829901e20d342598143088e3c5c88081150082467a48cc79307612446013801d09e604fa47bc07126ea23dc72181691c6923de0b2816f1d2d232644e80d7019201c40f8890f26ea076c72181651d2d152625684ab0a923a42440c0711d763e7c2578f9488eb1db448c40eb8d0a227423a80eb08ea24ac44e855589a221d223ac68508ea22a22a1c0711f2612dc75c4475a7fe11d442f88bd0d2219dc34688d7065e0b7489788e288eb11d444e85430aaa21ac29488668aab1a3433b889d0d2e207c3c5869127fe035c064807300e2076c82c81f1065e3bcc4408e8c8a8719dc44e88c90d2e20543b884750a4e197428d817d0a86076c2aa891111ee0d248bc4911a7fe11d42a1889d03b6155417b869101b2035c197836710b60d2467045558d1a21622a1c475113a23242aa854312221a449ff80d701921a340f8832f26ae2162488c475113a23242aa854305ee1a449ff80d7019207c41978f0a8aab19dc44e8697103e1e2c1b8881d0fae155407c806506de0a640df8449102a1dc4488802b20c5232623a8527113a197434688b51fb220543b888c70a522324758834911713ac645c851b05c64c8a670c0711d6212dc7c241dd903e1e2c40e87d703ba154c07c837088ef042c23b84be93670d1c4d944758d224ffc23a868d065e3384471886699c311d43468677025a231c85f88dc88eb1a3423a487383b63c3a23ac677113a1a449ff869710261dac19780c901ae07c4345847510ae217c439885919c21ad435c885b06920c0c7c585af1f0911d634586770d221a5c40987c10ed620543b1802b065e01c49ae9383025a36ac670876f0d6a235416e8149205e0bcc75f830708ea11540fa90ba9b5701c445e931111693386334807300e201bc6708ebb1f2a3d946d58f0f096605a443988590b5a3f92a04c3b909fd501e3b89178a80b0cc41c440eb899e03aaa01c63108352446626883e81d700ac488865d01d55006294814910d545e616f833a80371d8c16f90d50ede202401f812f0b5a0e748bc801a81d7130c3b680ea83bf03bc0ef90cba19601f29ffc6531fd14ff61df923aa7f701cc7ae84b71ec94fe60b281631add4fde35482df0db14fd63b186a905be39c436c51dd807e4a848ee53f3881e129a935d26b00fd4fc625b881086070b8c1a48302a45f185c9174ef19de24cda9f7c2d30c694fb60378d9c85f70bec2d053eb8756106a9f4c2b527cf4a94130473f83ea1cfc39a4d5d888e35721adc1b706b54e4e0b19392887f02cc21f45ed8c0a17b2942c605250938c62fc8e30a59718149654e7b8cde39ea9d0c06b274114163538504a16b0a9c85a50a980d242a26e1c0691b8542ee2d790bb00f14e4e0d79392a3cf0ff4020807c902305a46ae83f12026204400b800523cd487e029905a9c27384c3b7504f8cd6413a165c2d10596038a494c92905be487a9f2c0ab267d4f8e34286bd0576362a9f0c4fd19b94f7e02880868c5f1a2c31786bea7bb0b3c31b53db8a72156a9ecd0e10d294f5e2e58632a433188490c53d58c42038a28cc4270a314f4e29b91caa7a30abc94853cf86c20d7c07153cd83de0e2a9e5c5350ab54f267308da902ca3ae29e3c05b00be06829e2c5ff1a0617229e1c0992783027c21f53bf8136027c28f484b889e)) (q (ReplayFast.packedGroup 6 0xcc1754e0786864b7217dc3c105f5380684692ca85970d141654d378ce634da2c7cfdd0b1d37d61f88caa9b5710a42fe4c8987e233d2643cc8b1912321c07991e89b4b145c8014d7b81e603c46664d6da2320b1a6a4c44708c9351e33e92b31e21351687d8a629a6f0a141144d2f8c9a0bba670ccdb079a335a63dc675148d0b2e165929691df18244774c79a11e162a63bd0b91a21305e3d4878e980703cc8f349cb84060d324e1c605202126ce33e93d892f325e410e89c892bf136c27189c292230584018824a921f235c319490b89c626da484c6710cea252c52184e314b1052e025814a920b0b7c127833e9207185c31949018cea3fb247ec36502b50e9e1d38513086523c609688f091ef0c7c19181cf26fe056a478c76f09863a8a477c21d096123b66bd83f51e9523862ee92de91b30f0425144038c3a100a46bc45d27a1232601d82ec8b1303c42c442c385864472460c3bb1b3a40842d148bd8ae63dda45cc61523d5068e35881a2913b305c4e584cb1805225622a8c769103039c03f487b836203dc3814873856a0982371cfd306921b8a437d3cf0d8121ae278869e90c337946ed8de708aa07d41c883e72175217e53790d313f9044e0299110808b0114135811321bd213601f807c90834e1c0ba81691d7120f6088815090770d0c0d24259a54a09620efc1af02d2077a3eac2090b7209123c3d2a520550b0e88c82c28f0716ac432477b807601f23b6d0b30cfa19ec59f47198cf642ca19dc2e306751c160e8815e8de702540498e008d9700d401991c08c7f025414a826520fd162614a82c68aab04040e181f08aa703dc8c9454f84120ac4121405180a204fa2a4c15f02ba032c01080868a8b47dc1ed854380260064842452f87da456a296c4570c2512ee034806b060d12e629a851a896b0ae412444b3826a4db2258c4b10c7e1bca258cda50d2912660788fcd00fd11de294924088eb19bc7f243d5888a11921cfc241044d0dde4af935286e31da486a43578682446a1a6c0611c390d2e27a869e85db019c89842e1813a0264145887a847303e416284650f6a1d7a108c4532681077622384af2681076604e82b101c5075e226839907b1060608681ad030105e612e8259042217f20bbc3770d6505360de918a82970e441f3848d075d04562b685fe81d7185c31a40dba80e1e1206cc6170bfd02ee1ae833080372254075889d00e2006c05d80d909323fec29386c101b6152406d8499113a16242a581150292213a08ac0711d95036e06b80c911f9036644e801b029603640a4887510fa19bc05d811501b5052e267855481b302ec00d82f700e20cc475c40bb803602ec07584990a4e1b0417b939101b2035c1b340bb8176213a06dc01b0296053444e83e9103a1f5c40987c10ed620543e487710ec6215c16e88350d0603ac06d80d700ca14fca00886b0d821a9c29084731f9e0d1c42d93670a9e154440484bd089a0e7c7129197107e07e407b829d00921b2a0a1c34723a904be078807e8177006c27d906f0292130c17b802b113a035c064807300e201bc0f8832f270636ac7468d3f1d4a04b425082dd03b6075c0ec8eb3121e010495b883f05460d5c8be877a803700ac44e80db01ae0324039807100de006c293853f093202ec0f8812f098613ec0bb8179116a20f419788d711da4e0c9ae81db1fb619ec09684a11d1a357c77981dd03fe3c1c0a1855282f305dc06b80db003614fc2938499113a02ec06481f1025e13ec23c84ff02f222f4487847711dd05e606b8073004e076c0bc88d31fb6207c3c589b306dd05e606b8073004e05e448082df0772129c09689b3249d05e67ed881f0f1626cc82c417781ae036c00d853f0a4e126444e80bb019207c409788570966216a097c11500e201bc013801d09a2351c697813f08f204bc3b688c0825f11d4268802b107e1db447840bb8036149c24c80d701b614fc015889d017604bc45a88d910b223b47ed88150f72354492888da825f03ac039807106ba0c9c32c8fe8822b215c43a84bb10b502ee00d8527093241bc27d401b805622741708529109e150c00d930f116a236447088d5017613cc09788da817700ac46c84fb08ee23b200dc2e1109e150c44e84d1005603ac06b80c900e201bc0f8834b0036152c2a281db26d623bc494890509e6243c41f816f02c6351200dc89d01d60b8442785430192035c0f8834b0176240c4778115003613cc482812f8a4a24a208ac07100de34dc25b8d6480371aa44818841113a14a448480c901ae07c4426866f09a214b4015807100ca13ec4878fdb0cf620fc1a6881502ca0efc3b18e91121643542588219003502ee17080c901ae07c4426889d01d6213c2a1834b09a214a4297802b00de009c00e80bb097212dc0a18d6502ca38f409f84a11e26010408a812f01e239ac7098900825f01bc6b280d9005201fc37286e70e3e426c85c818121023b4c77e819304b205e470341159222223205dc2e10192035c0f880711d2212c425a806f1a6e31ec44e80eb109e150c1a5884d0cde1344015806506e241643c387830e3204540bb8133025e0bb403f86e5213608d411c80bb07aa49aa176c66f00e231ec08a806f1a6e3a4406c8065016e02d407880e7046a3a2c6fa873921c61b24743839d05da1b621b8c0eb22c90d2e268852d0a5e00ac039807100de) (ReplayFast.packedGroup 6 0xf5491185c69ee70404037915901c6374c0e38fc08fe70e443f94f4b81e601fa2ebc5d707b5327e6f085d5055e317c64f47f38f321e442e345d5882e37b47fe8de507223c746f9875f0b4e498c6ef879f20421fcc72185d50d2243fc6f044178b9604042618f4b082e022a7a5c05520013cb607c84689e4f1d7c34d8df09e3b0fc41f683e51a023c5e6f68ffd1bc93c4e13282c49e1f0c3c6f0478d87e21e322ebcfbf0bad094e15082529e1711641d34efd8a9e3be61858de09deb02547964e579bba497c6ea4dfb8b5e115407c875f1be23b4c680901f22ae37b46eb818507da1ec485e83db07be0e646fd84ab1bd2395c6f74ed381f20a94765c3f111293aa60e38dee9d3f112c6f5427b8b5209ec00180112121395e0d581af035a395a746c1ab0d76378c0db81bb1caf37546e9851703151e36223878d0536111c3084dfb80260a6c07c844700da418a6aad2b11bb91d7e2d383ef088e1d7c1ed87f1a17a1fc23afc3ef088e1d7c3f8c7b125d51d7e1c88de50032002414d80f90ebe0b1413185a707de111c374873b0fe201fc11b85d71a02376c2bf8055211237641328ddd0dae17a46aa878d8f1a1eb4975475f87de111c3af87b525d537de2238dea9beb49846ea4dc58356057a111c1f704ca088c875923122f136d61a2902a9aa70d1405481a899f3486431b4cf199e236d41f88fb499e30f941f58dc497eb138c2748bf499b33c346af816d1d193286650826904ca37ea650cdf704ce3a7a64ec33704a905ee14c82ec81470b4c0bd80a31d75324e2f38632814719c416983351926326c0518cdd1ffa1cf422040a39926326c0518909220e320c2578cd698cf32bc63e8c671955324e649817b05a60cb475d4c9383aa0b4c338833519ba157463d432d8e7a420c22041a3835e12bc0a94185888e14ba0bdc67105a60cd40c281a3014619c433a82d302f6066477a910719060cb463d8c8989f63372196c54102ca00fc66d80f3065a3374767844719ad1be66448cfa865b15042ab8cdf0892459c66f810b0e1a0cb466b417b8df2157433a80a3030a484c169867119363bd40d186f90a82336c0bd816f01de11ac42646f998f63374338867509f5061637c81a3007e0b4c1318c6301ce0612633c4af12111be633882d318ce19c41f1867505a6101419a93e0834733c46a986f919e20b4c6318c9319e2354c33992bd0346028c16a82cd05a6098c64e844098c319c46304c9d81e619c433a90f1100a1bdc19a811f1dea1ed40b284651906110c8ac4c9385a619c4633c33519b5318e338833518c5318619a8cd4850b19c419a8cd883470b3416981a301de039c64c90e318c1068e0d18c93050a319a649c6f918cf37d465646f987c63aa422041a381460b341698263034632b465090e3192643c463341a399f2028c169826319e2330c0d18c9d18ca324c41141a38ce20b4c37c867300c208b401480a305a6324c3588263034a208c0d187b118d71ba404041a3905e11946358443039a068a6a9c2d3198533e69d48cf185a60a14661c6711cad324e33a816f24f63bd237cc335193509ee15286f8834719cc35882d5229a453c04c92be830b20148be86f4814719c416983351d96028c0798cda8147009c0168cf1229a110c0c281191906046c64981b501263b2c3398907194e00fc08480310d620b5416682d304c6028c64d81690346069413d8cc306ce188417b8ce5054242a2051c0330042110c3398675033207c463185410146336c37b87b508d20f8c1fe83c919a933c67658673120e329c01f81850232320c013802d0062194c32c82cd04c6037c6788169193634740cc832119a6318c12180e7014632d437a82fd0e761cd2678c0df030a046408d8c930ce6241c6538027005a00c416681a31a3a1ac4643c0b30349068e64186530cb20c846698243196a07d46a94185804e00b432c86b10cae0b541668185034633e476582d30ce20cd43398907194e336c0798109006600840188675059a3be41e48c8719aa4abc67141a38242068c0e18027005a0b4c33883351da6337432982d519e207c267ccecb05a619c419a8ef51da63374013802d0ca60b54166816502de320c64d9159267633c62ab9332990f110c33986710c62179c6438cf10dca4472678c6710ce6179c221870d0f1a33c42d286550ca640cc17b814f017e1842678c5a519e247a467c4c878b4a321a77ccecb007e110c1f1912700f93bd6338833518e13b4e1668ed2830b06140714ed38986009c0168c7b0aba1564948845923e13b3e07991b898f731ec4844ecb80420b541698eca98f719c47678c7b099229a2767c6710cea13142678a4e9d973ffc75d4ebfa1ca1192147d2b125560a3a75dc671066a311a754c6730cea01847544eb3a15a370c00b83d893ab27b44ea8a2a9d6344fc16c478983b61e242a84db787e20f946db4ea987920e8421e4ea38206022a74bc119027d3a567ec90451fa53a46277855c9d1704fc0d04e8987824f0a743c4ef247139de04c809d234135d604f8099077610ea686c65f0cc616fa341c683029244aa200c5cb07ee1002685c345258d341e6858d751a0e09946864d7584ce09a46ba40d381a6034497e83669c8737642c38de49b1f027c04e86029ae742f41ed4d0b9a1635cc1358d8e9c7b13cc9294e358c2e3aa406c48c18bc2230431d4e13806a))) (q (q (ReplayFast.packedGroup 6 0x24c85447439b86365404a82c3802637741f085a52561035e16180d71be634040778de30356037c06e806718be3f4417b90791bb200fc25a82430a9e01ec2d285bd03e6377437286e9041a379c14f8fb50e8647bc2298de91bde0e9c0e685e9193a37527e8cd0101de379c1fb90a1010237bc37281cd0e1a43446ea42c381ae37cc68080ef1bc606ac06e8ddf05320dac16182f7230242da161cd011bc60dac14c80ef126e376401f82c304c609946ee82091fa2096c6f385a50bf247bc6f440d79a0203bc06b8dd5039a42ca85dc54f012a3772859c60b0d85428607784b708a620446f540d781ae06ac68080931bce169c22a912481af037c06580dd01ae340405b82a1054e0a6c6ee8de31bbe082498681cf0396375c6e98dd502d24a3c6ec803f2266424617b8242a0eb101c6f5501b81e60bb278bc5ff074d315e8448de690c308246ee82011bb200bc01482a11be61fc48038def0fe712dc6f347f1852a21346ef46cd8a9e377201cc10300723ffa041c1850f6a1c5a01ccdf10072014c02a8e431bca37c46f583fb0206379c2238391010614563cc87910761082e2068447055603cc1f8820b0d3600e401f80411bb237941009268841701b462f86e50dd21ea41ed85a5256209141248ddd0062082c18b831b0cce378c7da81ab037e06dc6f785151ba91a6e1f88f4a882f090c018815c87ab04148ac4223888a0e4c2114161810a375c07b83e3082a104c6f68de510c20614026c04d072203dc223806d0f621ed485e81dd26820f6c6e984ab0b4a37bc95881d11bba02540fb82a10d9a1c0c084908f02c102160428df122ae37ac6ec83d51bcd02166f387f11be602143188dde810b1a6c6f68df702023fdc6f287f31bb61fc46f987d5010a4d04111879f1ba6422c83a82f718ad0f561ea84171e2d315e62b901a9f9b3f346ef501ba2ae3762380c5a51bd60ac46ee80950556377c15c8df300d20a4c07c844b0e0108f619b8182802b06ec03482fd0e261e6c863873b002a08f2389c00f00221c4a789c0f905260adc1598ddb1bba37ec6ec873720363c4a847c1af036242366e983171bc5355e04a8de700da039406780cb019a031c6ab8d0102023f046f58dd71bbe111c14a82651f1641f26abcde70b7237c4072803f07ee01fc37286ed1aae1d746ef9033852a3c4a6abcdeb1f3e04146eb8deb01ca032c01f85a5012a317c6f38d5720660a7c1508de31be616ec2de90451ba6422625b905d8d7637ba822c31702c240fe091937aa067019c41887d91ba606b40d88dd51bc60c5c930484d9bd63e7c6f381051bae040c6808169035e02540338deb01ca0fc440884b7109a37bc37286e90fb23ed41508de3205f1aec6f9501d82d20f2a808c29504ca452c1615001896e0f2a7fec7a91df23f446f385a50b720f7c1fb8df09fe711247f94fe59bc242846ec4fdd8bd209827e6c6311be13f06037810301c53efe0d882990fb13ed604a829f0f353e7e2238de6874b0e949334f959bc21b6e1878dd281070f6c93185a50b5637cc6ed80831f1114be2ea852f0db6377a297cf951bde478c6f2810301ee11141188fff1bda008429787b1217a07748858dd29f2b03dc222854b08c61ec485e81d7095608c46f646db888a03dc03680970faa1b6c6f781b31fe51b6e36d8f8b835e06b47b9cdd31beb34246ea46db8faa01b404b844501ee44043d287d90f5a1b6c07b81851bd91b6e20a8de71bea1504841808b1bca032c06791db0db537d622287ad210637941f284628fab0a4c14a8297053637746ed87d51be517561f28de500aa0f8c044415983ea0a5c223806d01f2033c22e845b1bde37a404b81591bae06cc2a593490fb216ac3d68df10baa0f947fb8de48bab111c2314159812e111c0368f1d0baa1e7c85e908b0f3608d40de81b905ee374c0ac8dd48bab0e642ea83db0b5637c20bdcf1d00da377c07c803f00fe1b9484d817b1bb60a5c0fa8ed3046a37cc17b845d08b637bc6f49299122306f40dc8df51ba505ee78e8ddf01f200fc03f86ed0eba1b943d484431ee616941628df308ba116c6f78de9012e075c25b8dd31222342418b8dd51bc606dc0bd42c59bbe03e414d92b1058a09946ee4f73a26e37a422d878d1be5327e080927f1a023c7401f8f4a8e670de46f043cb82c2374a111c7f31bb60a5c080806d0d363fdc6f68de5072237848ab90011bb200e40fa8deb088e03e40ee83cb0f321e7c6ea90ab0e66422c11a82f705fa378c111837b24be37723f9c7f11be60ae42dc8245004640023f8c60b193e374c3f987f11bbd1fce8f18de508aa1fcc34d8ded26821e7c84581012042022c7ff8dd900463dcc15585df04893dce62f8ddb054a16bc0fa823d1bc20bf41c28de3055a117a3f8c1011fee37943f984550d36022c6f683e326821fc46f54c9f9bd637cc0808ff70386317c64f8ddf046240848008ded1bb2007c7b980e108be3dde1c28de09ee7451c4304c9f9be611543f981011fee37941c88f1d0fe20f623f9cc9f0fe53c9e1c88de4993f12bc6f682311bbe3c9c6f545d583ae1a6c6f684af0fe5021604285d50fe747346e945d5895e12dc6f68def1ffa10542ab9003247a13e2042c0df08ba37bc25584b71bda374c20a815b004202121eac3911e3a111c8a885d5193e161c6ef80f90bae16ac6ed82b90fe60f647b9845b1bd2) (ReplayFast.packedGroup 6 0x6c46b98fb48417027c22c83f31be6105c6eb8de71bca0f8c0418c5f1a02106c10585a50b5e376c95582ab228e10346ec80632562247c1228ddd0062213478b83151ba5082e1c8844700da035c8f483db02d21e846f08dd304161c146848ddb061a37541528de3012621ea20bc083010a041420c85571eee07c21f9c45901060abc7e0940287bb1114231414181ae01ac0428dd70b5637c420a90831bca05041f28def111e3fca1d3c2bb00de020c081915127a90a86077817500f907660ec81bf0366378c6eb8733055a317c22f41d987e2035c22a806d054202543ec86e503b20e9c2d78ddb2556376401f807e874f0254150845501ae0fc436741d981ae0fc42d286ce828302146eb852f1bd2116404f80830282377c08191470c62376c2d78df2828302146eb8f8b02821f542d280851bae14bc6f4844701ae01b40378c5f03b206ac6ee83a71be616bc9588dda874f033422c85f9074e1ad49f341d988b2027c22380d700da020c07181d91bb616bc6f99007056a378c6ee836b0c7d076604181d9057237746f9809504ca4b620d5c09504ca41f20a9cdc307b1050680f8dd881af03cc07b81528107379c6f580d71bb601ac0d580831ba6073c0e481d10386378c6ea8def1bae0a8c04980f7028234041f88ff2828305041f941a387ca468a0a0cdeb0106374c0e48dd5012606ac06b8ddb00d6070c6eb80f7039e378c15181d11bde0f8c7f940839bd6111c06b8ddb00d606ac0418ded0282375c07b81a3096e37bc0e981cd1bc6375493782a305fa024c3cd90a9217a05a468083f303830f8c20a84111be245d46f241a39bd605046eb80f7088e035c6ed806b0356032c4088d010382378c0e58dd50126068c1ee879b217a0f7c1f1808a87bb068c6f581411bae07046f181d31bde152c22380f701ae376c14b8ddf07ba0f8c7fa83de87bb37ac0a08dd7088e03dc4088ea31a01068e6f581411bae111c07b88111a02020c6f680d71bb6032c0d141c19bd605046eb844701ee204468080831bda035c6ed80cb054600540d1c5ab269e37c20a0cdeb088e035c6ed80850382071c0e28d011baa37bc6f180f3096e20a2041cdeb088e035c6ed84af0106375c04281c1038a34046ea8de301e620a2041cdeb01ee020c0b580d71bb6068c0a083dc87e7032c04543dd85fa378a145cde904f717e413041dd81ea03c40a9cdd7010a34020a0c1ab039e072c0e98dd324de05046f740d781ae037420b8de081af035c6e980cb010a375c0a983f303b9054e0a98df3019637c46f385a70bad07ce77c8de283bb115c17b81531be6374c06580dd1bce0f742d282450046077404340d782a637cc6e98d0104f6035c25641539ba6032c06e828b048a090c0a985a50b720bdc6f385d71a0205a46eb8de10382071c0e28dd524de37bc6f181f30299175e6f88fff0116014c02a83e31bca390c1c88deb088e175a145c0cb00463ffc68087151bae0a2c754471581ae374a145c2011bb200fc1048ddd012a06ac6eb81c1038a37546f18337053e0a2c3188df11bd6101c079844905d90a2e6ee8dd91bbe0a2c13289d283e71c3c38b90ab0f421c540f98201041237646ee825104c6099494f8dde8e2b09142d285b91bce37c422983f7193912b66eb81c51bc6071c6f781c11baa037425682450486054c2d282f71be6427438a87ff216912b66eb81c51bc607046ea820920be377206bcd0101de05a42568df302a608041048dd91bba00fc03d86e50dda1c343ae871b1bc6035c4348fcc8e3706ac0e58c5724de0542256cd0102d203bc0d58e9f106212b40018005007e42a46ec829b0542377c2b5d28f1bb912b60b4883101de06ac256807b001e4ab2256c27b00ce06ac07788312266428c6ea82a70396378a22bc0cb01ba4d321f9c16b011610546f643dd81963fdc6f282f7010a375c6f58455072203dc1f2874307b6378c3ce81cb03a6404c937814d1bdd07760428dd7082a3fdc6f68de51bce37ac0d1901503b9054e06e82450b7237c46f3824305ee16940d580cb07ba0fcc68083f708ae37bc2298f0f1ba612dc64e901502a5115e0e881d3038e374c06b8dd687e737c47ff908300a615ac721895087bb379c06e82450b7237c46f683f304860bdc2d280cb08ae12b46f781d1038e374c6eb80d7095e068c7ff871700aa1e841ee8de4895b379c255894a88af37b40e781d31ba637bc256894a84f709ec6f6928102ea070c6eb427b84f6115c6eb427b81ba05a46e98de104f6105c6ed427b9d3e09ec6f881691ba6378434e8de701de06ac03381cf1bc60a9c0e48dd5012603143e690d70ffe1e6c85e81d11bde1e0429685e90e360f8c2078f2707b51c6e6f78dd50356037c27f84fd0a821c6c29985071bd210cc1d093aa8f0316bc6f344579d3e070c0e081c7038a374c6ea8def1bc6115c6ed8d950fe620a213dcde11d3e037413d8ddb08ae374c20bc30f082d09ee2d482a503561e046e981c31bae03bc83a827a8f030a940b48dd7038e07146f78de305fa08ec3a087812169115e0b48dd700d2115c6cac0f31bd5327625b83de88af07146f182a7038e37bc22b81c11baa024c0d580dd018a1c0c3be87810c22169412492b105ee0d6c6ee483185ee153c6ee82a1012a037412182011bb2008c0658fff1a023a7c418474383560a9c22a8743096e37bc0e68dd524de)) (q (ReplayFast.packedGroup 6 0x2dc0849089218d04ae06281dd062e37cc0928ddb00f2374c0da80931bce01a405b80310106315c88090d7105204ac3d2877f096e12bc6ee8def1bda08f413085e90bf237a41cc84250a0614fc2ab835906d6375a062c1dd062e37cc0928ddb00f2374c0da8de7016e042401980e105760ad46f18ddd066e03140958183089a140c6f4862b08650c5e42980791ba604946ed8de708aa06d405b809300d2435c3ff85af0c2104960188125062e07741e88dde862f315c18b82b1056e37740958de2862f20c4092c031024a0adc154cef90485049642980791ba616946f181251be216e46f980691bce11540da80b70126435c3ff812b1bba36342f48612825701e46e98093036a042405b80690da504966f18de71bee01e40be85cb02560ae442985a51ba606d40498de700d202dc86b87030efe1e840928deb07de0f6c1cc8de906b637742fc8d8c82574ef468685bf0cc204aa128c25100fd09560978251800e08d2092c0312121048e86382f7048d0316391873b03f60bf411a40799bce031403c8df30572376c09182b51bba420417b83168247031403c8df30572376c03581211baa0aec6f182b51bba0cdc0fd82af1bbe077409180e1012602dc08480330e721cec85587210f3609540c1844d0bd2094203cc31b0e7203140928ddf0556376c1548078863704846ea80c5024a377c1568de30552377419b82ab1bb607ec09180e1016e042401990ab0e4209540c185e90bd6094628184331bd104960928ddb1bc20c3c18b41259d3e077409181211baa024c05b80831bce16bc8dd90a680f337740fd80791bcd048e06280e1019a04846ea8027005a06e40d681b71bde375c6f19007010a347415b8df31a02377c6ed8de71da637aa062cde7024637cc01680270106094407180e5018a378c18d8ddb0242375405b85af08aa14146eb81ad02491416072808524fe0be678e88951a01049604990a705ee4572091c02d004e020c12880e301ca03146f1831b1bb601ac0908dd50126049409180b7006600c462f86b70d76199c6f781b905f237a422792990a0e435c381875721161eac6ca82611bba420417b836706d20b3c1638dde85f317d446842519bce37ac18d8ddb10a609446ee844300d604846ea8093016e0be46f9845d08b637bc6f481b90a0e1bea17cc1fb088604846ea80b7004201e42d787411dea1e840dc82f91bde0e6417fc4591bd109460628de304a237841868dc485f3110c06783db10160be2128c1211baa024c05b84430636376c03587030f5608f4018825104c10be668083e3010d09466f98443012602dc03590d70ffe17a46f385af0c1d08f6221803108ba116c6f38def1bd2141c1cc86ce818b0c6c6ed806b0242375404980b7021200c40db852d10a60314392823d0886117422d87031bce37bc6f487ab0a0e34ec1cc8337109a109211ec0c50e4a14b442981211baa06dc18d8ddb021200cc0188c571aae09446f48d5504c240346ee8503047909462968d5710a604846ea8093016e06dc18d8ddb00d6048c0928c5721ae1d24062877d0e4a04240188c5d18be17dc1308ddd0d6a07ec19b835b04a2199c3a2818305fe0be42af86070a0917de0358c5f0bd21ad433385f7172d355e29688530242375404980b7036e0c6c6ed806b0066049462b87030f5603143928109006237bc6ab8de90a0e34ec19b8ddd04c236562f484250732379a6abcdd511a2355603585e90bf22e5e5cb8ddc818b214c0908dd5036e0c6c6ed806b012602dc0628c579f3e37aa296c52d10a7035c6f5484d8bd209846ee452d9be604846ea8093016e06dc18d8ddb00d63a7c86b87ff211621346f787810636376c05b8031010614b42f482611bba46ec429484d9d3e379c382831b1bb616bc0908dd5012602dc0db82f7214d0c6e787831a8d9f3f7421243178106057a05bc6cf1be60c5c31280b7052620c601882448d9f02dc149803104860a9c6f18ef9016d0c6e0188242862f02dc1498031048602dc18b8df3054e07ca0aac31b02a90c5e05b8293021200c4418845d08b637ac6f38def1bd2213412582f710d20c5c6e984b7029a0c6e80a81d6862f00c405b8293109a092c62f812506360c5c6f193e90d9d21a61f885d51a0121363168831816e0a4c013802d0062020c07182611bba0a7c6f182451aae3f923f9c2450f9b16ec9dc40b79bb60a5c6ef8083005a0a4c3f98fc11a020a8c6f180271a3a375c0718deb053a37741528df3018602dc0188c5f04c240ac168836705d21aec3e68def024a374c9f88de68fe7376c1528df3053a377414980310c5209823e6c6b70bee199a3a1c6bd0cb617f2399c1bd03723dca38dc1b31fe51c56020874a8d9f0a7c6ee445783761ba403480d71f6a377437287a9001e005c3ec82a30532376c6ef86cf1a02115c95846cfa56216e401c463f837601a406b8169095a18fc37286e90f521c340a780171bce111c4058fb50b4a355231fc0d700fa175e1f88de6895b06ec0048005007e053c6ec871725561e8422bc5a51016379a20bc1bb1ba606dc6fa43f38106056a026cde707c60fcc2d285a70b5e37c46ed8415255637b46ec804d105d0fce6f38391088e0f8c18ac3db217a1ec4417420b9bca379c1c8844700da027c1f180d7010611641f98df3082e375c105806f02063f048a3914f055a376c6ee8de30b5e) (q (ReplayFast.packedGroup 6 0x540418dfb1be6116c22e8de91bde025c1cc88690e66151486b87d90f3616ac84586e5217a37c41ec900109560bdc6f6825123be34020acc297057a116c6f4845d1bde21a404b80d70886038404181591a0200fc0bd82ed0366375a095cdf308ba37bc03680d7088608041048dd91bba0a540d58911025306f40df908c824f020c8a3891f020a375c6f581259bc20bdc187830b1ba618fc6f141238ada1682062c15b1ba502de00a83f280f30aac1544039a05636d414840159bce37dc6f58015024a375a00ac015024637cc13d812b1bde214c06280391bb6379c03c8dd300d202dc013802d010a235c78e8d011bbe463c093879f0f42422c3778255028a0202093cde71e3a048c6f9812b1bde021468080791ba602dc03480c5002a214c13d918f03ae3a346f44125802a048c6f9827b10a6031401c8ddb1bce01e46e98069016e042401081af102242b43cd8d0102d642f40e041239bd6379c01c8ddb0b5e214c06280791ba602dc09281af1bae021417c4015818a00e46ed8de700f2374c05b8853024637cc2d780151bc60ab46ef8f131bd5048e06280391bb601e46e980b702120aec15a8de31bba06ec17e9154818b214c6f380791ba612bc6f680391bb604ac6f780c51baa009c0168123035e06ec6eb8de3010a155c35d8d011be6049c6f58ed31bbe4a441be933a824f155c07081892005048e01c8ddb1bce048c6f18127055a0acc15d8ddf1bba37cc04a81fb0b5e4d22093c12904f6049c6f941298072376c09482f70246378c6f3812b1bde078c01c8ddb018a375403c8dd300d202dc0188ef5210a37740fa902b24be3764947826306d241fc6ef41e38b5e40ba094c1231bc604ac6f78129205d048e6f380791ba612bc6f680391bb601a405b82fd024604a46f9827b0f361ba439d81f30b560f4c6f8873504a2078c6ec41f3816e00e48538dda83c7407c68041298072376c6f380b70b5e429c093cde70072376c2d7860b025637bc0628dd50066025404b88a71bba37a422c8517086617ec72441238072376c0958def018a37546f3803301c2048c04a80971bba37a415a8517086637cc2fd85af1c92229a091c0391bb601e46e98069016e1e6c39d81231be60ad48408ddc8247379c05b85af047500e601c812300f2374c15b8de303761c02091c12b1bde00e41588ddd057237cc04a80b70556377c0ee80791ba601a415b8de303761c0c3d581290fb21ca486b877f01c204240188083024e375c1b58123037614fc2a081e302920d62094c0c51baa379c2818517105637a2093c0390562377404a80b70556377c0ee80791ba601a415b8de303761c0c3d582b91be603840958def018a37546f38127095e37b42ab828b200637a4281882a824f00e41558ddf03ba01e46e982b71bc606ec1588ddd012a02dc0848031024500e60958def018a3754094812700f2374c05b81090062317c429823d007237cc3e6827b04960bdc86381bb030500e611e8deb1bce01e46e98109006200e468083f1106216941ef879d2026090c17b932b03e508f66f5812b1bde03146ea8de700f2374c05b8031095e37b411e8147058637cc01c8d0102d2375c2ab828b1bd2091c41942c3818a375409481270062317c3f9423d9bd6214c0628dd50252049c03c8dd3016e04240188c5f047a34040428dd7035e00e46f987cd04f6092c17b90a8807303146ea81291bce00cc0108027005a00c462f8243048a45b42db8df100721d7c6ef423d80f2374c6f58853016e0424018823d0dfa06ec6f1803105510a2e22c8da4847b379c1f8812b1bde03146ea8083012e000c6f4807d08b2145c377853f0f6a447a095c0310256376c11e82b7212204ac6ed823d056e01e46e981bd1bce12dc0628dd50252049c05b81090062317c0a687170f42214c8638095012e004c6ee8de907c216946c6824b0bf60c6433342478b4a091211ecde31bce042403c8dd3047a053438b87a1215e04ac6ed81bd096e01a405b8853218e3ed4161423d8256376c17b80791ba606f401882470e02090a095c0791ba608f417e812b1bc508f66f3823d1be616bc03c8dd3037a12dc05b810910a61c4c863412b8256377c11e852705ee37841bc8f71066508f60958ddf00f2374c0de8de7096e02dc0848083055e214c13d90c7047a0bdc17e8dd72516378a13dc031012a025c1458ddc847b04ac6ef885300f2374c0de8de7096e02dc08490ad218e05a417e8d01074e378a095c0791ba606f46f384b700d202dc084802103ba04ac68080851bae09ec6f9823d215a1c0c0b587a1038337b40e08088847b00c411e427b83ba01e46e981bd1bce12dc05b85af024904ae0ee80791ba606f46f384b7016e00c409285af0b5637cc6f8812b047b025404b8ddd1bd20ad413d412b80f2374c05b81bd1bc2379c25b8109215a431c0b4928105ee0bf46eb8de306f64482092d1f70a860f82062c0c5062e37cc0928ddb00f2374c0da80931bce02dc0848027005a020c15788530256038c7e081051a02375c6f58169088e1edc8548def05fa060e35d8de282570c5c6f980791ba606d40498de700d202dc221845b08ba1c0c6f48def1bd61e841cc84b710d20f62062cddf00f2374c0928ddb0256378417e8de305ee03140418c5f06ce0dcc359412b9bce37dc6ef812b1bc6077418b8df300f2374c0da80931bce) (ReplayFast.packedGroup 6 0x375c1fe8169255a01f20a3c145001e0bdc05b8dd300aa0134680814724fe375c1b590e8828f0154072804d1a020ff4893804d024e34020a2c0b71ba606ec02a80e5009a340403387d90dca37ac0a281271bc9051605b8dd303760134680806700aa03943ec86e50192031c00a8c5f024a041c6f08309062204ac6ec8141993e379a095c2010749049602a804d1a02041409240d7816e374c6f181bb00aa03940268d0126aa0bdc05b8dd31bc606ec02a80e5009a34040b48dd724fe04146ef8de707e2035c0018011238604ba094c05501ca013468080671bd60fc48c780030d35015602a8de6824f01041fe8f4a818b06bc6eb408985ee005404181450795021600a8083028e031202acdeb00aa02146ed8297009a34040ee80831da605641f884471be602246ee809d056a038c0388dd3024e20dc06bc0670fb21e6c176918f0dca1cec0038081029208d2044c0851bb6013468080551da637cc0ac80150112378c15d80d7024e374c8df809b1baa06e40d5412798be06d40d78dd50e0e375a06bc0851bb607ec04a8447009a34041f88055052e0774033801501061f643cd918f0dca1cec040823502920312044c0851bb607ec04a8447009a340402a829703ba019c00a8083082e1e6c39d823505fa0312042c055010a0ae486740859bd601cc02a804d1a02020c0428df122a2101c07180891bce1d7c6f9812b08ba116c1258def1bd20bdc0948f95096e05540eb80050f421bbc34d40899be2379c2d28443009a3404203805503ba020c3af8df308ba116c3138def1bd244dc3cf90bd0eba1ec4796882f0a82375c0f883690b120b246ee82630dad021602a8de7010a16942dc8df3009a1e3468040859bce015415e804d1a02020c9518dd9007e1a6c376875d058a0914095931e80ab377c6f38085009a34046f580d707e2111c02a81411bd101560448083013e451c6ed8de700aa37c43188df31bd60a9409341418f2e44da093c04d1a02035c7654125824a375a044cde718be049c0449396824f098c02a8085088637c40268d0118be18c46f98deb0d6609e41418ddd1bb207dc0ec82531bde17ac17f4089a37a3782042c0851bb601546f886310f0237ca042cdeb0b4a01546f892b11bba020c3188df305564c7c6f3804d1a0210341f881d91bde11643018de90bd602149cb8345051d02169558dd905a628fc4fd89e50bc6427a02ac04d1a020054041915100aa16940428ddb024e4aac4298dd9007e379c2d383f71be601fc22d845d0dca37a46f787a903ae378425b86db2001021602a85ab1bcd015602a88a500aa021403985cb0b861aec98d4085809a34040398ddb1bce214c6f182a31bee021202ac0550b9602242e1808900aa45442e58083228e379c6868deb009a34041fb9151002a317c06b81411bb241e4100868f074a37940bd80410f421bbc7a54089a2a2013468080891bb6049c9558dd910a605046f34153841a09120a0c04d1a020fdc01f8443002a020c8f7807f1bd21b9422c87a91bde0f7c64e8f952001022602a8df3009a340415288531bce1154042c3f710c901568a8804d1a02020c1578deb01c6035c22d8de71bd244dc3cf908b0c5a47bc01f8dd92556376c39b856a809b020c0379151028237cc0f18055009a377c157861f01c501366f5805503c616946f381411be601346f8915100de020c22383ef02a60ae4071845b02c237a43d883991ae501560f181411be602246ed85bd0b7601346f881031bbe37ac6f383ef088e02146eb808318be01546e981c11e5a1ecc3ae882d208a378a02ac0891bb601346f881031bbe37ac6f383ef088e03940f185a500da02146eb806f002a06bc0c18f2d0f621ecc3d690bd0eba0f6c0bd83df105a004c1cc8de51bc61f646f4805510c238720c1c1e3028237cc6f581031bbe03942d28de7009a37c40428dd70a9637bc0f98299030507ce0d783ef088e01b40f987a90fb2004c1ed41f387de111c83040899bce01346f88deb07de111c0818ddf01ca078c2d280851bae0a5c11d808883c7379c0268df1010a375c0f98ddb0b56078c07281031bbe37ac0448297088e0fbc11dc1c126ca15120f1cde7009a37c40f98ddb0b5605046f99151010a375c037808302a6377c15781e31bd6038c6f4844707de11741cc83151bdd054e6ed915100de020c0a980e302b237aa0a9c04d1be2379c2d581411be602146eb82b5057637746f181530e6d082e02a8ffe83e705046f980851bae0ae425a92b11f124a8c8478ddd004637647ff80951bce01b407281031bbe37ac14a8265088e41f20a9c73b0eb620b20a0c60b009a18ca044c297088e0fbc2d58f2d0f6242f439d919c809b379c0268ddf0faa37ac06b80851bae02dc6e981af00d2111c0a98ded082a4e646f283e5111e1e6c85e808902f605046ed4153888e06bc0b583ed095e054c0098eb282a705ac1f68152809b45440f9804d1be507ce6f580851bae020c0f18de70a5e37a2026cea323c637946f580851bae379c026852f1bde082c6f441e388b60abc7e041c1810a375c00a854b0357442c6f74153835e12bc0a9417b888e0f948b94089888e022c8418089019a379401183e5072209142d283da82c302146eb844708ba37bc2ea854b1e5905666f380cf1bb605ec6ec81591be63b4c3af8d011be20584045417b852e01b406b8443019e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c4d242918522135c2718bb28523265c2648998851f243c31d428b9132266c5db89a909aa2f920f9c4a103e5078e0f18ca11bf10a0e34485dd20e218747d3830b0b8109f61908323056e054a13dcef31d4a05a46c142758cda1eea0fac1f50d810956293878884a719f4128c66921b9091e337880d0d5e1f943b482468497182410e87e10ec6091e697858c80ab015433092368487133c1f4423d859e001a11dc447102108de0d781e0846b158433f8650841b0b7c2c942098d1614dc31686bc83f70eec2d141f78b9a19e43ac41f587120e1c46b86be83e7017c72a83c883c702846508e9d04d63aaa0eec0a104ce38ca0ecc26b04ce3ca20e0c617124906fe34586c0835745dc36041838546406a0bbc44f24f9058634d8447126505662f792c10671055634586850bcd053621791b0828f136c852414584ea16320a0c2d30c7504ae30d8618825319ec52840d78702035c27184e917c904964af906481af0e04608838109ba2fb2064ceb71cbe05946d340b7816e271c4d884c5137903160e692428187073483940bfa79202fc71681731a7d02fe0b681671a4502de05b92c9135102de26d8d84811319743328320810b33c41fe8dba810701cc095407b9082336203cc661247501de16e84b3102a3f6a02ac42f0c05013601b8fd7265100e622481bf0fb1005615d929280233fa416c400f9fd2438a003c3430715001600a82f70022376c05b8dd3000a015400390791bb21fc43664007809a003c00340158022376c007800500aa00e46ef82950532377400a8de2807300446ed8005016e374c02a80391bc601dc6ee87f11bb2080403c40778072378c0088efd1bb500561048014807301546f580111bb602dc6e9804d1a02003c6eb8169000a030c05f80e5054e12b46f9807b0dca115c97740159aa640aa008c0b71ba60134680800f1bae05a402a80e50022376488e86ef0f6a00141518de3054a37cc6f582971bbe18c46f88407105e4172008c005052e377c14e856a801f001402a81051bbe0a646f182951bba0a6c6f982971bb6030c05b8dd3009a34046f3800f0dca42247fe400f80aa04146ef8de7000a0a646f182971bb6327c7f24007820e0152002cc57000e376c03b80b71ba60134680800502d237846eb830b22e1001605b8dd3000a031400281550dda1d7437287a900ee001c6ed800f01ae377c00883130632379c00a8dd9010637741048038810701540729032802b015493f80cd0192031c00a8c5f040204ac6f2824702f5004602a8005016e374c0da8dd500ee001c6ed800f01ae377c07280cd009a340404180111bba40447f2401183d2497a002c077000e376c00780b71ba60154072804d1a02019c8518005007e42a46ec82f70289003e05b8dd300aa0394066804d1a02020c62f80950172000c0078ddd00f60824372902b0e1a053c6a981772305001e03b80b71ba6013468080850dd61cbc6f0800706d20dec6eb81af2191001e0268d010106001c6ec81f500aa03940668077010a1b9484d823505ee00440928ddf2022377411b80b71ba6051c92f93a1036a3752008c0b71ba6001c6ec81f5010a1b9484d82351bc201dc02a80e5009a340403381690112375c3ec837b002102160038dd9009a340401f80b71ba60154072807b02d2375c0a0927e800f02dc6e98055019201346808015029a05a46eb927f02b21b940938de5000e1d0439d87a1010a025404b8ddd139637a2042c04d1a02015405b8dd302d2375c93f80e500ce1e6c0428de707e2463434d400780aa02dc6e9804d1a0205340b48dd724fe05643728007046a02240a481291bcd001e0268d01000e05020acc077009a340405b8dd3029a37840b48dd706f60154072806718be426c00887d9011242046ee827d0d65004604a8093002237746ea8c750469053602a80e5024a377c0ac83691ada0154072804d1a0201ec0aa8003029905660928ddf00ee02dc6e98055009a34040a3814d037a06bc6f78dd724fe379c769902e82ab015405b8dd3035e375c93f80e5009a34040408f1d1bcd05360928ddf016e374c02a80e5009a340403387d90f36428c73e86e50e76001c040823707a6379a0a3c0b71ba60154072804d1a02025404980b91bba375463a9094824b01dc05b8dd300aa03940268d01020a375c0d790951bc20bdc1bc80d7012a024c72b40d7816e374c02a81051bae06bc6f580e5009a340403387d90dca175c0404077816e374c02a80e5009a34046f181bb00ee377c0828dd702d2035c9aa8dda80ef0154072804d1a02019c05b8dd31bc606ec092879b0e761f6437280d71bb60bf49aa82551bd601dc0a0c69b1bcd035e06b804d1a02050401f8dd9028b080402a80cd0485050606b80b71ba6378c0dd804d1a02019c02a80e5024a1f6437280cd002a020c851901d1bae24dc0a08dd8824b035c05b8dd31bc604946ed82fd1105049685d80d7816e374c6f181bb00aa0394064804d1a02005417b80d71bb6051404a8097001e37746f48209028e37941a68dd9024a49fc6eb816902a9049600a80951bba082404b8de900aa03241a68dd90126375400782f7016e374c0dd80e5009a3404092810702aa4a040a086e50e1a379c0a68def0aae0a2a0a0c14100a905560a790932239051e0a2800f00060bdc05b8dd303760154072804d1a02051c6ef81051bd6) (ReplayFast.packedGroup 6 0x114c0f08eb502660dba1a7c0ef01e239aa17ec07d0dd61ba43978d5908120dba16dc07100de34fc25b8da28307130c1f4881f0f16204c3e0867b106a1504039806f097a12fc0c1836f06da06bc07a81e10e5a1ca437490af00fa20646248d831d1e11d41ce92a0830720d42a0807300e201bc0328347037604cc18e8d8327f621642ab834f1de63d840778447213103262a083e310ea0324433413380e601c41a382fd063a2162064c07100de19ec26483e91d7236a440f878b019206bc07790cb03c10326039807100de39ac1b782bd068e3dea03dc48500021bec013801d00f60324433813f09923982064c6fb000221d203dc4c310ea219c41f885a80033e6c37d888900e201bc013801d00f6121409f80bf2702238c2ab800111a624ac09a8e2d1cb612dc731400180e201bc00e8027090a04fc05f93810aae01cc0648133026a0004725413380de01c400e8027090a04fc9c081d500e61c0a064c07100de00740138485027e02fc9c081d509863f6440a87631cde231c0a48e2d20ae23d203dcf9b07c62224039807100de009c00e807b05b6231409f884527020754064891d1fb6205440f87630f160dbc1a3831d11b64b8c0a4835102663ad469f8ea5088e060a16dc07b1f362224038806f0e0202fc09682db0e260c5446347138cfa3e6c03782dd21ee172c20e42db80e201bc05f812d108201cc03882db0e0722d4463831d1fb60d1c87042db80e6009c381876f05e2235416d82c28e0701cc03887690ec6207c3c28fdb06de23741a3831c80f73e6c37d892300f61c06277801a80f719d4038806f00f6448c05f46fd8942047a36dc6db1e811bee7cd86f38bca3e9a36dc5af1e9107d69e781f48da7290453785cf14e516962d28e6d1b911b3e2fe8603056a09622ddc2b30b75169641085a51b7d1b362b882010b39194696585c7a49617b22bdcd4513e9151e04d8d968a2b1d54137449f8ca23e8a240c2651c1505ee02383e5072214540bd445b8122025c701442389de12a206bcfd7094d02de06b80b687bf199c01bc48108fe00da1eac44b08d10f3e2ae81c70ab109de24f900484af4d2c2ae42118af6095c2ff412180fe151401e80048027027461b400180260004731406b812644e2000ce5f08920f8c72d82111a4603cc000806b1ca60a5c3c18e65081e3964893812680d703cc22483e308ca01ac3d887af0f5a42f43d28277096e38b4883802d024238e404981b90fb20a4c15283d51cce116c4258e5c84ef0f8c8d183df1cb216ac2078e648003348c07984491cc2151c000874a8423396c72f844907c608443cc90bd0f221ec413b8e610a8e118c076873d000909de03a83e30822105472c8e650722171c97583ce8423112410840139cc6397c22483e31c76364407b84630f621ebc85e87a500260a4c14e8297054a39447298e671cb609dc72386cd1a4608462118e5902f608442d58e61082a3992211c3e30822104c7308e65095645ba13bc20304ee096c1e885e91cba0e6421146cd807e1d2a009ce5f1b22398c22483e31c7603dc23187ad0f6242f40d9806b0fb2024c71c80131cc6397c22483e31cb60f6425b8d091c591b1e2f289028d6f442c193465189be136c5534643843a403a265c64309962614264897e8997132c2718b508c8725f45a284d7169118fe35f88d70d81189e8b48bd909a2268a30fd169137a2f242738c108c374bfc56a86071865045631881148c330d8c317461391b2198491940db82fa036a308c4cd08e614a43ee460f8c2e1af22eac69f098617522fdc66b138517de09a85d48beb19f487b45eb8cd21b1a2a8d37113f114ae96f8b0c82871f4c3c281db20b2050c2a840db81b60dba19dc34905c63f646d692b7102a207c0b181b302164e4c3b8878b215e3f4c19d836d0e5a025414a918701ea33b429581e08baf07140d545d5a6c636622e0c349067516fe72293f91d3116f676c8ed11daa3a144078d4c85470a8c14f8f5484fb0cd413e42f38f7e0bca2ddc65f0cb219949f343f3835a0fca0c2c0f7030916de29290268b4b0fbc6db4593868644f2137c60704dd020607880808b13112c975443989de10e20d1c447034515d6073877a8ad70b4c8b5454580762202108c4ab0421150e04886f2831707240c5452f80de487a296c66d23c1141e33786428a0b1a9c71444c58c0e4952259c609186912b63048d8688af4c0c8c8445586824e3a154c2a926b5110e26d92c8884b1814740441785ce436a206c5d31d59031628b80c487f3017482d43f381d207821f3c1b510790f8616f8fb887a30ad42fc9200810b021467883f507da0f9c6d94085810a0f441ff83f91b710f467d684051b6102160428fae8797210c7c843a7827a04ec2ba42b7877610da124c2b704910e96980850a871b147c0cb843c87030d2418d4373a6261974901436b87820edc2cd86610ae2129c7418ea686b7178c31d43598c3a24921a6c20310e50c8e29d91ca863f0904109431b85c6412a18cc4f109490c5e1a38ec8862b135c92e431386c64cda188c0ff267d0c26056933e83df14e429b82cf0d7648640f7838c810b02147de42ff8bc60ac40fd83bb0ae2089c02c844085f308941d58ecd102a4fd440942ed8c0a182454e42c98a7a1d0a162c0e30a7618a43a142c38d1a0c7c47e8322857719ac3368bb885630eec91d42a98522)) (q (ReplayFast.packedGroup 6 0x1ce03981a68eff1b048cc86be817702ec1c7477d961e25bc26b8b048ef72f7c4ce84d717851d7e78892e3042a1d0609687408eb70eac3acce7108e91d26335813f201e1d1410e895c8e8b1fec0a1431b8692076c82a831a8e872cd45468f8115c91d0692c8f7d26dd1cfe5848521160d1cde39b8b0e8e770d1487647398cc2172239bc21d155d1cd629c8735279a1c4a39ac2d7059e1c4c99a46df9aa21b7c12140d78a7e033c9cb87328003000406b40138002004a0fac00103e90f7e00083de806f000401b43f980020fe231fc0010c7d0e9e00083a683df00040f7428f80020a3a1b5c00106d508f6000823c82570004095401580020052026c00100991cce0008cf885970004165472f800245b2396c00124391c9e000886e8e4300049e7471780024f72389c00124311c0e00088d68e0300049b946fb80024cca375c0011f391966000929a8c4f0004997461f80023eca2fbc001229d17d600092908baf000493845c580023472282c0012299127e00091f487c3000490b43718002486a179c001200d0b3e00082ce8593000480440e38002038a15dc0011fad07de0009342828f16341b887e880e328cc0a39391028e01c49248a11057607dc51d8a39059215e429282f3027e149432189ee85e715e409f8aad154629e4470856308de0b7c7398aaa859301c40a39249029907de29a92d7097a0bca0a3ca11028e07da0dfc0010c2e4ae421781bf029a0b24726414780e2284415d813f091e09d40a685050af2051c5ec8aaf093e2c3a0a3c13f17f2051c2928bc117ae2c24296846f0cf6158c1f041478af204fc4038825102e360429685c50ac6051c295caa325ca2c120a3c13f08de19ec36c814705be172c29545c5827e359c5e3452d87d22f02282cbdf17aa14145548b0b17ba1494303852c829b185c217814d20a605e432d82b3240d151e00083430c2e4ae435986530646481c9e7850785ae18da0dfc00101c2033c06f81be897f185c8b186bd068e1a346d68b40897b00043469332893f14943214159849e0562218c36d049a0af498442758a6a3eea038c071272209d451943098002454429c914d0c6e185c184921885e71a146c585d70ab509d60388671057604fc7f682f3142228ec13a8aa517962c1c30484bc84eb27bc13a89d685e719c47f6813f11c22844218842709860bcc5528bbf160e2f3c10e846f0cfe0b7c2b0917e884f000434293d322a219c4351855d0ab20c9490b933f06c6481a179c6711fda27bc16f8427043a251c2918471026a0bcc81444278bee257213ac21d0c12148c213407180e22d940fbcbb9177a123c5508b0305be087447781f70b964b7c5dd4071891e01c413a8bcd17a62c1c5528bcb0c12087492d84db0a0d09d625f848f00e20aec09f852304ea35c424f85050c12190a282cd9317a909d62e282750c122abc5538547154509d6291813f04ea2c3c3218aae84eb148c238813f2016209440383ab0f8e205c6c085f50a0a09d22facb0d22920e922e2cbdf17aa2f0c2a3c52308e20fa429488150f721f242e283ab074914b609f90231afe0e6c5ed448f9fda194c051936f2612080c247826184c221cc15986be891f3fb405192b480e312fc15d813f0a8e15ac296857900e22f4c5838aa502522f4410e848f201d01c61548579027e148c2388f83075610dc20f80710a4e3eea296c13f179a2f7c5548bdd0a46181c2968bc28af318243028aac8ad7185c31985e702aa15cc9e245479fda02cc8f880a31bfa145695a90c0897f2dbc5b4852315ca1b144c344bd843a496c8074431979a2c2c4ce852312522f0a213c13f201d108e68985150fd1102600093d31c990e762e68a3c8737172c96f43518ae61894829434f8b2a199a162c96f043a267213ad2e5154d095e2b680d8844313c4110422d800215e2110c5350ab1078e29a86bc837f10c416241418c4e187a09fc6a91421045e34581bf0d7a0d1c30583390c9a17ba039d3b5035101c63538fe680df0ecc251402986fa117a013c00101664dbc16682d524b2069c2a391f10852109c9d880312769006e81f815a8003006c9c88000803b0e441d7401b80363e6c0378e75005200048e8801d1d22224200ec06f004e0074242813e80df213c000801b1a5600a4000807300e20de403781e30cb21c9a037c65303c501962378274805321f44548f9b00020d3c0a08f9b0bc6172c0378f9b115220dc000834f0cd2019400e8029113e08b412b92090ad619e476685610c16093440a881b10261d8c3b887ef0b6616d444286a905be481486a91970db2045c110839b0e7d0d3e43c93ed113e23bc2e5863a80df3e6c454867d00de20541a78763003a00a444f822d1e424dbc43c434fa7da3e6a037c06f0d2a1a5c2e58fc685fb04d469842db9dda3d1c2a58f4283c73fa4000418386ba0c9a015cd071c1e05b40f140018056223400d8001030613d44544257914a177c7cd4183830634d400088a88307000445485e51f3504ce16e8f7e81830d249d68fd2800343d4000407b85ba17d2000cf9b000201ec431801b09de0304064c257084503060008f9b00f60ee4431407b80f6000442b407b80023e6c37d888900f6006c0988137025a0f8c03980710a820324261887510ce19ec1f4846f103e1e2c0c1852705b60d3c06093fb1d49030603e86eb0e5e20d403882fd0182) (ReplayFast.packedGroup 6 0x45842ce861f030604643c08335239d060e34881ef0806172c2b887a10cc6198433981828f9b172c8a884030b3a15c43d086630d1a16141ae930f064e1adc0ab827d859e18ea0c1c68d030609f2007c5cb0c76003c22047bf86c6188c99b47bb8b96168a3dbca650a4a292a1fcd1d10ab50ede2e583b70ce645442cd86610cb60fe2148c2910ba2134c52b47b38276129a3d0c2451f1243ba36fc6630dbd1e666d48e6102de3c323c0c9470ba2254a113c6cd1f124fbc113461fa2a2172c2d183b50c3d1b7e102859c8c032f9c2918c068b9b40d408e44978d1a0d943c04495892e242c5f3440d881a2fa426b89ac881b138c26489b886ff14842928bf0851f182c99b42558b96240a0f7c39b03de0dfc4a88a1914d619e41ce828f09de292412a89f686ff0e6c0f7839d0b9a286c2e6828f09de1034525867b092a27e20f7d3d703de0e6c1bf86230c02254453185cb145629ac0ed867919d639aa300d2d10b9a254c51681db0d22172c31d848f066a08a44fc89e320820874776437f85fa173496884e912a50bf64a884e914c507be0f782fd27ae1aec49d41ef85fa45442e593d7261e07bc39a837f0c750bf6837812483ff1aa417e4125873604940ff8a5512a227dc53186df149107fe2e6840d149627e40ff8952881b173452b4125824a17345fa8950873b10341ce840d147505e60bc86008f1b0d0c0d4477da16227ca3b6c4d314a91d3e33a82bb0e5d110e2218a43099e291a3a4c36301c51d0e26984eb12951cfe26b84eb16cd1cde33083a709491c6605190968d5f29fc4fd4311862218ea147d1510b960a3a341d0410ab90a3e2ac828f0ab90fe61fc84a68c87190c4b884d71621190e26484e312e516461f0855c8b03107c99644958d5211bc264866907d220543b182df21aa160440441ff88de04d433d83e9102a1ee424a858703fd1616987845d124915e6354904e892f135c26489aa884f3f541b642fd8d4a2e2a138c52308e2125c3b7425f868a321a12ac4e305f908862a785c280e309c403840d7a54a097a038c07104aa035c23c8585044228ec0a68a21142215e451c89ef13ae251c51f82df043a076c1278765250e0d1c3fc90490c164a1206bc255084e088451d85850d0a035c5108a110af228e44f78a37128e28d429084d10e91035e34286172572481c7b8836501ad109e12a84270b0a05342c844278b0a095411084270b230cac7d385cb0b21109e3428617240e1e847b8422180e2095411084f1084d16463c689d682b30d240ac4585920201c2296c617058a3dc225fc8130d250c2612787fc84ab0954138d06f00e10956138825513450be62b086790cd20be2162c537061109c612a807104e224044ae427192de267430482c511de2ccc2e592df133d0956138825500e212fc480852d172a2abc39b8b0f17b22dbc86a82df03b614843b3876517a61fd41a38799029a4cdc5f0860b0ad7093c942452d9202050427f856b0b0a16443c288151fb636042968bc520e20d1c82c8b8e8b231d8c3fb92f712021cfc23c814d247e41b44fd8195049e39a420f851e8b0b2b945b58b67043a148433d81ff20ee2da22b5ca79154e2a8c5468521107e41dc55244bf80e209c412a8bd5161614845e68b6d0f662f7c27f8bc3247e04b441f427184aa12fc17b827100e219d47f6856b155e2c3c3cc8bc91e420b74341456b897e09c403886751fda04fc2b584d70efa1db45518bc70ac616422b5c4bf05ee09c403886751fda3f643a1881510261dc43b5856b0b0a2a5c7c08af48b0b0e047e98aa3049e2f1a25fc27100e219d47f684bf0ad645442c2427197262f7c585877b178609c416e8149256e0d245b645858d1a4f4c25e85390a6a4cfc05583138e260c4c07144bf95b62a0c59a87b7043a4b6a138c0710cea3fb4356891717be2aa45e18b411fb61a3425e856b102a4f4c29c8535264a2db45ee874f014202ac12782710e26433a12ac64300e2240412a84bf0b0a1ecc3048aaf09d22a9a2c2c5850c122a5c5578aa70a562a322c2cb9317be2f545b6852b83b639e225fc255028201c44808e7b027e12fc35787fb0ed220547ec8aaf1e422c3a25fc13f25062f7a12ac071120214ac0a082550c1215e454b8a83155e29e45538a8d0c2e1a340a193370ec60d1c86a85851ac509565c98bdf16822f545858aa916da1a340ed81430c0e1d8c5ee90d5097e09b412a452b828201c473d8719120204fc3fd88150f7e1f34346852b172a2c3c3a48bd88a573f6c2954719827e2e4c5a08bd50d1a1d12321c71900e219d47f687bb0faa1f4c32147d58cea3fb43be87d509ae2e545578f210ec21dac1c08b6e8fab04fc7808aa28edb19d47f6856a8c873fb417b87bf0c8604fc3b68bc88e3301c433a8fed0f761c643e9c56b0af11c6638c8b43167e135c3e647198f7601c433a8fed0d1a1f4c35f86230e311f4e1b187198e32130c0fb891312351c663df86430a562f22321c13f0fa6190c09f8719161d1f4e09f8719155d1eee03886751fda1dec55487bb0c0e15ac5ee47cd827e1db45a147bf827e2dbc38c8b668f7704fc5ef871917851ede5a1897b1fb62cfa3d9cbdf1d362f523d5c24f1cd11e860e9879fa28a0d9a3cccb6f172a0d245a147978d860714280478d947627bc5088a3f0f070b7c262437d86fa18fa069c35d01a61c823c0c5390d81))) (q (q (ReplayFast.packedGroup 6 0x13a45a58439167d043e33e81250d2a20543b1810f04321a94102869106ee181c129816b09164b8c321416b821e252410c810f040a04940b584e309ae19f434a88150ee220aa0b5c20509c6288c087c20502d6043c092807909860e546a382150c25043e243816b0432081409283050872043c75789b6821f19f40928695102a1dc4087873a890f25140b5c205090e04940b5873f040a183403cc4c3077e01e425144878c1a081427484eb09ae04945cf867d171e3a1c0968695102a1d8c9718af8821f19f434a88150ec64b8c6a388130ed60b7425d810e872b25bc2698972843308144808643024a121c2c1410f80921a5440a87f70d4a19a42b191ff20ce0864404810f072a46148c444878cfa121c34a430592ea19f434a88150ec61f8426192e3025a12a48b487ff077e0bf20b5c67d0d2a204c3b582e306920c140b589b28c1b081427581250c1a10e4038460d89d2135c33e8695102a1d8c3f084c312ea302c971812d0ffd160e34882051202263a102c2051416160c30681250cfa1a4c40f878b102a1dc43b1820513f63c444f280c11439160e10289fb0c1a04942c1460d945e081610289410c1a0814092872d13d227fc41a8a028e5b049439681250d3220543b189e913fe1dbc3ac90d48e5b281c4e888ef13d1183638e8125040a1a6440a87f70fc2281c3028563252a20c496542918bc607ea102c2910cfa049434988150ec61dc438e8205042a3c4439689ec840b0a44092871d0cfa1a4c40a87710ec618343ad82050e5a39bc4ec884914251cb64e7884913d5155627f8554827704f409d872c840b250c102893c8eb7049433e8693102a1d8c3068a23128a39bc4f6460d85220bec919813d02763a24396429185221e64092867d0d26204c3b5860d10522c7a306c799052204942c1867d0d2620543b889e1109228622c1c67d0d26121e40a8763103e1e2c3af42918f32049433e869310261dac40a87710b06121c148883310790a4630282908aab1a4419983150c1a498486c855523ad121e33e8693102a1f8468982150ec64b8c7908487025a009c4ec4583824a1e6433e8693102a1f8496586a50ec6160c409876b0ee220dc3ad883d8e760e044f54799824a19f434988150fc21e6451589d51a251e6633e883d132624043cc483d824a20ca41bc67d10671a4c40a87f710651e663cc8ba0906b04d4486416187220582243c6051fb2204c352867d05ba121c76348338c0a4b342b18e01106308541d5843e85231fdc3b88125259a158c7008215075610fc148482b956221245b84799973201dc57f460d862a070e0af90d903861e621ebc5650c1a0f5c2d9482992ee0e04577475b824a1d6c1484759842a04b417d45839d1e0eac2c187588da719bc9fb4027868a009a162c53505890e761ce86d287ab03e41ea45a388b23c5a11dc0ef047515be2f185a284ef0e8c13b44278ade109a22dc09308b5208623d9328874b14841d2481b8cde4fd240cc6a5242119661a18658828b18240a2416187e2058211ac66b0469077615e81dc902303d47df440d881a2272152c2a511291a063378680901f1aa4807436b9d120daa405c3b91b9d1cee4ac884912d910fe39d9347087d1d6e34c88150ec61f8435285630eb64b2a3ffd31d25951b6627586d88ffb13ac26989ba8fe702dc7d046d989a62642031c0b100c5121e334856320ce121c36c47f1968e14945ab47ef8986157405b47d58a4a298a3e9cb2d0a4a2c620aec15d21b211f425247cd93ea136c7d447bb8cf619f45a645a3877e168a24cc29709311ece1dc8440824b123c09247818cfa19e45ac4735a1aa3c4459b463996fe14a45bd429193f62be45748a7b10922b72092c1250522172c31c83b90c763e947584639a0de049614881250c720d6c07f92248c73172c09286730c763e9400843fb8d521a9450e412587f604920f7c1ef168d0fee31c85cb07f518e68a885cb068624ec30f85390a6e0b3c31c46b7975214945cc461f8d761cd22cec6610f661cb22a8c551150e181454445518c0e18245ad42ed85da3f0c5d844df96f2135c4c54401956e2ad43038bfc86130b8c18443fb8c66188c31d904105b2156c9e5831085230a448a885cb06d60fea148c2910e3a0fee1cd839c85230e6c148839b08020fec09f855122c20e742e58e8f042a16742af847508de28d2200c39b22c20e7400785d109be278c5388a1b141208147038a2c87f7003c50043b7880230e46d883fb1b7108161278e9483df148c5a9408381ba4512007c00f1202187c0f7800f0d22172c72082050d1a19cc8a88e07066a0edc04182c28c3f003c0f783c10f75165e35486a51525109e1da859a844f1a3435b930e8307016402e81a8801f07bc00783bb030607bc2018551044e109a007c1ef001e060a213d15103de100c14882150d1a19cc34885cb001e165c03083b50dd6199c30f834706ca18ec31982bd1ff21c4c35d81050ab613dc0fe84271441187e12a868d0b964cdc3608f0b0c3e120c01887a117c5187e8a885cb0a7a1c4c31d80ff0879003e3df800e844f1efc201868d06ba4c3c8a885cb001e01841da8ef70dd6089c72086b6801f19cc007418383de172c0fd81828ae30744193418383de100c2a891510b961efc12a868d0306125c9e980e30c76041407f93cb2649060e34884f703de1f3420185cb0522) (ReplayFast.packedGroup 6 0x22244fcd4f1dce0fc477243eb9c3e343c1f88e20827b0fac79f4063827a018a174c2e92071227654d905115952266346835d063a4c3a44ac97912d5224604888c8878719741e14277893a09dc20c488fa7e61292229cf5d08a63d92446c41f0b05166e261903d016d04ee1df813b0b3522269c48f89209114be3e4850a884f178c33982910562109c72086610cb614bc6ce4885924217ba289c5130a7d0e7e3478fab0bb23bbc9a88061073d220623c8880910719ec33c8c0c910319d4834911090fb15b48294879848a47940a943b5876a0f14375466d8cda19bc58b4875980a149461848739e6a29a241dc83b148e148c52d483b8a4239fa20bc479082e01ba3f3ca230a4a28a23dec57f0af61494421821d13e11e0e4fd821d13c90c863c1893c85cf00c4173832082b7087454a401b803640d40ad47018a7a4c3a182c21d06090f0e330866511ed0c162e7830480df01bc38083c3027a12a2323cb2f0a4a2c6a263c52308de131c69c458b893e0a32057c58b0c8e02bc3f340638786018a3c1c21d127d1cee21481788c7b2e6c2928baa8b6f305c00e40af8f7a16da039c0af00e517de2fb857f0c7a02cc1a2936f0d06442231ec0a31fd917de34880d3017e1e0c2bf9151256a185c4818863212e4e5c31e85e724ee103c903906b0cb617dc39d478381a602fc95a9097272e053493b92f48d0702c46de442f816236ba116c67508f210bc7419237245a062411690530d6a1b3a316cb2316262c521c4c3b91271034e06981f584aa0492095d06f071207940f48343205a37fc09581f487134bf41c445198a7614621c4c343071240b443940d3a0de034a1c7c78312e9034e24780d286fb0d0c8168fef0166496441d811b10ea4e5482986bb2459034e1a180d303ca07a497d8dff06fa1cca069c3430d22034c198838e85af14ec316931881a715fc11488350d060d0c34883790d66338c64d8ca70af60b5c1a18dff0d660de406991cb08b2336c21b854d109a3372439c36110e602ac09580d290e70d0c43981a890eb37fc36081cd122921ce41d811b023e4c2c839486f82324852313c3310c4d20d61a1869128091a0e96a81ed0686156c9ed85370c3e1c5a01ac0351c11192617c8ad6825704ac6d5463da72e157434185c50cb61afa2f5c60b06ed032627780c8862f149c18b44098d1a125c30b92b9081115de2b9872e8a9f22f42a78834841f17ac31e864921ed0816107820487af19fc1eb431f8aee0c7a2d1c6610b4501be23d806e90d319ac63c46118d4e184238dc0f70e35219e3108658844f0d741134029855a00a2129c2531afd2196312920a90c720d468188bc89d3303c26784e913752186305933087d735dc1f58f40870f0d0c198838690b7384c7824739857a349237fc46f0da51b5e30b93368277198409d84a680e7008409e8072863f0b9c18f40d78d1e1b5c37f873901ad0c765ce910b06392166207855c90af0b8c19f4853881e1562427cf851f0e0fc46cf4747853a1d1a341d3a30d05213620784f69097172c9068124822b4e7408a4845876e106c038484393be14944ec4841959a181456542e18132383c17048378c6220da41ec83d0ccd20fe873841c907b084c15d4809901246923a4c3650e911ffe3ff895714b213445344837820e1c4a41ac6170d1620ce2b985c88d731ae435d8408906340c4071482b840e476240cc24f254e4bc440c4829a54a0982317c35f0c5d1b8633e82e30dc1137e26f84e9099e2622404d32112c6135c55d47ff8ffe13a4267894a8fff294c26b894e8613181c18447f38b9646cc09247d1878a1682182c3d306091d0e30b8743240d0c86346832122161b023ccc70503551dee9b0937c8ebf1aa43528b8c8eb71bfc11786be8eb3071436041878a7a061a3a1d1a70d791a6e01f869a8e7f13ec3f9473b825617fa396c6910eda1dea340c67b0cf2304a2dac5610b69015612680548cbf0b8c1a492b68b5714945c1437f86fe30742918bf68b5316ac2d48d328c97357c3258f06860b15842d987d10b19094e12983048c970fac78446438cd63b02306c6a70d522e022e3c6a70d522dfa2dfcf2507e23c7a2d5c5bf02de05a471b403380660f222d4d3f91a95088630a82211179132e265860c899b171c6c14141899a0502245c743091513368b484cc82db3d8c0b68ea48b4f169c2d485ab1f31169e7ae85a71ed118367c98fc51b51171e7ae83f11ec116ee6be8f5107e23d322d2c05f079116767a083f11e85160e2e38d12876f0edc2d2448b92ae135452c43cb8796122c7c78da6899b160c27384cd1379160e4e384d51821132e2658da707da368a265c3f51e29122e81d83e51b41121e336880d0fca0eb42c5864b1f050f1e1e3813d24790e9674483c10b390e56162855a86ef1f843fb92cb23fa17b2197ce69250a0e4c228933c862348fca04923c860b3f2c5a342199cee141489a80e2840b197c43985bb0d7d05ae239868082cf2b9c2928aec82bb0c44164410f8a520e9205fc205021e02fc4c184d7169d02fe08780bf040a26ec4d787fd099e268421c89c4817f081427184eb09ae043c33e84c3024a1a445f58bc702ba1a5440a876309860cbc4fd92e3025a059c25480bf08263af2087c2050d22043c265816b021e08144bf84cf1302134c21c897a82d7081408786910996081408784d709d6)) (q (ReplayFast.packedGroup 6 0x9bc85c82911ed20a6c0ac91008523040c7ab806d1ec2111c0808ef301f63844048826f0de220447ac82910d763d9215fc6bb1eb10a460818f5701f638447b081011de609bc37b87b5088e0394388426fa1be407c7954255a22a3a920fdc27b02de443472541678aea09ec0b78166831303940524167a22a392a0acc1ad035e051e76b8d091d49047e3428f71234e1afa08bc7ad0f450036006873702ce193c0fd8147049e1b8c08b811f057a0b8c2f086350c1605642b2861d0fa5059e0a38188822f003417b811702ce02fc439411f8e6e003432781fb049e1b8c15e88490eea1fd43b987e3028e1ab43478563250a182c31a85cb023e16320fdc14702ce27ea0a3c16704aa07ec006873705c6045c0b3864f028e1adc127821d1e4213143b385cb0ea61fd41378f6d250909563a881fb0e6e003432788490ee640dc08f90d483f707ec00682f7022e059c05f85e110e507ee08b87e7001a1cdc17181670c9e1d4496f87b7049e15943718f6d02b1059e3278263029a20ea006c00d0b91051e08b863c80ab08740a3400d801a4f5c30582550b964b7c007887302ce1edc32786ad0e6e1d4412785650bde1fe481b90d500a9059e10a81fb023d00360b3800d10e60a0e4608f96801b003402a86ad023e196492b87e90ed2435439b405593ea14944f8400d80aa1f4c347864f04c618b43de835113f6344c3ef87e90fd6003202ac64f0d5a196410e828306fe29cc338874105be4354106876707561d4c02a84c50e9d0156359930b0142065c02a84b285071cdc356864f043a43543b387e50b1a157c16f84c505060d4441d4283850621d20b3c64f04c6059c14887b708860e7c39b811f26bd0a463278263107605340b388ef022e19e434a88150ec61dc414886b70b56435430a8921063d0a4633c8695102a1dc43b1864f04c61efc41d814d04ba059c34881170fce454439b90d50ede085418f812d05220d1c76493370a7a1c4c05b84f7015641ac21e8e0f2082372a117c885232d059e32782630c5a059c0a689fa82cf059c40a881f0fee00320b3c7cd0d3100363bc878b0c9e18b40b3824f0a060624356822f068e0db41b78339067a0afc0d6864d05ca17bc2f8845105820032117c64f02ce093c3569071266e21843e94189822e16fa08fc64f04c61ef42bd85251491045e323883b0c9e08bc3568e070a8e18bc16b8125023e4bf406985ab0fe2175c33e82e3049e38ac16b862f0ee21fdc08b833f0a7a05f4418411f86861c0498792fb01c607a481880ab0312145c3c6811f0875191e41d83431c0e151c32386570d65191e11781251076193c356864701a616ac3f887810bae0b8c34a824f102a1dc43fb833f02fa147c20f85f10aca30a42928bfa8c8f08bc09289250e6e1edc30586158c9e1ab433c8695102a1fdc969864f0d5a175c7db89fa845f08bc9c88646845f381c11793910c2919663ea8a488baf30ac2928bfc845f193c10e883b06864134359864f04c6175c32c854710ea08bc12788428cb320ec1a18feb277e37fc32c48438452328a32cc3230d7e061c32c4833849e46523a8ca670a4a29323a7cc2f0a4a30023a0cb750a4a2e1239bce19142d1cbe13792e10ea11c1600788ee8b5716ac5b9468f9656149458b464f891e210a218c2df0d3224347178431103d18565ff85251859175e5bb8525170d07ee69a81fb09f117265018525140907c60e281f0869b4dbc1a693088b7f2bdc2928afc8b7713249dd4037a68a00da2c7c5d700261afa2bbc335078510c610a878b0e81036e06d812d0ede1d843b190c30f0a10c48cb40db81660d1492c81a703aa036a09dc5e30275115614a871a840b36343df82050b0a4c3c130875b064e07441018357093e11522b9c66f25750ae62dc82b92545126e01e8ece87ef126c1e4411b87ee046a26ec4dd0ae635a41f68d6a8ae70fc41fa8f2289bb3c646b284051e350fde26e83f707de35a226ecf19080e3592215c45d0ab5105e11e81e901c50e9e8698a6e863f3cf436e42f18a4a04d426e81430ec61ee4178864f205105663038158860316ec476840507da35e215dc4ef0cea15748919252834b042c6a0411b8b7e35ba028c1a9034a046c02842418af6076c4ea41cf88264e62039c6850e0a073c6c54027901a01cc06b868f004d035e06980be804f01cc33a802708f241bc9628e83017e035c39783b30855035e01392c50cea01cc83780bf082e11e42af83a7094e0eac7f68240804f035c330855f22a21cdc1d384c3094e0eac1208027042a163c34c4241898601cc12086092335090626183012596279206bd15101ae3a0c2fb86750e5e0ecc41090f30881035e03986750afe199486291510bee0aec12080d72456172206bd0c522a20aec33a91f101ae08a418f40738bee15cc6c78615117222f4829842d00e6340c41986751d0615da039c57304220d14039874e90671974419480d801e17da341c68322051d36127826f0e9a4a1221fc6050cd617ec761880d075608543fa843e8bd718ec31b85cb0bd5231e10e82df0ac605f49db8905210e1dca462c4ef24a50e961d29232916b25ac127898c8f3303340658366839f073c3cc48a987ca35220e2c1c5038e362a019c021006519b6335866c914b03340658367248912d615690488493092425a904882cb38fc6b481651d2502260719159038a) (ReplayFast.packedGroup 6 0x113403680970012392c00c80030822103c7b08d831ece03dc01e807d22a2051c37287230f521c341ed85a705e63d640d888111f6a3d5400981cd03a23b5c752810d2252077c371814e80bf3d847ae801900be3d6c03a8d8318061bbc3da80f300be22a47ad4075803a046202fc43500b700747084045821a349c89440438f26007e3d88184803b00747b18f610012392c0218f5d07da011200ecf5d1ec200247258043088e00747ad83e5003d007600e80030822023200ec0091c96010c00c8d83099a0072029c041054100260048e11033e014a023c43502b100260048ed7032a014a004c05b1de6011c6c1803b01ce00242a080190e560fca02dc047001206340f381ed1dae029c6c180e700ce02447b0805f00b6111c7ae405f9b06039c8d4405b836a0064386871f0fb2427493c829306a60bdc1b38f58808f01d47b08009008e3d6c02f800300b63d8c2a080191eba0fb4223801710023a9200bc1af046e12bc00b872880bf03b47b04047808e039c07480751b05011e00485410006011c9ef8f611eba0f8c2238080808f00646c18d191ec100762ba80e72225002600e807f1eb6017c74b8ea51ec202947b1807f1eb6011c7ae84af024e104c0048d82824f02947b180471ec2049c2a6883f1de5005e3d4870d07b2005c0a8415987ba3d7a093c019129d01fe03f8ef321ce01fc7798f61024e360a03fc15900fe360a0accf61014a3d8c2a680f7008e0f8c00c846b1805051e6c1801918d502967b08003014a00640a38f5b003a3464708819f209a13ea0a3c047081e00747d384fa824f00640cc8d191c21011e023801d05163d8a023c4f9003b00747ae40098032357400490131de60f9c0c68ed6803b00747b18f6107da011c0938a34808f00747b18f61090a0f8c1dc8f5b1eba049c0238e111eba0ee47ad83e3003a3d8c7b084850032068c3ce87c509da15340cc8ef2808f068c02385b6824f12ac2578f65221a3a9200ecf61090a000c2508f5b003a029688b8d82803b029400c804118061b9c3c8801d1eb902961f28f5c80ff000c88b401980323d8203ad0e71de5006600c80751de60674029ccb50d65006600180191eb6082c7088d8300763d742668045888e007e0768ebf01490066001801907c60ff40458d82803338441d58019278201d4779807f01da3afc69640198032360c7ab8e11003e1bd43d387b1100a437c2c4826304ce3cac7b48f5504060f4415a825b1ebe17a4111401f85c6360a00cce11008e049c00f802100a63cac0a38f670b0e05647ab90df008a1bd400c891882b33d7402380751de60e440bd83b10b4e1e3c38187a91eca068c25b91071d49051e001808b082a3d8c1e68f5c80ff112c2248f690e063d9203ac00300ea360c03f8ea502c6445c725412780063ffa03fc0751b06000c03f8e4b02e23d8c8da90831eb6442c7b2811707c63d8422980f70a96020408cc73d1c21045e001808a80ff01d46c18003100101d603a81d502ea3d8c0b78e4b04f6046403a86fd1eb64c1c03f9213088101fe2428f5d008203bc08b86e700fd045e3c8801c81034bb4696406b8e62078202dc41126290026257823a800701ac7b180091b06020470880fd1de605d47b0854d01fe3d5c033815901ca3d74223805b1ed20a6c1ea8ecf0f5a000c01e87d91c9606b40c98ed680b73d847ae8447010238440358f630012360c07e8ef301fe3d5c02d815902ee0a8400182bf00ce204408b4081818e033c02d80cd01023bcc2fa8f570012360c0358f6302b23d84093857510461bbc131826b04ce1ed47958f55225a48047b485f9028e11147af41278012360c0358f6302da05cc72580cb2229020609380099eba3d8422381011de603ec708806b1ec6056406581850f621ebc85e90b91a22392c040800907b212bc12a408181f60624708406b9ec203947ae80811c2201ac7ad804711521ebc85c818880d701ac0818f57010238447b08f5d088e056407281671e563afc86f416780d610440818159271601c2035c0811c223d746c18f61088e056403541279b0600ec09386f50311020602d815901f603fc07e8d831eae059c04081779ec23d74223815901ca449a0b3cef303f6360a02dcf61019e032c0668f650892016c2a58ef30202127c6c18e11028f05647b0806b81ca449c2a2405b9eca3d7402d8e1100d63bcc0808290814f4414752406b812201b47b081590e3601ac7b0844902b2051c6c181031eae0a547aa82d70f621ebc85e87a52172029c7af839903ae05dc21084b71dae140c0c58ea4814f039406685f921be3cac9008263014d051e7b0844902b2039409387b108c5049e03a81d502b2032c093406b9ed201ac7ab81031b06041477981591ec2032c41787b1024f1ba40b3406b812201b47b0844902b2039414d83d50f5a1f6403581bd028d016e7ae8f65024e03ec6c18f611eca0564115805b1eb508ae224871480b73d7c04b80fd1de603fc7ab806d1ec2056402d84551ea9016e02d80fb1ec2033416082e504fe4804115859926f10b966c1869b1e55049e09382c18dde1ed40ac8f6108920b02093c0fb1b063d8421a812685c71ba42a24127824e3d6a16bc1591ec20b0607284628523360c01d8f6108921d2c0accf6102b209be7b183ed1eb905667b080e5099a3d7408180fb020201b422383ef1eae38447798f670122)))) (q (q (q (ReplayFast.packedGroup 6 0x24fc00e8951014e4e444ab85f7001e0544477893c82a300744a8939112ae17dc428837d124a0d742c281e50c560b2a053c93f003a25444aa8605014e012c4078942814f00744a889550ac61a9421f81252492255a00ec011014e054400e40a78ffe255c0ae80a7042a255c0ae893f02da20543b18166814f029c309416d8d2e1a6433e800f1281059e17a812d078212a4053c0a709fd0576703833509f6057409380f709950576428871d084d0566077894c82a3230405284f8829f0e8c1fb414b81de14b20a3c523238d050e3528308813b0274170413f8a721ae209cc3450431049e4f78a35142204e44a38127146600344944127827e049c510413f93de251c09c8a39142228d4090813f0636280434480711202275c0a18a37078e22041d2414389a219bc2908529028647ec3c4876304da4352090c127024228e409cc01100e104862a089ef148204e40a3814b260a0f0451e86790d2a205440987631ce20484508414b9472052c2678a34829704e40a58a20828f290409c8a21147204fc519800d09b61a646bf8815103e1d8c3b8878b028e052e51d88ef13ae10c450841479482288438e840313ae28f450886070cf2435451f831f0182185c1a39337140104e62e5800f024a28042fb822114761fcc42583c1042a3e3474741279c0e01c2090d0d50da6085491a41198cb60ac208bd2071f624ad2086c59d1aed04162b592f1273503de0279399088103c6344920281df03bc9e540e781ce49cc09040ef81de078c32e86530e0e12e2077d2d70a6a0dc2023c4f309de29a427984ef01d203c407b81050c1a240429081db104a201c3e387eb206e04344968b7d157e03bc5d1813b05be1a340e08c15008e3062086c0f10b023f3a082cb2f03b641bc58040f781e213cc277860d098603dc5978ea1164103de07884f309de183448080f7182224d45c38acf08e604ec616821d20de0b7c5d690d50eca1da41a3823520e229ca07bc4f301d2130c29087fb100e209c81b85270a522afc077868d261e050c5d140f1920213cc27780e9183e24bc6048b29159241bc5c0813b174e0b7c61281db063608745aa876505de1a341a38767266e481c3fa860b0ad6309a077c4f316a22c84279892d1e4204ec60a40e989e6029c43b813b139203a4304880b12d503a648080a709e621dc09d893f09de271c44a80e9137e1484407898c81d313cc05388770276272423c818701d20ee481289cc81d324fc4c682df0ac611e42bf896b116a225446390870a3e1fe494e40a781d2029c4a8880d01d303b4074895081db178c2b783bf244103a62fb83b901d2130c34c8815004e373c49f824b12d2259c4ad860505f103a683783b920d6373c3df82d92569029e1df87f2814b17841b5407f8ad627ea03ec4410e7a1062014c1631a85004601480110ab615741ca93cb00fa17842f1807f08cd022e07f927480ff0ea4806407d80524f2c9ed855b22a200440ae4029805201f42cc8441033a4b7203ecfa50c761c740f69040805300a42f092470c7604142ab867307f23c0c92491ac80eb4544389402980ea43fc03f8075020a18cc2f1808b0ce600a403e8eef00224b741a2819b033a064436186bf266e4e5c2ab85350cba247c86084a50552265203fc07500fa0abc339845e80fb01d41c192dc80eb07b431b835b0022188c3108075017e125c24f8441264a0f0413a40758c42188c45683e080234ad433986b30ada38d4008867323a215b49c2904080234ad42b693850ce61acc03a828701fe004203ac55d08820f042b682b10c2e3c0c27e405f94e629641e98a4080b727a44e8821d140d014e42f8ca680970c844a84047a54e4bc42b5404393f60494833401f87c62c7200ec5e11a69006602583970d921b542cf85690e1e0f4c0d284c0802f03c4932803f2275004e169834106ba1614987868d0f7e07041ab81c7040a162a005c9e714ea287c42f91f313f9000e0018ef3196a00741928e108007000c7b0854b01ee017c7af844f03660064677400982721c240c0400380be3d7c00184451ec1000e03a800b1eca00247b48003003e3d6403e804700860a8c00981d11d4a01d47b180191ec2153400b8f5c808f01b47ae4043803e3d6403a8f630362017c7af80970fb21ca400c85531ec1002602d80750012002e1378f60801300247ad801f1eb20a9c03a8f631eba01b47b0805f1ebe025c07b854d10f61ed40234009803e3d6415381b100ea3d8c02f8f5f012e00247258019091a010c6c180530016102c708807f00be3d7c1c980091c96012c00c83af0f2a1c2c09c405380be3d7c04b80751ec6007c7ac81b1054e010c6c180091c96014c03f8e1101d231dc880407f87c6013a029c0751ec6007c7ac805300fb03dc7b0405380be3d7c04b81b1054e0e4c0048e4b091a012c3cd8793075d010e03383ff01de41ec029401f80ea3d8c0048e4b00323d842a6801f0936360a00fc0751ec63d840048e4b1eba007c7ad80430295007e03a8f631ec2000c7b2801d1c2202641798f6904de3d7402f8f5f0732007c7b38413022d007e93190bd003d01d67b2807500fa007403f84cc810320b4408875680ff013c708407d9eca3d847ae80190012392c03f8d83007a03bc03e86ef0f6a017c7af844d08c901fe03f80750006023203ac07500ff017c21b407587c6017c7af8f5d0732) (ReplayFast.packedGroup 6 0x25c04a892503820d64305808f114e02d62b285f281231dc40498095110e313442b88b6811f27ec62688fe80d70014092801580f21a62002c8ab033206349248671016a02f405c808f012602543428197236e00140488d8b1ee24f8c0ca8ee301f61e6442d80151da2185c46884331dc2140c23c854b0a66003452389f511ca249c3e7813300d503ee1b280fa832b17e43ad40fb811e038c17b8093012a150c76d849f01f603fc186830b0b79024600281972492024c04a80910a86065439e8d4d2092150c31190f9012a024c770863b1dba17941f88126832b001492481970122150c0e991b70d0a023c0c8c0ab02e902468db86850ce21d6c2fc904903a6144c3c34005832e1a149248671000a1d6c2fc8f7120921f6c3c34005832e068c0628671012202546c58e1508c237e435981950322001470281630039065e9248671032e4ddc0d292490d0a024c04b80951dbe1d6c1598179012e024c04a8edf24921a1430b875a834b49243428093012e02540d28edf240e1d6a0d2d249032e068e3389376832f1a1433880970122025470b845b0eb6065c6c590490fb6341436741978d0a024404b80951c2e1d6c22d86710f0e0acc0e587db0c2e14020c6d249031a13d4047855d1b8e0f3c0f585e50591063643f81ad209a06940cb8135031a23cc27081a2832f069444981b3035e065c47c84d511e506ce0498097116222bc626818d0eee04b43e5924d116614442938558832f06bc82188f311f2024c04888a707a6389c0cb8eea835f024c04a8dd1043a004445041ad898613c444981a38126025c0d188c30022233c1d68d8901de232a0d1c1a5026a0634457801103450696048809510aa217462687750ea612cc00888708347024404a8135095a063447d4199a72222aa0c6d2311899062e26b81490cbd007e00f880d11dd007e406818d0d32205440f87e10fee1e2c0cc801f0bee1a3408b85f713f605b496583ab086e107c73485ed04ca182c778401f83021484292800d0316098c34888bf15f611e41168ae313f605b412792cb043e0cbc1d5801e8333063434c88150af218246bf86a715d618240c68d7f0d4a27ec131814c831b46ac0c0418b81a6003c47781c113f61a940c58699102a413c837800c8317070403c41818bee1c144fa415f82be105a0b2c77b02c905ae26d8bf082bf0794003415d98e21aca0a0c6a702d5035e483927a80fb171431f407980fa035c0a082fd00f245a20a0c07d0282060203ec07d0ffa062c27481418872035a03ec0d7120201f4348812510120e3c26f407d8c0a1a9406b814100fa130c09285fb04a20eac33b84a308f64f4c219843681af050403e8125134e26bc353815d092a035c302825102be19ec2718a4282bf1a4441c80b70986094433c840d0c3207da0aec691002202da0a0c4c30d22057492880ef0281057634880ef016d01f60af80ef02ba01f40af81250872062c275818d0756373c49f88ef12c106360af807d02ba10e40c584eb09a61ab411280271371062e00e84d71469057603e84c302be10e40ae872c80fb062c2618691092a0aa41dd807c831726bc092818b0912148c0949066831704940c5818d09ae00720c6cb1111de2ac20c5c1251fda373c1d590670cf624220c0c0110e59057e3488141001a057c26181250302135c1dc92531b9e04b44fa8abb142e23bc16f82fd21ee176c4414181801a04944da867b0d2a20549298763025a24fc3b78a1682bf130c348852109ca133c51a925108ad03f607e81810ab61ad431981810ab614dc07e86b50d1a4f6c0af855d0d0a0cc432d8859082a454443683950c6e11049c08717000608a487c93a3009602fc36d8a72830303f432981810316214c690418ba2a2194c359865b01de1ad429c85370aae18dc167845f274606260ce93ae830303f432980ef0d663f8431d89031f4a0e0c9928287208105de06693d301de16440c293e481fb4f4c8a8817702f603bc0ba81850302156c07e9324830b240c95a840f227d06060bd915102ea03bc9f2417b8a721d649ed41778aba15641e7853722a207ac0bac71301c6450435f4173855e12d20b8d0d5142d05b64fd81251a25059e304830482bb0f042548441033e4b720acc00f0d2905462b9881b001900760a8806f0d0a029c356893f003a2544428815d09e2156443581590a7214dc2e5893d009607dc4a180cd05be163c91484c50abe15844aa85ff0c4a254a0aec15100de1a1405386ad127e00744a88851129e14844a6924908f2250c49e804b045a0b7c4aa8563210e1dcc3fc810480df01bc4ab80a70d5a24fc00e895102a203a409385d302b901be4ab80a70d5a00744a8806f12a6158433c8ecd044a205440983ab02a224fc40d894280df01bc00e893f12a2029c3568957024a0576258804b02b324040a8c159014d01be4ab80a70d5a24fc00e895102a212c4025806f02b32524006852302b101be312821110a201ba0a8c5cb001e0882053c93f003a2544053894502a2255c2fb800f11de24f40ae8431128505760a88957003a254449f85f7001e23bc49e834502ba04b40b3894909922424359415d82a2255c00e8951127e17dc00788ef127a0d14107906d02ba110a0b3c4c324a6122c093415d803a25443028955127e17dc00788ef081224f20a8c93f003a25449248943127a012c304880e814f)) (q (ReplayFast.packedGroup 6 0x18cc39980e30d7e1af403c837908b23374426843682bf0d0c0f4903101564c9a095c0070d224bf4198812a8223073412f4007a0de4c3c492835d0b0a1a3400782f706860da497d815f000e185c102823d0d6618c40e881cd198a33a46488c97053e044419b835482bf079443340d38af6046a05dc0d30d7d023e86a8e8f166d01ee1a18691011e01ec0f480bb0b2501ee047834325f201ec29e853b0d221c8407187bf070d023e1a192f9011e01ea069c5070e4101ee03d860f00f61974916407b80f6405c28e86570ca6146436086bd0e420b441a6407ba61e381c7f5851906864bf409280d30d5e15446ff807b0e4e04b40f480ab0351034e98780d31c0e07fc09280ef20de00341294137826e16c2014c01d0052049a02ec71d00b9048e33f86fe823705c44fa41138a7a3b22073c901014901ae077806a818f1a9c8d7408d843a057a02fc66f0e8901762f0804f85fe049c201802d014a045400883e3251a2fe427b83e306623e847c9812500bd00be7f080e30e2618d415686be805b00b400880a5050500b608d80a500220234091802f05fe0e7c3df859900ba2fe4016906b01a100be17f804f032e017400887bf014a0bfc5fc839f011a00b406880ab00ba00443df80a505fe2fe41cf808d009e00b406880cf0d1a048c1e28595022a1d6c0178637106e4e9408a868d0eb6383c33986670d6610f41ef819b1e16084c360830b1b523d1471184cb007e039a017c0d1019e1efc34686730c620b3c87c86bd087a11042d1834e805b00bc01692c3048a089c9d3809c809f031c17f804f0881031e17f9398811b0bfc34686730cca198c0b28113011a168406383b482cb0bfc09181650b32065e042812682cb004405282ff17f2198c0b292c3013a4bf49d340d18f7e038c3998585272d0176346839f014a1efc33980d106ca3b2429e81c7039a074443c83271a2a065c888805d00b206820cbc66302cb0ed42d0408d8a1202342d041238d1a048c36f816506ca15c4764419583fa049a0b2c2ff02ca00441cf80a517f20cd439f8f93001e017a0b2cfe122a209f2091c6cd08061e8208dc011014a0bfc27b402982ca16a408d840707de00a469440a5814a0f0421b8e89084e0f04091811500222c7423c8f0b239647e2091c0110cba196c34293fd07822c7202ec05d2221045630b887d245e15b40ca8123241a1f449198e07086a4ad49c29041022a425c01890731d15037606e80e106be188c97941958d06095a0acc159001e065434c4159801e1a648b481590cf219ec7b58a56832b1a349e984c300f2185c95c92070c6e17142ae40af89b202bc2434019943e286400f89d2800b001400c4081800a020201cc0050071063600291dc830300148314177800a1b420b6c0050fb105ae002907c82cf00442f3415f8c12091a09dd0fd164d03ae924939101d61df409d40eba0e2177434380eb06164a2209dca5f249227743048097027627cc92b87e90ed2435450a414b8cfe059a09fcd1f0d3a137209dc5cf14bd04660e581cd1b1503ee34e83ca80d71a149e98395058a052c0359151038a4f8c07140eb8c3a17742e140e9a7221a8a049c32906ba024a057c3ad0c8a1aac05740b5a722489a04bc043012e01c405a85e514c102d6021809700e229843429203069600344f98a51148a25344948a14812f004404b80b517a62e442f0836b17962c1c3428bb5017b0bc400e40b5823235d44608ba7016a007205cc60705be206205ac011183e2ca4178813b17e5025e0938ef705fd010e0218e07012a226c1a18691012e16141ae8925001e1efc837815f09f6269c3188cff0d65025e0698a5c812b1a441a181ed25aa24ec30f93db0a6e24943134043812a01c40fa8097119a2bec5928f6b016a2c9c34686791d9a205440f87e10f16045c4fd804302da0eac1bb84370c164cdc35e877d03a604fc921409783ea025c9968f6b057602e45d28b7f180e1a0460d82df048602f487b881f057a04b43c591d3002902e62fb87bf057641b499687b303ea02e447580bda56a37f403c8433121a04b441040b9803e02e204bc1f5012e2dfc47780b9891e2a3a04bca270d52123c04b80b58bee297204bcf6b03ea1a34056800d012e02d405c84db1afe02f45618607184502f600f92ce81732acc00f8bee816b481c95a8347057a1b74692867902d502b63df868d22a2125c25e93d302ee038a04bcc1b03022b0204ac1270bc60ac415b8fe11206393a049c6850d820b9c444831c812338cc0ee82691e6d023e29d853d059d01ae0569324802b03a49294005800a01ac40a801502b219ec44b4015910e01ac40a8015000a024404a808f0cfa1b8c34a82bd0b9603aa047c06b102a001404780bd0d29023e45b80950126374410a80051096023a035c06b0ee23134443408f800a17dc474406b8ee200540488093012a22ec2e0833d116e0d1c36b4015812e0014092806b002a47fa035c08f102a01aa047c771011d00563fc88170029025e048806b102a207c3b887f70f1602e445380b5068e023c04b860b219e0db205ac0b9114e01ac40a87f70ee200140488369017e023c1478097812e025405a40b980d620543b88403017102f633d88de8123222c0028e070122034c4504091800a003c048888b03820d6403c9317114d0246048888a8173233c62688fa812320543b880910fee) (ReplayFast.packedGroup 6 0x3f407d89fd14e619fc2b092b514ea0ddc3f685b50b660f5c25b8cfd19a232c414b821d047103f633986710cea01c453740f980a603d630e863681bb19c433a807114b1028e0298d7b01f2311203cc4c30ab231ea029c07901ba014c33986710cea028c11480f51882217c9b480f281eb014c75140f389fa316206ec67304c608a40298ea304c601e433986710cea310406bc07110bd01e603c8053024e19c433a8cf307ea13f467d407980a6049c338867507e2101427e8cf480a7454403c80d700a500fe01f83e3081e155c06e8cd719b6335466f84b701e60e44641818d0212441a06bc0f501ae0f8c33883351d7618c46728cd719b603cc15280030556028c82040f58ce219d41c2812081af1ac433886752042478c11890e70e7a069c6848c6701ae03d41c2859b19b903d6338833518c2318c6708cdc81af19cc09540798d6219d403c80518e7a014203cc12300f203f4620801d1932035c07a40fd8ce219cc07d80fc80f319cc03c8ca70257028c02541238d6219d469b93b280f3048c6238c9b0d6219d403c816f039221bc0ae412399361ac4623807902de44540ae412183da166c644405380a603ee33a807080a703ec38c81e501f619c400e86730d6219d4051822900a6217c06b8c411fc6014206bcc990ce20cc4358867501ae07240ab921481f719c433980fb01fb028c42f40fb814619c433986750452014c6618385059e1fbc319842b09f632ba07ac0d702de445463740d78ce619d40b7816918da035c63e407980f2320a029c6730ce208a402940dd881e335c66d816119a901e66238169193501de0d8818080e3001c0388079000a185c90386bd03a649dc95a4071891e01c403b8005240e0d9430b86bd0f7e185c0bc8459015b053429f40a98c521cea03bc48f0cd2001c038800d02b2205403b8763005a023c3fd82ed080202a442084db015a181454980d98f064352056c00f15222b4c05690710c3a0d1c39c8636815b05644098ad10aca048c55e40a980e2007c3038a6c811f165c00f81fe80ef2bc43fd802d0d5d01c6002807700e21efc24b800527a600441a281391fda4ba405183e101c6060c054910880ef4f4c348807925720112038d1510f7e125c00293d30d221bec071804f81de02b49f2890310c6059a022c6170c6618dc0bd817500fa15742a7818502cd0016002868513fa194c02186b3008a19dc027881500e201dc34b4071809e20540388005008a1a3433b86170c66172c2fb8f790d25013e0038071000a1a3432d8771009e03642fb824d15fe2b847e98aee800b010c008800480ef130c2dd855d0776067422040058ca63fb402180dd008a03bc34685f7000a180436289b6800b1a3402180ef01ba17dc2e380dd008a1324346804300e219dc07785f707d2204c3e088150f921ee43b18ec50bd201dc47381ef150e2d4c3628641092204c41d5808f166e10dc10b86d3083e00140a3407781ba0114264865b0d1a010c03886770d1603bc2fb807707d2207c3c588130ed620543e487711d8a17a416e84bb1d1e11d409b85b103f204c407a8e9501821d1c18140f589922e245bf85670a4605dc39280f480ef001c59e807713250376021801101f5036e3e0876b05ba05040a483070b5a1302038c6531fda1a14345868d008601140778079208e013c06d8a730256454c33b861b01ba01c407e83ad0b9e21a416e8a0b16a2131c5aa40fd96ba305461282dd0a463dfc00e40dd80861a14346807901de013c02280db07c6025c29180dd16ba3054099801c81bb1a14345868d008603bc03c9047009e036c539812b22a603745058c1922f62b6206ec045008603bc1f180970d0a1a3403c80db01ba0eac00e81351a2e09c40ad40dd8086194c359804f0d1611040cf80fc81b727f403cc007017d013e0088042808b010c0088685149e1a342fb84950d1a001c2fb8b17168e288c33b86971d1e205440f87710f162dcc1a480c101b62ad2021c68d0d1619dc06e804f000e02fc2fb8043148e288c34b8815102620743b187c90ed61f043eb807902be2d1c5fd8be725c63c44024812117de14a48f684770a1a050423987c3008a16b41814079809e001c021868d0bee02fc03c8b1681eb185c06c85fd049a107c74a850f0a1606e40bf40438d1a013c2fb8007017e0374006868b0cee196c02186a708e2057c34b88151026207c3dc87c90ed61e2c24986170bfa107c287850b0372149c8b1834702ca27d46148b571262302c5d490231d1e38946d6853106da08cc07a826d02d505967e78b1f169a2e8419d920f05ba346c95b415f809e1a34003814380f202fa021c68d000e02fc03c868d000e02fc09080430d16196c7628c1b1842301c5d28b5307a603643e1824d1d2a18e2095c5610aca30ca090c65b0cba414c35a922c809f013c34289fc809f013c3428a4e809f03ec342868b14e603746cd868d0cee197403c871d0ebe013c2f18a0d05ba29a452c89e714ea048450f846f0aca050c30887dd083e3ba453040fb81f61a1453740fb81f60b74342868b14e615843298a59149e287c091876105de3fb486940fb8d0a1a3450640dd8d0a02da04ac0fb076d02469ac85b91249011e02384fa80f738cc04884811c3501e638e8114800f001c03c836103ca20d203cc3431bfe0d0c836807b012a04ac0af92fd06861a4406e86b30e26))) (q (q (ReplayFast.packedGroup 6 0x16e00183f880b3000c365405780060962028c0030649011e001811c802f000c8de40158006081a005c0030ccd00061b983b9019203b41dc805b094e11b425484c3002a005c00480010016001c2fb87bb0d2e205440987c90ed6011c0878ba116f614ac5a64047942e2ea4605838116ad002e73d83b900b612a400b804720de01341a2800b0c35013600186b2802f1ecc1dc8057247900061dc8dcf0772000402d923c800300043d9932d002e10cc06780df0132034200bc05b1041000602d87b30e7a005c1c48000802f38f413b931280031ecc0008003077243cc25340018f661cf413b80030f660ee49e1801700b200041008576802f1ecc33080670bfe0ee49e18437085a014421485e9000619846e08015118a11f432e87b30e7a0ee49e183e320d610bc02691ad107a0cd411f8089002e0904723816f1aed005e77d8eed1abe005c77f406780b6000c1dc84a71c7a10dc2fc8d030786314c31b405b8f66015e00190f280a319943758057094d0106004852113ea2b2c55d8a170ac619ec0a8403f804600942be40398bee001c01c8ba1000e00e459e8127007e2ea427289930d22155201fc00700722cf457f82dd017e049c07780091742264c36c8149007e2ebc8878864807f11cc33e85d101b612fa01cc003024e00e47f68b4d15c2134c1f488150ec6016c39a4039800e01c401c803f0082270473c89011139010601f807112022a4201fc01d0cfa001c348803913821a5c40f878b102a1dc419984ff007e0c5458f8e8f01822dea01fc549038500e601c8b1f127e062c5774039800619f40038127017e3fb43b6869710261dac077800905ba00e44b28abd08e6412c06d834710ca2b4201cc1270eda3a3c33e8697103e1e2c40a877101822862004c00901d6002402e8a5c80132984004807101ce00e45a98159103e1e2c40a87f70ee21a3401f8ba512022b0c5928051022e2dfc611824f0c0e15941174039812e298402885d1001201c4480803f00722a6457d8b3b049620540ac403994c20024038890101ce010401c8adf119a018624b84bd0a6e013c189404180a2025c53086790ba21a5440f878b001201c448080e711de2a1402080538d1a045a028ca6100e2240404b80510ba6009c56288ef164d01460048a6100e22404073803f164a2e945a98ac3184205648388815103e0d1c3b187710f160db47ba8b7e8013298403880e700a2014c004839b1841014e0288a6100e2240404b85d3004e04ec6a38b2680a3298417b80970ba217dc004ca6100e200fc33e8901090a039c5928ba515862dfc16f8d4706921b8487b821b1ac24f640b1810b001101065638a61007e02fc0ac88150fc2049456192cb0756158c3b1881300e239c454781290da500fe0038a60807b000c7f4403b9096184c47882fa807329f400f8b2480630ca444c80910125002e00186b312061ecc44792b50cc24e8c47540038006002c080873d04161102005c67500061ac402840038006014c31b86bb0062002c02986710d620e2c1428ebb066a019c66d8cc719a6326c22280808063002c00180530c6e11740e38623093e10f2005c00300a618dc22e8031001601a41f186710cea027c01c86230d7614f407780e301ca00ec24f80b709f633ec62c8cbd199e33d46738c69192a0a5c22381b7112100ee02980310c6e000c04f845d007214f431180e301de19c433a8107086a13ec20c4039883e000c029863708ba182c31d85cb0ce61ac4338867500e24ad421980351c620a245378a7510be160a005c0030ca6026c0e6800b08b200e421a906b02e900e6001800b0a2e11640298514801710dc01c83ab0016093402986750b9618dc305803b00a64ad201dc0710ce619c453a842514dd002e001803100d20f8c02986730d6201e435d800b188a313c6218c51189601b414b844d007608a462a828d0146063c03b8c3e8077014c3588c41051200fa005c03b0caa180c01e80530d620a240be86730ce219d4038800a807b1ac4029867300c208a405991088077019c0188069000601e435d83e300a600ec6bd803d008232e465d8cb7088e0a640c081bb1a1231fa020c03107c619cc14b8499025e098c37682290eba0b1c1b4803f198500f60188069000601e435d83e300a633346658cc9198232cc223829d030206ec6848c80807700f4020803b18e6064c632407980a618da034c03107c6014c358863b0c6e177c15c886d25620a2401f8c41195a32946558f3b1946329c0338447052a0c3c1858c7d195206ec0c0403f8ce619c433a80d68073014c31d403181ba049c01883f5080a33ca018c0dd024e31541f68c4e800701a403c86530006337464690cd0d81000e02980f91af6019c07983e300d219c433a84fb0a82156c0018c831902322c647833508920dec2348c850f5a0a6401c40038ce219d427d80530c76177c31b8673220e00c44838f8903da0cd4661803f000503e602980f307c601a403c86710cea311462a8c5b187631640518449189e01b427d8d09188e150461e90cd08d206e462587ad053205b2079c07901bb19c433a80f3024e19c433a84fd0df101a606e80530c7618dc33980f90452098c15c806919fa316c6688cf7197e0a5c1f88447047101a603481bd096e014c6798ccb1972028c224829702d503e606e80530c6e182c31d85cb0ce619c407c85e707c6) (ReplayFast.packedGroup 6 0x8600180178e3a00b2007c68d06461efc00740158c6618ec00180171206002c01682bd0c16005401c8027000e026c05b80890e9a014a00ac00b00061a3431d91510646008429e87bf1f82005401780ff00fa13e4023800b0342031421e402b93ea285c2bd880e8043000c34683230c76454403e8017005a002c764802b06160082015c2290d42020404d82da804318ec00187bf0d1a0c8c8a88ec906ca3f0400b802d108a08a41a3930f0cda240c3ad82bd00160034010869f006a130c01b851b02fa00ec053802b05da100417886ae807727d450b857b100500d60058015077a13e2015c66d001a029c1fd8ff1005627b409a8a228043000c7648347261e0264013803a80331a8400c8039013600fc397804e802f18ec001915105aa1a3419187490226141200ac41d0329000e00a800180021a14005803d002e009402e80030086008445285e5024e021c024804c802b000434280590d41000e01e801700021a1400580030efe07143cf81aa8007002c0008017007a229402180250d0a480c093805d00b21a847fd8073269e00749c0849d00061bf400a813d0c96123c1204015806a241c033801505d5010e01e801700021a14005804280b300f4195404980b20f22023c6c70bca1a1402e802500061bf420d4017807a123c000805d045200941249151008e005c0e28119030e00dc9e380b10881005e247800100ba005c114868500b618dc3119151024e011c191850301c602d40d580e520d602ac21e851701d20cac19681f3109e211c44f83eb00f604340db804922be4ce200bd15100021a141918173002e18c405d811e802f000434280170d41016e0008dcd0de6005e00b832a809b02540424047837e0004342806908f21d6c130802308fe01740268279050237341e4844080871d0c041860e800b087486a87670ec21fd486182df02090006012886d091e009404e800b000a045430b82290136011c0218001073a179c7a78f2f0b5e3d4a023d2b90c2e183c90381d3256a0ab493b80a90175001601f8025013a00e42b28005000202941ce80070146025c9738046800b19bc012809d0aca002c006800500c202e40274047a1aa0182022cf331c1a099c79c402b801a00ac5114025891e3dac470861d20e203d4156804d06ea18cc2ec809b04520b64081812700f20432008c09b0c85002e0778025091e454400582090c3a41c434593250c6e02ec045400b808e049c077800b008a0094008809f00ca024c992933f01c218842ad805b0f2d024e008800b008a011c093809f00ca0af401280070072123c02985630142026c0a240658016011404980650c75011e8a880ef004a02fc2778046808b123c0058045009d01960778025017e123c0058011000e00e42b185eb0c6e1fb4305861d013a19fc2d983d3024e103c21b809b111901160058011000e08740128039008a0b7c39784c50b9633aa022d151004a03bc0228047800a4f4c0bd8191264901160228025001600e400880070002049c02382dd098a172c2e792df0139011e0058064808b002c2478046804b185c012803d0c6e0e5416282cd0f2d009601286170022000431980c102aa4ae400593d3008903060058046804b4ae40058005004902fe02681890ab900ee7f8803a816f0034059407788fa01da05ac3670c4618da059c80f00c1001e0038a6e8067001c01940a3800e0e9a04fc007166102760038a728137001c42f4099800e1d7a04bc0070c35024e0038b208123001c5b1408f800e2c02044c00715e502060038a6880e3001c456406f800e2ae2035c007153d01960038b3880c3001c50f4053800e2a02027c00713cd00fe00389fc8077001c5184039800e29d2013c007005a186a00fc0010bcd003e3a4811301c5001e038803f003e001c515803b1432009c2a086910cd20004093803909ca003c0ac890d0862207c40b812d13c21e2c0298a6d0c0e031c1888008807f039c038403b80e2039c00f89f6804f009c01d803f003e228c348804d068a018201fc0110077009c0ac88150ec6007c4fa8a63142e046c10a803b00e1009e0038143003e1a445158a0700de28640c58a54803f123c8a885f700e2013c0ac8817001e00fc3f086910cd2018400f8027142e2a4c30292cb018e01061d580750011009e027857f0d2217dc030808f007e1d8c013860501b21aba013c69100c2007c038802702b2204c00787e10afe19a43fd8065075601ac0208075809a48f40cf844080d719244fd4065a5963f7a027c57f0d2201c430b8001004e324a023d15100c100fe40a81590bed00ce0268345029a186a012d3d3240e183c0228365009e05d2005c685007e002c06691510a6e14e40ba400b804a13c427a9151007e155c29b853901de1a1407180ab20d610f499f83a1008e0684019926d0fb615b400540478b4a1bf42b68046807f3dc48a88370805701945124025816a1574012904903d6125c03a40259a6a17947fd801d0d0a01ac69a803f004a43341b180811ee2049c29b81cf092e15748e4849f256a02243ad84d50056276a044c09d03ed020635d8558804b009469a855d0bca356a01fc06b00ba08a2012c0850832049a010c0230042009401f82eb0906002a019c1a101861f6c18c80328007000c2e640798006314a03bc00305d1006e001801a80db000c0a94069800620a2033c0031055)) (q (ReplayFast.packedGroup 5 0x76c273805f0a42002407b8479001e015c055813f2082383c34e807a801b19ac00980150d52001c00280010bca049c012800d13e2273c4fc893f03b6139c00b80090a4247ec18b9142802f000482680050b9611e403a814d071a0eac4fd841f1f92492c3d5400d800a000400980150d52001c3df85e5024e1a141b485cb001a276400e81db09ce017c290904d001203dc23c8075029a0e341d589e5083e04fc32890411edd003600a86a9000a172c005808d043a003429080410419005600280010bca049c02e848f045228644e989eb043a03dc008c3010d3a0432003c48f000a00042f281270016004c02e8485001a00ac2e580af002a1a1405e4001800a172c012800b013a0004247802d000e158400c8485001a006c00b80108037002c00c8485001a00140098001091e00b43df868d004e00cc30b81170c1e00240bc87850a4e11c420f852e80330014000848f005a001c01280190c12007c0374019891e0014000802d013600142e58025013a0004247802d002e002c00385610c86007c00640178d520182009c48f000a0004009803d0122023c012809d0b9601ac01680070ac2182402a4013891e001402e80030f7e00c400b801900361a143078365029a004a00dc34713aa08a42e5825d05da006c92b87df0fd21fac3aa802115c629dc4fd824f0ad6108c7988273057a0c2c05081d90b5e0112010c5cb13aa0bb492b87e90ed24354507401b96c22bfc54d8bb105be20ca00cc00300620174515800300620174342920705da4cdc3058017000a27542e592570fbe1fac00c8ae300fe29da00cc005000601742e5803113aa005c342920705da495c3f48769266e182c2f2812721aa2a2c0a58b5e802f00945164015807e01744fb4013801614fc80c80d501a1001631d8003002e0af448180150012000c346800b0032004c00d93590d3e130c84b8021000a292400e81350052175450b40299a7a0bc416f8b60800b0034353800513ca00745338a2f0c12017a002c605001a1a9c00e802905be00144ec8d3d13bd00a650b805f141d0086001890300164d64336800d002a002435386af248a0d1c7f889ec8037004c0058019001a240c00180270136006a009c0030d1a0b547f0801300e214143a4807d02223b22009c00305aa3f8401085050232002c00981f104bd0086001800b05aa004c0f88d0a8033240c48080030032009c00a80090016026c0408521003702cc01f401980061efc346802526b21a7c48180f1212e410400d8ea30051005600187bf0d1a00940058323002a4b14481800f0196008431d82bd00fa3f0416782d500320cd434f80f1003600a642284a10051) (q (ReplayFast.packedGroup 3 0xe24780030f7e0004342800b000e185c903860f02f20d948db80ac800f0004247805d000e4134357800504521794093868500260da400580110af6002402581db05e204fc200933b00a2066c91f93248013000400285e5024e000c02687bf0d0a0174012800900da2224011814e80130004002869d0bca049c2478003009a01740058229002215ec00391510026009435782290d0a012c178840100ee018c1d986eb0585001e0018005000201742e580250016001c0048a47120215ec06987670fca298c92b8a648013123c00980150d52001c3df800500021794093868500ba0da4114800d149227dc45189e1003a) (ReplayFast.packedGroup 0 0xa000400185e501ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30694 : (runProg 6 (evenMask 217) (s30694,get4 s30694 0) p30694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R (R Z5090 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z5779,Z1834,Z1834⟩,⟨(R (R Z2769 u118 118) u125 125),Z6920,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4130 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1110,(R Z5206 u90 90),Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z6190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z7165 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4414 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1361,(R Z5350 u90 90),Z1361,Z1361⟩,⟨(R Z2294 u76 76),Z6713,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3388,(R Z7437 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z621 u14 14),(R Z4806 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1644,(R Z5564 u93 93),Z1644,Z1644⟩,⟨Z2564,Z6806,Z2564,Z2564⟩,⟨Z3613,(R Z7716 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R (R Z5115 u20 20) u84 84),Z884,Z884⟩,⟨(R Z1893 u38 38),Z5823,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R (R Z6996 u28 28) u104 104),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z247,(R (R Z4167 u20 20) u84 84),Z247,Z247⟩,⟨(R u7 Z1145 7),Z5248,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z6330 u104 104),Z2177,Z2177⟩,⟨(R Z3119 u128 128),(R Z7208 u99 99),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R (R Z5388 u90 90) u107 107),Z1390,Z1390⟩,⟨(R u62 Z2351 62),Z6737,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,(R Z7474 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4845 u76 76),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5619 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u118 118),(R Z6840 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3651,(R Z7764 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R (R Z5136 u20 20) u84 84),Z958,Z958⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z5974,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2940 57),Z7078,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4266 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,Z5285,Z1196,Z1196⟩,⟨Z2213,Z6450,Z2213,Z2213⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7265 u99 99),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z496,(R (R (R Z4753 u20 20) u76 76) u84 84),Z496,Z496⟩,⟨(R u126 Z1541 126),Z5448,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z6756,Z2454,Z2454⟩,⟨Z3506,(R (R Z7524 u28 28) u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z733 71),(R Z4883 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1755 102),(R Z5673 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2661,(R Z6868 u99 99),Z2661,Z2661⟩,⟨Z3716,(R (R Z7825 u99 99) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4002 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u93 93),(R (R Z5170 u20 20) u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2048,Z6042,Z2048,Z2048⟩,⟨(R u121 Z2961 121),(R Z7133 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4338,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),(R Z5321 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2257,(R Z6559 u28 28),Z2257,Z2257⟩,⟨Z3339,(R Z7338 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4775 u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u127 Z1589 127),(R Z5515 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2509 57),Z6784,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R (R Z7592 u28 28) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5067 u20 20) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1791,Z5703,Z1791,Z1791⟩,⟨(R u120 Z2703 120),(R Z6891 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5097 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,(R Z5794 u107 107),Z1838,Z1838⟩,⟨(R u62 Z2790 62),(R Z6941 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4138 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1124 u118 118),Z5218,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2147,(R Z6206 u99 99),Z2147,Z2147⟩,⟨(R u121 Z3048 121),Z7189,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4438,Z387,Z387⟩,⟨Z1369,(R Z5356 u90 90),Z1369,Z1369⟩,⟨Z2313,Z6718,Z2313,Z2313⟩,⟨Z3415,(R (R Z7446 u28 28) u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1655 u128 128),(R Z5572 u93 93),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2579,Z6814,Z2579,Z2579⟩,⟨Z3618,(R Z7737 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5120 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1900 102),Z5838,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2865 127),(R Z7020 u99 99),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4182 u20 20) u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1158 71),Z5252,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u110 110),Z6366,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7222 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4602 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R Z5395 u90 90),Z1427,Z1427⟩,⟨Z2402,(R Z6741 u99 99),Z2402,Z2402⟩,⟨Z3469,Z7489,Z3469,Z3469⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4861 u76 76),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z6844 u28 28),Z2620,Z2620⟩,⟨Z3666,(R Z7780 u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R (R Z5151 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5991 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),(R Z7090 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4282 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5290,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2245,Z6498,Z2245,Z2245⟩,⟨Z3319,(R Z7276 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z503,(R (R (R Z4758 u20 20) u76 76) u84 84),Z503,Z503⟩,⟨Z1554,Z5471,Z1554,Z1554⟩,⟨Z2461,Z6761,Z2461,Z2461⟩,⟨Z3524,(R Z7530 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z4892 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,(R Z5678 u107 107),Z1762,Z1762⟩,⟨(R Z2665 u99 99),(R Z6876 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3735,(R Z7843 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4016 u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5176 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z2055 u56 56),Z6086,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7140 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4347,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z6594,Z2261,Z2261⟩,⟨Z3353,(R Z7358 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z551,(R Z4780 u76 76),Z551,Z551⟩,⟨Z1606,(R Z5524 u93 93),Z1606,Z1606⟩,⟨Z2530,(R Z6788 u104 104),Z2530,Z2530⟩,⟨Z3570,(R Z7596 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1821,(R Z5756 u107 107),Z1821,Z1821⟩,⟨Z2719,Z6895,Z2719,Z2719⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,(R Z5800 u107 107),Z1859,Z1859⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6961 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4150 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5229 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2157,Z6226,Z2157,Z2157⟩,⟨Z3071,(R Z7195 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R Z4478 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5373 u90 90) u107 107),Z1376,Z1376⟩,⟨Z2321,(R Z6724 u99 99),Z2321,Z2321⟩,⟨Z3425,(R Z7452 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4829 u76 76) u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1663 1),Z5590,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R Z6819 u28 28),Z2585,Z2585⟩,⟨Z3633,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R (R Z5125 u20 20) u84 84),Z932,Z932⟩,⟨Z1911,Z5848,Z1911,Z1911⟩,⟨(R u120 Z2911 120),(R Z7048 u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4219 u107 107),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1167 71),(R Z5268 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z6390,Z2200,Z2200⟩,⟨(R u126 Z3206 126),(R Z7248 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z450,Z4649,Z450,Z450⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5406 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2412,Z6745,Z2412,Z2412⟩,⟨Z3475,(R Z7502 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z713 7),(R Z4866 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u38 38),Z5639,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2633,(R Z6856 u99 99),Z2633,Z2633⟩,⟨Z3691,(R Z7800 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6006,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),(R Z7108 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4294 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,Z5298,Z1222,Z1222⟩,⟨Z2249,Z6522,Z2249,Z2249⟩,⟨Z3323,Z7295,Z3323,Z3323⟩⟩,⟨⟨Z515,(R (R (R Z4762 u20 20) u76 76) u84 84),Z515,Z515⟩,⟨Z1559,(R Z5479 u107 107),Z1559,Z1559⟩,⟨(R Z2477 u64 64),(R Z6772 u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,(R Z7557 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5058 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,Z5683,Z1771,Z1771⟩,⟨Z2674,Z6881,Z2674,Z2674⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4027 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5183 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2089 57),(R Z6130 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7153 u99 99) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4374 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5336 u90 90) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2280,Z6626,Z2280,Z2280⟩,⟨Z3372,(R Z7406 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z559,(R (R Z4789 u76 76) u90 90),Z559,Z559⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5542 u93 93) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6793,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7623 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1825,Z5763,Z1825,Z1825⟩,⟨Z2744,Z6899,Z2744,Z2744⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R (R (R Z5109 u20 20) u84 84) u93 93),Z873,Z873⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5812 u107 107),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u120 Z2854 120),Z6978,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4158 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5239,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,Z6294,Z2162,Z2162⟩,⟨(R (R Z3097 u28 28) u64 64),Z7200,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4506,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R Z5377 u90 90),Z1385,Z1385⟩,⟨(R (R Z2342 u110 110) u125 125),Z6731,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3434,(R (R Z7469 u99 99) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4840 u76 76) u107 107),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1672 1),Z5611,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,(R Z6834 u104 104),Z2602,Z2602⟩,⟨Z3644,(R (R Z7753 u28 28) u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3907,Z35,Z35⟩,⟨(R Z941 u20 20),(R (R Z5131 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5959,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7058 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4258 u90 90) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2208,(R Z6422 u99 99),Z2208,Z2208⟩,⟨(R u127 Z3256 127),(R Z7253 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z462 u14 14),Z4686,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1469 u30 30),(R Z5429 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 Z2437 127),Z6750,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3500,(R Z7515 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4871 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1749 102),Z5666,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2646,(R (R Z6864 u99 99) u104 104),Z2646,Z2646⟩,⟨Z3708,(R Z7810 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2018 71),Z6014,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z7129 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4322,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z5308,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,(R Z6546 u28 28),Z2253,Z2253⟩,⟨Z3327,Z7332,Z3327,Z3327⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4768 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1578 u63 63),Z5494,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6779,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3546,(R Z7588 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z776,(R (R Z5063 u20 20) u84 84),Z776,Z776⟩,⟨Z1787,Z5691,Z1787,Z1787⟩,⟨(R u120 Z2693 120),Z6887,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3763⟩⟩,⟨⟨⟨Z159,(R (R Z4122 u20 20) u84 84),Z159,Z159⟩,⟨Z1104,(R Z5196 u90 90),Z1104,Z1104⟩,⟨(R u121 Z2115 121),Z6173,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7157 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4387 u93 93) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,(R (R Z5343 u90 90) u107 107),Z1352,Z1352⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6650 u99 99),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3382,Z7420,Z3382,Z3382⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4797 u76 76) u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1637,(R (R Z5552 u93 93) u107 107),Z1637,Z1637⟩,⟨(R u121 Z2550 121),(R Z6799 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,(R (R Z7690 u28 28) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1829,Z5772,Z1829,Z1829⟩,⟨Z2761,Z6905,Z2761,Z2761⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z5092 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,Z5781,Z1835,Z1835⟩,⟨(R (R Z2770 u118 118) u125 125),Z6926,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4131 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1113,Z5210,Z1113,Z1113⟩,⟨(R Z2131 u107 107),(R Z6194 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3034 57),(R Z7166 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4422,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R Z5353 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,⟨Z3390,(R Z7439 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z625,(R Z4809 u76 76),Z625,Z625⟩,⟨Z1646,(R Z5566 u93 93),Z1646,Z1646⟩,⟨Z2570,(R Z6808 u28 28),Z2570,Z2570⟩,⟨Z3614,(R Z7723 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R (R Z5117 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1894 u38 38),Z5824,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6997 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4168 u20 20) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1146 7),(R Z5249 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u110 110),Z6354,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3120 u128 128),(R Z7210 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5390 u90 90),Z1391,Z1391⟩,⟨(R u62 Z2354 62),(R Z6738 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,(R Z7479 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4847 u76 76),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5623 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u118 118),(R (R Z6841 u28 28) u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3656,(R Z7765 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3927,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7079,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4267 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),Z5286,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,(R Z6454 u28 28),Z2242,Z2242⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7267 u104 104),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z497,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z497,Z497⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5452,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2456,(R Z6757 u99 99),Z2456,Z2456⟩,⟨Z3517,(R (R Z7526 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z736 71),(R Z4884 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1756 102),(R Z5674 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2662 u99 99),(R Z6869 u104 104),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3722,(R Z7827 u99 99),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z87,(R Z4010 u76 76),Z87,Z87⟩,⟨Z1076,(R (R Z5172 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z2052 u38 38),(R Z6062 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2962 121),(R Z7134 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4342,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R Z5327 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,(R Z6562 u28 28),Z2258,Z2258⟩,⟨Z3341,Z7340,Z3341,Z3341⟩⟩,⟨⟨Z547,(R Z4777 u76 76),Z547,Z547⟩,⟨(R u127 Z1597 127),(R Z5519 u93 93),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2512 57),Z6785,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z7593 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z783,(R (R Z5068 u20 20) u84 84),Z783,Z783⟩,⟨Z1818,(R Z5753 u107 107),Z1818,Z1818⟩,⟨(R u120 Z2704 120),Z6892,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R Z5098 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1839,(R Z5796 u107 107),Z1839,Z1839⟩,⟨Z2825,(R Z6949 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4139 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1125 u118 118),(R Z5222 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2149,(R Z6214 u104 104),Z2149,Z2149⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7191,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4446,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5357 u90 90),Z1372,Z1372⟩,⟨Z2316,Z6719,Z2316,Z2316⟩,⟨Z3417,(R (R Z7448 u28 28) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4819 u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1656 u128 128),(R Z5573 u93 93),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2581,Z6815,Z2581,Z2581⟩,⟨Z3619,(R Z7740 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R (R Z5121 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1902 102),Z5839,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 Z2866 127),(R Z7027 u104 104),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z4183 u20 20) u84 84),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1161 71),Z5253,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z6374 u99 99),Z2194,Z2194⟩,⟨(R u62 Z3181 62),Z7227,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z436,(R Z4614 u107 107),Z436,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5397 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2403,Z6742,Z2403,Z2403⟩,⟨Z3470,(R Z7491 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z705,(R Z4862 u76 76),Z705,Z705⟩,⟨Z1712,Z5634,Z1712,Z1712⟩,⟨Z2623,(R Z6845 u28 28),Z2623,Z2623⟩,⟨Z3670,(R Z7787 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R (R Z5152 u20 20) u84 84),Z969,Z969⟩,⟨(R u7 Z1987 7),Z5994,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z7097 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4283 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,Z5292,Z1210,Z1210⟩,⟨Z2246,(R Z6506 u99 99),Z2246,Z2246⟩,⟨Z3320,(R Z7283 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z509,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z509,Z509⟩,⟨Z1555,(R Z5474 u107 107),Z1555,Z1555⟩,⟨Z2463,Z6762,Z2463,Z2463⟩,⟨Z3525,(R (R Z7547 u99 99) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),(R Z4896 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1767,Z5680,Z1767,Z1767⟩,⟨Z2666,Z6878,Z2666,Z2666⟩,⟨Z3739,(R Z7844 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5178 u20 20) u84 84),Z1088,Z1088⟩,⟨(R (R Z2056 u38 38) u56 56),Z6090,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7145 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5332 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2262,(R Z6602 u99 99),Z2262,Z2262⟩,⟨Z3355,(R Z7379 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z553,(R Z4782 u76 76),Z553,Z553⟩,⟨Z1614,(R Z5525 u93 93),Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6789,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R (R Z7613 u99 99) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1822,(R Z5757 u107 107),Z1822,Z1822⟩,⟨Z2735,(R Z6896 u104 104),Z2735,Z2735⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R (R (R Z5105 u20 20) u84 84) u93 93),Z859,Z859⟩,⟨Z1860,(R Z5802 u107 107),Z1860,Z1860⟩,⟨(R Z2851 u63 63),(R Z6964 u99 99),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4151 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5231 u93 93),Z1129,Z1129⟩,⟨Z2159,(R Z6254 u28 28),Z2159,Z2159⟩,⟨(R Z3092 u64 64),(R Z7197 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4480 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1378,(R Z5374 u90 90),Z1378,Z1378⟩,⟨Z2332,(R Z6726 u104 104),Z2332,Z2332⟩,⟨Z3427,(R Z7461 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z683 78),(R Z4832 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1666 1),Z5592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,(R Z6822 u99 99),Z2586,Z2586⟩,⟨Z3635,(R (R Z7750 u28 28) u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R Z5128 u20 20) u84 84),Z935,Z935⟩,⟨Z1923,Z5858,Z1923,Z1923⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z7049,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4223,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1169 71),Z5269,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z6406,Z2204,Z2204⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z7249 u28 28),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z454,Z4654,Z454,Z454⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5410 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2425 u63 63),Z6746,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3489,(R Z7505 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4868 u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1743 102),(R Z5663 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2634,(R Z6858 u104 104),Z2634,Z2634⟩,⟨Z3694,(R Z7801 u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3982 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z6009 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z7118 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4306 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1223 120),Z5299,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2250,(R Z6534 u28 28),Z2250,Z2250⟩,⟨Z3324,(R Z7300 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z518,(R (R (R Z4763 u20 20) u76 76) u84 84),Z518,Z518⟩,⟨Z1564,Z5482,Z1564,Z1564⟩,⟨(R Z2479 u64 64),(R Z6774 u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3531,Z7566,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z5685,Z1773,Z1773⟩,⟨Z2680,Z6884,Z2680,Z2680⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5185 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2095 57),Z6138,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7154 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4375 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),(R (R Z5338 u90 90) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2282,(R (R Z6634 u99 99) u104 104),Z2282,Z2282⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z561,(R (R (R Z4790 u76 76) u90 90) u107 107),Z561,Z561⟩,⟨Z1633,(R Z5545 u93 93),Z1633,Z1633⟩,⟨(R u121 Z2544 121),Z6794,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,Z7627,Z3593,Z3593⟩⟩,⟨⟨Z811,(R (R (R Z5080 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨Z1826,Z5766,Z1826,Z1826⟩,⟨Z2745,Z6900,Z2745,Z2745⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R (R (R Z5110 u20 20) u84 84) u93 93),Z881,Z881⟩,⟨(R (R Z1867 u99 99) u104 104),Z5817,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u120 Z2855 120),(R Z6982 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4160 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5241,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R Z6310 u28 28),Z2164,Z2164⟩,⟨Z3107,Z7201,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z418 65),Z4508,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,(R Z5380 u90 90),Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u125 125),Z6733,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3437,(R Z7470 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z690 78),(R Z4842 u76 76),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u1 Z1674 1),Z5613,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2607 u118 118),Z6835,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3645,(R Z7755 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3911 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R (R Z5132 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5962,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7072 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4259 u90 90) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5278 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R Z6430 u104 104),Z2209,Z2209⟩,⟨(R u127 Z3257 127),(R Z7254 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z473 78),Z4702,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1470 u30 30),Z5435,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2441 127),Z6751,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3501,(R Z7517 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4872 u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1750 102),Z5667,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2652,(R Z6865 u99 99),Z2652,Z2652⟩,⟨Z3710,Z7813,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3994 u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R (R Z5165 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u71 Z2019 71),Z6018,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4330,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R Z5315 u90 90),Z1235,Z1235⟩,⟨Z2254,(R (R Z6550 u28 28) u104 104),Z2254,Z2254⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4770 u76 76) u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1579 u63 63),Z5495,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6780,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3547,(R Z7589 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z777,(R (R (R Z5064 u20 20) u84 84) u107 107),Z777,Z777⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨Z2695,Z6888,Z2695,Z2695⟩,Z3764⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4124 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,(R (R Z5199 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6175,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z7158 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4399 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,(R Z5344 u90 90),Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6674 u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3384,(R Z7424 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z572 u28 28),(R Z4801 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1638,(R (R Z5553 u93 93) u107 107),Z1638,Z1638⟩,⟨(R u121 Z2551 121),(R Z6801 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,(R Z7693 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z5774,Z1830,Z1830⟩,⟨Z2764,Z6906,Z2764,Z2764⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z5095 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z5784,Z1836,Z1836⟩,⟨(R u62 Z2777 62),Z6934,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨Z2136,Z6198,Z2136,Z2136⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7176,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4430,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R (R Z5354 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,Z6716,Z2304,Z2304⟩,⟨Z3412,(R Z7444 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z626 78),(R Z4811 u76 76),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1649,(R Z5567 u93 93),Z1649,Z1649⟩,⟨Z2573,(R Z6811 u99 99),Z2573,Z2573⟩,⟨Z3615,(R (R Z7734 u28 28) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,Z5826,Z1897,Z1897⟩,⟨(R u127 Z2862 127),(R Z7002 u99 99),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4170 u20 20) u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1148 7),Z5250,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u110 110),Z6358,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4594 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5391 u90 90),Z1392,Z1392⟩,⟨(R u62 Z2360 62),Z6739,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z7481 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4859 u76 76) u107 107),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1695 65),Z5626,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6842 u28 28),Z2613,Z2613⟩,⟨Z3663,(R (R Z7777 u99 99) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3935,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z5149 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z5986,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z7080,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4274 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5287,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2243,Z6486,Z2243,Z2243⟩,⟨Z3317,(R (R Z7273 u99 99) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z499,(R (R (R Z4755 u20 20) u76 76) u84 84),Z499,Z499⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5464 u107 107),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2458,(R Z6759 u104 104),Z2458,Z2458⟩,⟨Z3519,(R Z7527 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),(R Z4885 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1757 102),(R Z5675 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2663 u99 99),(R Z6874 u104 104),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3729,(R Z7828 u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4012 u76 76),Z88,Z88⟩,⟨Z1077,(R (R Z5173 u20 20) u84 84),Z1077,Z1077⟩,⟨(R (R Z2053 u38 38) u56 56),Z6070,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2963 121),(R Z7135 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,Z4343,Z334,Z334⟩,⟨(R u57 Z1254 57),(R (R Z5328 u90 90) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2259,(R Z6566 u28 28),Z2259,Z2259⟩,⟨Z3351,(R (R Z7355 u28 28) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4778 u76 76),Z548,Z548⟩,⟨(R u127 Z1598 127),(R Z5522 u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2518 57),(R Z6786 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z7594 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z5069 u20 20) u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1819,(R Z5754 u107 107),Z1819,Z1819⟩,⟨(R u120 Z2709 120),Z6893,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R Z5100 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1844,(R Z5797 u107 107),Z1844,Z1844⟩,⟨Z2837,(R Z6952 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4142 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1126 u118 118),(R Z5223 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2151,Z6218,Z2151,Z2151⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7192 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5358 u90 90),Z1373,Z1373⟩,⟨Z2318,Z6720,Z2318,Z2318⟩,⟨Z3422,(R Z7449 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4824 u76 76) u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1657 u128 128),(R Z5582 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2582,Z6816,Z2582,Z2582⟩,⟨Z3620,(R (R Z7741 u28 28) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5122 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),Z5841,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 Z2868 127),(R Z7043 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4184 u20 20) u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1163 71),Z5254,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R Z6382 u104 104),Z2196,Z2196⟩,⟨(R u62 Z3191 62),(R Z7241 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z440,(R Z4616 u107 107),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5398 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2406,(R Z6743 u104 104),Z2406,Z2406⟩,⟨Z3471,(R Z7494 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),(R Z4863 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,Z5636,Z1726,Z1726⟩,⟨Z2629,(R Z6849 u99 99),Z2629,Z2629⟩,⟨Z3689,(R (R Z7798 u99 99) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5153 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5998,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7100 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4284 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),Z5294,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2247,(R Z6514 u104 104),Z2247,Z2247⟩,⟨Z3321,(R Z7285 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z512,(R (R (R Z4760 u20 20) u76 76) u84 84),Z512,Z512⟩,⟨Z1556,(R Z5475 u107 107),Z1556,Z1556⟩,⟨Z2472,Z6767,Z2472,Z2472⟩,⟨Z3527,(R Z7548 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z746 71),(R Z4899 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,Z5681,Z1768,Z1768⟩,⟨Z2668,Z6879,Z2668,Z2668⟩,⟨Z3754,(R Z7845 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1089,(R (R Z5179 u20 20) u84 84),Z1089,Z1089⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7147 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4362,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1296,(R (R Z5333 u90 90) u93 93),Z1296,Z1296⟩,⟨Z2264,(R Z6610 u104 104),Z2264,Z2264⟩,⟨Z3357,(R Z7401 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z555,(R (R (R Z4785 u76 76) u90 90) u93 93),Z555,Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5526 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z6790,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,(R Z7614 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z800 78),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1823,(R Z5759 u107 107),Z1823,Z1823⟩,⟨Z2740,Z6897,Z2740,Z2740⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R (R Z5107 u20 20) u84 84) u93 93),Z864,Z864⟩,⟨Z1864,(R Z5805 u107 107),Z1864,Z1864⟩,⟨(R u120 Z2852 120),(R Z6972 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5233 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2160,Z6278,Z2160,Z2160⟩,⟨(R (R Z3093 u28 28) u64 64),Z7198,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4486,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1381,(R Z5375 u90 90),Z1381,Z1381⟩,⟨Z2334,Z6727,Z2334,Z2334⟩,⟨Z3428,(R Z7463 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z684 78),(R Z4836 u76 76),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1668 1),Z5596,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2589,Z6825,Z2589,Z2589⟩,⟨Z3637,(R (R Z7751 u28 28) u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3895 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1957 102),Z5957,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7050,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4254 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z5271,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2206,(R Z6410 u28 28),Z2206,Z2206⟩,⟨(R u127 Z3254 127),(R (R Z7250 u28 28) u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z456,Z4668,Z456,Z456⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5419 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2430 127),Z6747,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3491,Z7508,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4869 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1744 102),Z5664,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2635,Z6859,Z2635,Z2635⟩,⟨Z3696,(R Z7808 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3983 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z6010 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),(R Z7121 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4314 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),Z5301,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2251,(R Z6538 u28 28),Z2251,Z2251⟩,⟨Z3325,Z7320,Z3325,Z3325⟩⟩,⟨⟨Z519,(R (R (R Z4764 u20 20) u76 76) u84 84),Z519,Z519⟩,⟨Z1574,Z5486,Z1574,Z1574⟩,⟨(R Z2480 u64 64),Z6775,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,(R Z7568 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z758,(R (R Z5060 u20 20) u84 84),Z758,Z758⟩,⟨Z1779,Z5687,Z1779,Z1779⟩,⟨(R Z2687 u56 56),Z6885,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3760⟩⟩,⟨⟨⟨Z141,(R Z4042 u76 76),Z141,Z141⟩,⟨(R Z1102 u30 30),(R (R Z5188 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2097 57),(R Z6149 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7155 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4382 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5340 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2285,(R Z6638 u99 99),Z2285,Z2285⟩,⟨Z3375,(R Z7416 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z564,(R (R Z4792 u76 76) u90 90),Z564,Z564⟩,⟨Z1634,(R Z5546 u93 93),Z1634,Z1634⟩,⟨(R u121 Z2547 121),Z6795,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R Z7633 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z5768,Z1827,Z1827⟩,⟨Z2757,Z6902,Z2757,Z2757⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R (R (R Z5111 u20 20) u84 84) u93 93),Z882,Z882⟩,⟨(R (R Z1869 u99 99) u104 104),Z5818,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6988,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4162 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5243,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z6318,Z2166,Z2166⟩,⟨Z3117,Z7203,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z421 65),(R Z4554 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R (R Z5383 u90 90) u107 107),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),Z6734,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3439,(R Z7471 u99 99),Z3439,Z3439⟩⟩,⟨⟨(R u78 Z692 78),(R Z4843 u76 76),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u1 Z1675 1),Z5615,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2608 u118 118),Z6836,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3647,(R (R Z7759 u28 28) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3915,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R (R Z5133 u20 20) u84 84),Z943,Z943⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z5966,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2938 57),(R Z7075 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4262 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,(R Z5279 u107 107),Z1182,Z1182⟩,⟨Z2210,Z6434,Z2210,Z2210⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7255 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z484 78),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1471 u30 30),Z5437,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 Z2443 127),Z6753,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3503,Z7518,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4874 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1751 102),Z5670,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2657,(R Z6866 u99 99),Z2657,Z2657⟩,⟨Z3713,(R (R Z7823 u99 99) u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3995 u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u93 93),(R (R Z5166 u20 20) u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2023 71),Z6029,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R Z7131 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4334 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R Z5318 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2255,(R Z6554 u28 28),Z2255,Z2255⟩,⟨Z3333,(R Z7336 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4772 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u127 Z1586 127),Z5497,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6782,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3550,(R (R Z7590 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨Z778,(R (R Z5065 u20 20) u84 84),Z778,Z778⟩,⟨Z1789,Z5694,Z1789,Z1789⟩,⟨(R u120 Z2697 120),Z6889,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3773⟩⟩,⟨⟨⟨Z163,(R (R (R Z4126 u20 20) u84 84) u90 90),Z163,Z163⟩,⟨Z1107,(R Z5200 u90 90),Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z6178,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7163 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4402 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5345 u90 90),Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6678 u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3385,(R Z7427 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4803 u76 76),Z599,Z599⟩,⟨Z1640,(R (R Z5557 u93 93) u107 107),Z1640,Z1640⟩,⟨Z2556,Z6802,Z2556,Z2556⟩,⟨Z3610,(R (R Z7713 u99 99) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,Z5775,Z1831,Z1831⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6910 u99 99),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5096 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R Z5790 u107 107),Z1837,Z1837⟩,⟨(R u62 Z2781 62),(R Z6939 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1116,Z5216,Z1116,Z1116⟩,⟨Z2141,Z6202,Z2141,Z2141⟩,⟨(R u121 Z3046 121),Z7188,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4434 u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1365 u28 28),(R Z5355 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z6717,Z2310,Z2310⟩,⟨Z3413,(R Z7445 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4814 u76 76) u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1654 u128 128),(R Z5570 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2576,(R Z6813 u104 104),Z2576,Z2576⟩,⟨Z3616,(R (R Z7736 u28 28) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5119 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),Z5833,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2863,(R Z7018 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4171 u20 20) u84 84),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1149 7),Z5251,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u110 110),(R Z6362 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7220 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4595 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5392 u90 90),Z1393,Z1393⟩,⟨Z2401,Z6740,Z2401,Z2401⟩,⟨Z3447,Z7483,Z3447,Z3447⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4860 u76 76),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1703 65),Z5630,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R (R Z6843 u28 28) u104 104),Z2619,Z2619⟩,⟨Z3665,(R Z7778 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3939 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R (R Z5150 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5990 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),(R Z7085 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4278 u90 90) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5288,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2244,(R Z6494 u28 28),Z2244,Z2244⟩,⟨Z3318,(R Z7274 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z500,(R (R (R Z4756 u20 20) u76 76) u84 84),Z500,Z500⟩,⟨Z1553,Z5467,Z1553,Z1553⟩,⟨Z2459,Z6760,Z2459,Z2459⟩,⟨Z3521,(R Z7528 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z740 71),(R Z4887 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R Z5676 u107 107),Z1758,Z1758⟩,⟨(R Z2664 u99 99),(R Z6875 u104 104),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3733,(R Z7830 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5174 u20 20) u84 84),Z1079,Z1079⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6082 u104 104),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7136 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4345,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5330 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,Z6586,Z2260,Z2260⟩,⟨Z3352,(R (R Z7357 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z550,(R Z4779 u76 76),Z550,Z550⟩,⟨(R Z1600 u93 93),(R (R Z5523 u93 93) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2521 57),Z6787,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,(R Z7595 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z5071 u20 20) u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1820,(R Z5755 u107 107),Z1820,Z1820⟩,⟨(R Z2716 u84 84),(R Z6894 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1858,(R Z5798 u107 107),Z1858,Z1858⟩,⟨(R Z2848 u56 56),Z6955,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z194,(R (R Z4143 u20 20) u84 84),Z194,Z194⟩,⟨(R Z1127 u118 118),(R Z5227 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2154,Z6222,Z2154,Z2154⟩,⟨(R u121 Z3059 121),Z7193,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4462,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,(R Z5361 u90 90),Z1375,Z1375⟩,⟨Z2320,(R Z6721 u28 28),Z2320,Z2320⟩,⟨Z3424,(R Z7450 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z680 78),(R Z4828 u76 76),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1658 u128 128),(R Z5589 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2584,Z6818,Z2584,Z2584⟩,⟨Z3632,(R (R Z7743 u28 28) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5123 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1905 102),Z5843,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2869 127),(R Z7046 u99 99),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4199 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1165 71),Z5256,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z6386,Z2198,Z2198⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7243 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z443,Z4644,Z443,Z443⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5401 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2408,Z6744,Z2408,Z2408⟩,⟨Z3472,Z7499,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),(R Z4864 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u38 38),Z5638,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2632,Z6852,Z2632,Z2632⟩,⟨Z3690,(R Z7799 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5155 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z6002 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z7102 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4291 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1217 120),Z5296,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2248,Z6518,Z2248,Z2248⟩,⟨Z3322,Z7287,Z3322,Z3322⟩⟩,⟨⟨Z514,(R (R (R Z4761 u20 20) u76 76) u84 84),Z514,Z514⟩,⟨Z1558,(R Z5477 u107 107),Z1558,Z1558⟩,⟨(R Z2475 u64 64),(R Z6769 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,(R Z7550 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,Z5682,Z1770,Z1770⟩,⟨Z2669,Z6880,Z2669,Z2669⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5181 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),Z6114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7152 u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4370 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5334 u90 90) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2279,Z6614,Z2279,Z2279⟩,⟨Z3359,(R Z7404 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z557,(R (R Z4787 u76 76) u90 90),Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5530 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6791,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7616 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z804,(R (R (R Z5076 u20 20) u84 84) u90 90),Z804,Z804⟩,⟨Z1824,Z5762,Z1824,Z1824⟩,⟨Z2741,Z6898,Z2741,Z2741⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,(R (R (R Z5108 u20 20) u84 84) u93 93),Z869,Z869⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5809 u107 107),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6976,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5235,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,Z6286,Z2161,Z2161⟩,⟨(R (R Z3094 u28 28) u64 64),Z7199,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4492,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1384,(R Z5376 u90 90),Z1384,Z1384⟩,⟨Z2336,Z6729,Z2336,Z2336⟩,⟨Z3430,Z7465,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z686 78),(R Z4839 u76 76),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1669 1),(R Z5608 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2596,Z6827,Z2596,Z2596⟩,⟨Z3642,(R (R Z7752 u28 28) u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3903 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R Z5130 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z5958,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7051,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4255 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5273,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6414,Z2207,Z2207⟩,⟨(R u127 Z3255 127),(R (R Z7252 u28 28) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z460,Z4674,Z460,Z460⟩,⟨Z1461,(R Z5425 u93 93),Z1461,Z1461⟩,⟨(R u127 Z2435 127),Z6749,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3498,(R Z7512 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4870 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5665,Z1746,Z1746⟩,⟨Z2643,Z6861,Z2643,Z2643⟩,⟨Z3707,(R Z7809 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3986 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z6011 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),(R Z7123 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4318,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1228 120),Z5303,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2252,(R (R Z6542 u28 28) u99 99),Z2252,Z2252⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z531,(R (R (R Z4766 u20 20) u76 76) u84 84),Z531,Z531⟩,⟨(R Z1577 u63 63),Z5488,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2487,Z6776,Z2487,Z2487⟩,⟨Z3545,(R Z7578 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z765,(R (R Z5061 u20 20) u84 84),Z765,Z765⟩,⟨Z1782,Z5689,Z1782,Z1782⟩,⟨(R (R Z2689 u20 20) u56 56),Z6886,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3762⟩⟩,⟨⟨⟨Z156,(R Z4044 u76 76),Z156,Z156⟩,⟨Z1103,(R Z5195 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R Z6151 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,(R Z7156 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4386 u93 93) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z5342 u90 90),Z1341,Z1341⟩,⟨(R Z2289 u107 107),(R Z6642 u99 99),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3380,(R Z7418 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4793 u76 76) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1635,(R Z5549 u93 93),Z1635,Z1635⟩,⟨(R u121 Z2548 121),(R Z6796 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7639,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z5769,Z1828,Z1828⟩,⟨Z2758,Z6903,Z2758,Z2758⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,(R (R (R Z5113 u20 20) u84 84) u93 93),Z883,Z883⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R u120 Z2857 120),(R (R Z6994 u28 28) u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4166 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5245,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z6322 u99 99),Z2171,Z2171⟩,⟨(R Z3118 u128 128),Z7204,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4562,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R (R Z5384 u90 90) u107 107),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),Z6735,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,(R Z7472 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z695 78),(R Z4844 u76 76),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1678 1),(R Z5618 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2610,(R Z6839 u28 28),Z2610,Z2610⟩,⟨Z3649,(R Z7763 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3919 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,(R (R Z5134 u20 20) u84 84),Z954,Z954⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5970,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7077 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4264 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1184,(R Z5283 u107 107),Z1184,Z1184⟩,⟨Z2212,Z6438,Z2212,Z2212⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7256 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5445 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2449 u107 107),(R Z6754 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,(R Z7523 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z4881 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,(R Z5672 u107 107),Z1752,Z1752⟩,⟨(R Z2660 u99 99),(R Z6867 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3715,(R (R Z7824 u99 99) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3998 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u93 93),(R (R Z5167 u20 20) u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2035,Z6030,Z2035,Z2035⟩,⟨(R u121 Z2957 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4335 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5319 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,(R Z6558 u28 28),Z2256,Z2256⟩,⟨Z3337,Z7337,Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4774 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u127 Z1588 127),(R (R Z5512 u93 93) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩,⟨Z3551,(R Z7591 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5066 u20 20) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨(R u120 Z2698 120),Z6890,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3775⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5202 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6182,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z7164 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4407 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,(R Z5346 u90 90),Z1359,Z1359⟩,⟨(R (R Z2293 u76 76) u107 107),Z6694,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3386,(R Z7434 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4804 u76 76) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1643,(R Z5560 u93 93),Z1643,Z1643⟩,⟨Z2560,Z6803,Z2560,Z2560⟩,⟨Z3611,(R Z7714 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6912 u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30694 ok30694)
