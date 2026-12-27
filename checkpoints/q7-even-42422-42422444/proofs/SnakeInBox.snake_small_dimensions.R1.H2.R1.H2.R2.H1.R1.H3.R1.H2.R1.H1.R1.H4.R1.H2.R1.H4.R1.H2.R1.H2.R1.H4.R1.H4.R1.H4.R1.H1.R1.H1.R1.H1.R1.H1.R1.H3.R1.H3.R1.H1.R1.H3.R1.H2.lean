import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 475147) (lf 7010456384819777716246) (lf 90117)) (node (lf 90068884478223274941366282) (lf 125357211287616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 105560230510656) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 1130525564072607792) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1122438) (lf 119856096297018) (lf 8560081971703559094304) (lf 1122438)) (node (lf 11215908654132681342992) (lf 9150404810258172526636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357961242) (lf 1117019159478976598) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 5682263782215928414216) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 12214255640) (lf 8560262118987189125158) (lf 819742003734659206)) (node (lf 69823350956091) (lf 1144019866924613684) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099005867797004484) (lf 1130531058946473992) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3211583) (lf 7969741112153366380552) (lf 3211583) (lf 3211583))) (node (node (lf 1573025) (lf 136347495694360) (lf 1573025) (lf 1573025)) (node (lf 15369543875) (lf 100062001283126) (lf 15369543875) (lf 15369543875)) (node (lf 13503516619794991923246) (lf 1130507970812559392) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441003) (lf 828759097855049740) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204359) (lf 1138784) (lf 6494001593950499291158) (lf 1204359)) (node (lf 59926403915789) (lf 14227865684) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834406036) (lf 1117009263874179144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007707) (lf 1130525565012131902) (lf 1007707) (lf 1007707))) (node (node (lf 94567463469188) (lf 1144019866924613639) (lf 7969741127546529169444) (lf 94567463469188)) (node (lf 1387172460461588500) (lf 954857684640268332) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810645) (lf 1035953265466703968) (lf 1810645) (lf 1810645)) (node (lf 3162391) (lf 6051207670890045292552) (lf 3162391) (lf 3162391))) (node (node (lf 10330573015638421438472) (lf 94563771711512) (lf 8560145030894435418160) (lf 10330573015638421438472)) (node (lf 140200551833759) (lf 136347495612468) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407277777095) (lf 1103509461450686476) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 8560081958509419560968) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 119858310889516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 1026920777712959542) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007699) (lf 138001058660388) (lf 1007699) (lf 1007699)) (node (lf 3375481) (lf 7305586274501646270484) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 1116987274648551468) (lf 7305793441184017317910) (lf 4630618117)) (node (lf 792728653582860428) (lf 14630600794) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603545) (lf 1144039658134208584) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826438225983) (lf 1103512763877933126) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288604689) (lf 126453166162006) (lf 1071957877390688292) (lf 3288604689)) (node (lf 135802102669463) (lf 8486484153190006341676) (lf 135802102669463) (lf 135802102669463)) (node (lf 17047478430) (lf 137998776573974) (lf 17047478430) (lf 17047478430)) (node (lf 3244321) (lf 6493947543058389352456) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 7114014744) (lf 909834889216999492) (lf 4228128799)) (node (lf 106115691389089) (lf 136347495776308) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047274597) (lf 1130494776001740822) (lf 7047274597) (lf 7047274597)) (node (lf 3539285) (lf 7453367386077380771848) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 15435874356) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123517960) (lf 126450682888250) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2056403) (lf 138001058676774) (lf 2056403) (lf 2056403)) (node (lf 3359103) (lf 8560027921910960783380) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 9060483124) (lf 8191210137324945391642) (lf 319495)) (node (lf 11879702695) (lf 17046683754) (lf 11879702695) (lf 11879702695)) (node (lf 66526426767385) (lf 1144030862041235540) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 1130534363923857512) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 1035953267681312868) (lf 891813892429758502) (lf 1220629)) (node (lf 136352328261814) (lf 981884780365135924) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789603) (lf 1130494775062216712) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 6125057697579801018376) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 116554675683352) (lf 8191327250706466537534) (lf 14966579351)) (node (lf 5570650179) (lf 9150449851752004452406) (lf 5570650179) (lf 5570650179)) (node (lf 61030076801067) (lf 1130496975293464602) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440993) (lf 6124985642184786214924) (lf 3440993) (lf 3440993))) (node (node (lf 7046750245) (lf 12885426234) (lf 7046750245) (lf 7046750245)) (node (lf 1810573) (lf 136347495694394) (lf 1810573) (lf 1810573)) (node (lf 8121147479) (lf 1130511270018580522) (lf 8121147479) (lf 8121147479)) (node (lf 9060401176) (lf 7453277320681902964756) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 548871) (lf 1105992) (lf 828750302432985110) (lf 548871)) (node (lf 783720904639398026) (lf 139650862661696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132995624981) (lf 8486529200181396406336) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456473) (lf 138001461477438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 352267) (lf 126453166161978) (lf 999900283084193824) (lf 352267)) (node (lf 105564995961004) (lf 981879282807029804) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245001371) (lf 1144050653250650198) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 6272559592575707807752) (lf 3293453) (lf 3293453))) (node (node (lf 819742003734659206) (lf 704536) (lf 855785095679164458) (lf 819742003734659206)) (node (lf 69823216705583) (lf 6443040820) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 1130491476795719692) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 6494019600652427411464) (lf 3375425) (lf 3375425))) (node (node (lf 3422855203) (lf 1144039658134208536) (lf 3422855203) (lf 3422855203)) (node (lf 15369543813) (lf 1116992771199778870) (lf 15369543813) (lf 15369543813)) (node (lf 16040911023) (lf 1130522264463933472) (lf 16040911023) (lf 16040911023)) (node (lf 3211631) (lf 855785093665898508) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1335435) (lf 15436177510) (lf 8191102048734865047574) (lf 1335435)) (node (lf 11068532859376786243596) (lf 136353669906516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232775721031) (lf 125351037157448) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007725) (lf 1130512371275055172) (lf 1007725) (lf 1007725))) (node (node (lf 81605370723245044590002182) (lf 126452897726536) (lf 7969759141945038684196) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 1035922479140896812) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 126450951569504) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 828744803935240200) (lf 3293463) (lf 3293463))) (node (node (lf 10404224882845061103626) (lf 1116987273641295896) (lf 7969885249331675054128) (lf 10404224882845061103626)) (node (lf 1144019871287591070) (lf 1035947767908483124) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407143526567) (lf 1130488178797658132) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 909828288926007304) (lf 3342663) (lf 3342663))) (node (node (lf 6778363941) (lf 11543593004) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 1116992771199942710) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 1103492970386636836) (lf 679987) (lf 679987)) (node (lf 3473785) (lf 6125039689778361270292) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000343173) (lf 100059182432267) (lf 8560262110191096102934) (lf 10000343173)) (node (lf 1433647) (lf 15435874400) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 139646433312840) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310388959) (lf 1130531063375659082) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1812127763) (lf 139647305891926) (lf 8191327236412815376420) (lf 1812127763)) (node (lf 105015642742935) (lf 94565114314796) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 138001460928574) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 7453178234893030866952) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 105558888153112) (lf 1071964475802632260) (lf 6375596059)) (node (lf 106115557105825) (lf 100061329965110) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500738633) (lf 1130507970141470742) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490135) (lf 7453376393276635529224) (lf 3490135) (lf 3490135))) (node (node (lf 6912663591) (lf 12214288438) (lf 6912663591) (lf 6912663591)) (node (lf 12175256455500754599946) (lf 116554004594746) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 1130512369261789222) (lf 1728691) (lf 1728691)) (node (lf 3506559) (lf 7231871355800711905300) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 136348770959412) (lf 828752502127362080) (lf 1368199)) (node (lf 12819226795) (lf 94562832252972) (lf 12819226795) (lf 12819226795)) (node (lf 16644776148) (lf 1117012562409111638) (lf 16644776148) (lf 16644776148)) (node (lf 3350935) (lf 5903588682303826657288) (lf 3350935) (lf 3350935))) (node (node (lf 14228299922) (lf 1144039659006836836) (lf 1044936279760633894) (lf 14228299922)) (node (lf 34638576115755) (lf 4832313396) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876069) (lf 1130500272620437512) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 7010501413119470108680) (lf 3424565) (lf 3424565))) (node (node (lf 35736342749209) (lf 119852807929880) (lf 8560262135479863541828) (lf 35736342749209)) (node (lf 14161584323) (lf 981884780365283382) (lf 14161584323) (lf 14161584323)) (node (lf 109412288167125515646877738) (lf 1130511268944838682) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375461) (lf 7231799293808627335180) (lf 3375461) (lf 3375461))) (node (node (lf 3288637449) (lf 14630469690) (lf 3288637449) (lf 3288637449)) (node (lf 6375989323) (lf 1144040757645852730) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 1130525563669954602) (lf 8523800631) (lf 8523800631)) (node (lf 125353386082328) (lf 972878684514615316) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 548899) (lf 14228217940) (lf 8191075027137100775446) (lf 548899)) (node (lf 95668988559498) (lf 786504) (lf 95668988559498) (lf 95668988559498)) (node (lf 102762974726246480931749908) (lf 9371981922920320254016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121531563521933528) (lf 138003608961118) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1400971) (lf 139647305891898) (lf 7969885240535582031904) (lf 1400971)) (node (lf 3557187603) (lf 864785691287486508) (lf 3557187603) (lf 3557187603)) (node (lf 9224362949183415074970) (lf 1026940568922259546) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 7305577260705321746440) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 15435874328) (lf 855785096081817648) (lf 18143619768329)) (node (lf 96114251527134608588390430) (lf 139646433034292) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 57731273252903) (lf 1130500272888872972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 7453250292487068925960) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 139646433312792) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 8486484158687564480566) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040927409) (lf 1103473179177041956) (lf 16040927409) (lf 16040927409)) (node (lf 3482023) (lf 8560289126291302236172) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 16643981323) (lf 7969786155846221561878) (lf 1597603)) (node (lf 103915460059301) (lf 15301640278) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232641372183) (lf 119853210615880) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056413) (lf 1103509465208782916) (lf 2056413) (lf 2056413))) (node (node (lf 1433735) (lf 116557561380948) (lf 8560081973902582349860) (lf 1433735)) (node (lf 11437512784544503578646) (lf 9150539918246993887276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451407) (lf 1144050653250650208) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 7453160220494521352200) (lf 3162395) (lf 3162395))) (node (node (lf 120407194820755) (lf 125351036878872) (lf 882809992917844030) (lf 120407194820755)) (node (lf 175926223028272) (lf 125351037239348) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 138001058529300) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 1071957875511640072) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565667) (lf 475188) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 105558888153146) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007267) (lf 1130531060825522212) (lf 2007267) (lf 2007267)) (node (lf 3219847) (lf 7305631310497920057364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 4832264203) (lf 8560009910810986151962) (lf 11074117765)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 1117009263874195540) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678910) (lf 1130525566756962392) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 828755801064947750) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9371972904725949218860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401323098144) (lf 1130480481410842632) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195179) (lf 6493974564656153624584) (lf 3195179) (lf 3195179))) (node (node (lf 10805829787) (lf 116553870278680) (lf 1044943977549987910) (lf 10805829787)) (node (lf 869299194305052832) (lf 1035927976698921014) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638257893) (lf 1130514567211335702) (lf 15638257893) (lf 15638257893)) (node (lf 3490139) (lf 8781541966586139164680) (lf 3490139) (lf 3490139))) (node (node (lf 127005875364007) (lf 12214517814) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 119852807929914) (lf 14698504387) (lf 14698504387)) (node (lf 958549) (lf 1103509463195516966) (lf 958549) (lf 958549)) (node (lf 1105944) (lf 8191102047635353419796) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1677860873) (lf 1026920777309929483) (lf 8560027928508030550048) (lf 1677860873)) (node (lf 16040583343) (lf 94564442865708) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 7114326102) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 6493884492663606050824) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1144040758250029158) (lf 7969876236634862157862) (lf 1237015)) (node (lf 11585104751532957909034) (lf 7114014772) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280612) (lf 1103489669972656136) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 8560027915313891016712) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293649) (lf 136347495612440) (lf 8191327255104513048646) (lf 53330676293649)) (node (lf 15235342531) (lf 100062672257078) (lf 15235342531) (lf 15235342531)) (node (lf 7315693613) (lf 1130525562596212762) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 8191093036038052151308) (lf 3539301) (lf 3539301))) (node (node (lf 1333122667527847972) (lf 868410) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7449862223) (lf 954868679756546112) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 138001058758704) (lf 17114800375) (lf 17114800375)) (node (lf 136348502523928) (lf 8560181044298291658772) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 1204357) (lf 14630469643) (lf 828752501456273430) (lf 1204357)) (node (lf 24741897609229) (lf 16643981384) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 116554675683400) (lf 121510599237829) (lf 121510599237829)) (node (lf 1121530463204868280) (lf 1130511271360757822) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1206973497100812292) (lf 1026926277485690944) (lf 8560289137286418513952) (lf 1206973497100812292)) (node (lf 100067571941522) (lf 8486367059599694495788) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869909) (lf 9371981937213971415130) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 8559955857719852957704) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233365) (lf 94561490010136) (lf 972878686393663536) (lf 48930482233365)) (node (lf 140200686117047) (lf 119852807929908) (lf 140200686117047) (lf 140200686117047)) (node (lf 108203214782563847118798886) (lf 1130512367516958732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 7231916385199915925512) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1026920777310273590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007735) (lf 1103478676735262756) (lf 1007735) (lf 1007735)) (node (lf 3473779) (lf 6272568606372032331796) (lf 3473779) (lf 3473779)))) (node (node (node (lf 2483101701) (lf 94561892663303) (lf 972878684648833046) (lf 2483101701)) (node (lf 97318390243469) (lf 17046683734) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 136347495694408) (lf 1777753) (lf 1777753)) (node (lf 1810621) (lf 1103500669249847366) (lf 1810621) (lf 1810621))) (node (node (lf 2214731789) (lf 9060483158) (lf 909828290805055524) (lf 2214731789)) (node (lf 105015777091751) (lf 1035922479141011500) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612319) (lf 1117018059967381604) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293467) (lf 8781325793804024987656) (lf 3293467) (lf 3293467))) (node (node (lf 981871590588432522) (lf 100062672109592) (lf 999903583229689918) (lf 981871590588432522)) (node (lf 106115691421881) (lf 125351439925300) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 1130534358286712852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 8191210127429340741640) (lf 3342667) (lf 3342667))) (node (node (lf 1026915284114751620) (lf 704564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 1116998268757737530) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023651) (lf 1130500274633703462) (lf 2023651) (lf 2023651)) (node (lf 3441021) (lf 6493992585651732906004) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221798021) (lf 9060401204) (lf 8560081968405024210970) (lf 13221798021)) (node (lf 4228243495) (lf 15435907174) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 1026937270387376212) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 1130534362850115672) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 125353386082400) (lf 7969786164642314584102) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1144008871808679980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778806307) (lf 1130488177992351752) (lf 6778806307) (lf 6778806307)) (node (lf 3326251) (lf 7305631303900850290696) (lf 3326251) (lf 3326251))) (node (node (lf 10671579287) (lf 126450682888216) (lf 1044953873154637912) (lf 10671579287)) (node (lf 4765294659) (lf 864791188845625398) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093924) (lf 1130534358420930582) (lf 136355080093924) (lf 136355080093924)) (node (lf 3318163) (lf 8560262102494514708488) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981531652230) (lf 126456051843126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663117) (lf 119853210615866) (lf 1663117) (lf 1663117)) (node (lf 2007253) (lf 1130500274902138922) (lf 2007253) (lf 2007253)) (node (lf 100064618266648) (lf 7969759133148945661972) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 9195012228) (lf 1144014369366392843) (lf 7969741125347505913888) (lf 9195012228)) (node (lf 4362477615) (lf 8043600165833586163756) (lf 4362477615) (lf 4362477615)) (node (lf 52232909905947) (lf 125351439925334) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 7969624018563054534664) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546404981246148614) (lf 139646433312779) (lf 8191246172719034187814) (lf 84023517546404981246148614)) (node (lf 12953559213) (lf 1026926274868150324) (lf 12953559213) (lf 12953559213)) (node (lf 128108474425541) (lf 1103500665089097736) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 7010510420318724866056) (lf 3359035) (lf 3359035))) (node (node (lf 12886220958) (lf 1144034160575987736) (lf 8560289168072744091736) (lf 12886220958)) (node (lf 11953868501719538221060) (lf 8412670160794827784246) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61030076833871) (lf 1130494776672829472) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457383) (lf 8560036924712169029644) (lf 3457383) (lf 3457383))) (node (node (lf 58827831877675) (lf 116561118134336) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1116998268757803072) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 1103490772168654896) (lf 17114783927) (lf 17114783927)) (node (lf 425995) (lf 8560262109091584475156) (lf 425995) (lf 425995)))))) (node (node (node (node (node (lf 155653) (lf 1138746) (lf 7231817313704694988822) (lf 155653)) (node (lf 90068884532267570048622602) (lf 126456722931776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 981890278997311552) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 1103509463866605616) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1138699) (lf 125351036928011) (lf 882806692772347936) (lf 1138699)) (node (lf 11879702701) (lf 864785690750566444) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357895706) (lf 1144040757645852758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 5903624711100845686792) (lf 3195149) (lf 3195149))) (node (node (lf 86871553228934) (lf 475160) (lf 828759099868315690) (lf 86871553228934)) (node (lf 35738356211759) (lf 116553870278708) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099005867797004452) (lf 1130534357481406472) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244351) (lf 8191102041038283653128) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 139646433230872) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1026920777310191670) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503584176538181550126) (lf 1130511269347491872) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3457387) (lf 7305703363693911605260) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 15301640203) (lf 828753600967917590) (lf 1335431)) (node (lf 11068262641749675245580) (lf 125358553464916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9002984002601856041108) (lf 1144030862041055304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007675) (lf 1130531062570352702) (lf 1007675) (lf 1007675))) (node (node (lf 253969) (lf 9060401224) (lf 8560036937906308562980) (lf 253969)) (node (lf 1499191) (lf 981879282807144492) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 125351439925344) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 6124994647185017716744) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1026915279751708696) (lf 7305793455477668479024) (lf 1269787)) (node (lf 864796144030826654) (lf 139646433148980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407277777063) (lf 1130531059214909452) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 855785093397463048) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 11543511084) (lf 1351717) (lf 1351717)) (node (lf 15436669062) (lf 9371972910223507357750) (lf 15436669062) (lf 15436669062)) (node (lf 1007667) (lf 1130507971080994852) (lf 1007667) (lf 1007667)) (node (lf 3408249) (lf 7969669061156398088212) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 7453367393773962166294) (lf 2483200005)) (node (lf 846773498580123788) (lf 136354072559706) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53332287348809) (lf 126450951569480) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902529118) (lf 1130534361642156102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1204243) (lf 7114244107) (lf 7969849213937586257956) (lf 1204243)) (node (lf 105015642841255) (lf 981879283881033772) (lf 105015642841255) (lf 105015642841255)) (node (lf 139652943790238) (lf 137999045009434) (lf 139652943790238) (lf 139652943790238)) (node (lf 3277089) (lf 828747002958528520) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 139646432919576) (lf 972885284000301124) (lf 6375612447)) (node (lf 106115691323553) (lf 139646433312820) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755017) (lf 1130496975025029142) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 7969876220142187741192) (lf 3359063) (lf 3359063))) (node (node (lf 3154436131) (lf 868404) (lf 3154436131) (lf 3154436131)) (node (lf 1663051) (lf 7114129466) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 1130507971215212582) (lf 2056371) (lf 2056371)) (node (lf 3383707) (lf 6272640663966070390804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 125351036878859) (lf 8560262112390119358490) (lf 581639)) (node (lf 12819243183) (lf 139654620758136) (lf 12819243183) (lf 12819243183)) (node (lf 103971162662587912732344344) (lf 1026940568519524438) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3285391) (lf 5460866824533992112136) (lf 3285391) (lf 3285391))) (node (node (lf 46732801155093) (lf 1035953267949748324) (lf 909828290939273254) (lf 46732801155093)) (node (lf 16644513974) (lf 1026920777309929524) (lf 16644513974) (lf 16644513974)) (node (lf 15504007363) (lf 1103475376321282056) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 6272631650169745866760) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 1026937269984591896) (lf 8560262132181328658494) (lf 14966841503)) (node (lf 6644392003) (lf 9371810780636921724982) (lf 6644392003) (lf 6644392003)) (node (lf 61030076604459) (lf 1130500273828397082) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 6493920523659648335884) (lf 3490145) (lf 3490145))) (node (node (lf 3288653833) (lf 589882) (lf 3288653833) (lf 3288653833)) (node (lf 14832672909) (lf 125351439925306) (lf 14832672909) (lf 14832672909)) (node (lf 8121147447) (lf 1103490771766001706) (lf 8121147447) (lf 8121147447)) (node (lf 5771558923) (lf 7969786154746709934100) (lf 5771558923) (lf 5771558923))))) (node (node (node (node (lf 155659) (lf 589835) (lf 7010483406417541988374) (lf 155659)) (node (lf 783720904639398026) (lf 14227767368) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972254741) (lf 1026926275271098432) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456441) (lf 138001998348358) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 614411) (lf 7114014731) (lf 1044936279357980704) (lf 614411)) (node (lf 1466419) (lf 94565114003500) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1026940568519573594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 6493920521460625080328) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768341) (lf 14630469656) (lf 972878685991010346) (lf 18143619768341)) (node (lf 69823216705567) (lf 125351037042740) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273482311) (lf 1130493675819008012) (lf 57731273482311) (lf 57731273482311)) (node (lf 3408193) (lf 828755799051681800) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 126450951569432) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1144014369366655030) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718383) (lf 1130525562998865952) (lf 17114718383) (lf 17114718383)) (node (lf 3285391) (lf 1044936278015803404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 868363) (lf 8560036930209727168534) (lf 1597579)) (node (lf 97318390292645) (lf 139652204838996) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 126450683002952) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007709) (lf 1130514570298343492) (lf 1007709) (lf 1007709))) (node (node (lf 1302667) (lf 9060565064) (lf 828759099465662500) (lf 1302667)) (node (lf 65425170161703) (lf 1116987273641525292) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701903) (lf 1117019159478976608) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 7010438362724686807048) (lf 3326231) (lf 3326231))) (node (node (lf 10404368998033136959498) (lf 3892740120) (lf 8191246178216592326704) (lf 10404368998033136959498)) (node (lf 1144019320927797406) (lf 119853881704500) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805726941351) (lf 1130491477332590612) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408201) (lf 972878683709308936) (lf 3408201) (lf 3408201))) (node (node (lf 3557072901) (lf 136350985551916) (lf 3557072901) (lf 3557072901)) (node (lf 40136939708425) (lf 1144014369366818870) (lf 40136939708425) (lf 40136939708425)) (node (lf 111830139851395718072385586) (lf 1130514568150859812) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3506553) (lf 6493974571253223391252) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074084997) (lf 3892740107) (lf 8560289131788860375062) (lf 11074084997)) (node (lf 3288719403) (lf 868448) (lf 3288719403) (lf 3288719403)) (node (lf 48934106505241) (lf 1144050653250650184) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310257855) (lf 1130534361910591562) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5570224147) (lf 1035947770123173978) (lf 8560262117887677497380) (lf 5570224147)) (node (lf 135802505322663) (lf 8486529189186280128556) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457348696) (lf 138002266234954) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408169) (lf 8191047997842755108872) (lf 3408169) (lf 3408169))) (node (node (lf 4228112407) (lf 105559559241752) (lf 909835988728627270) (lf 4228112407)) (node (lf 106115288670369) (lf 981884780365168694) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032805) (lf 1103489670912180246) (lf 8121032805) (lf 8121032805)) (node (lf 3178841) (lf 7969885227341442498568) (lf 3178841) (lf 3178841))) (node (node (lf 30239724199971) (lf 105565330604086) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175328513094792527882) (lf 981901273039798330) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056518695862450) (lf 1130514568285077542) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3539327) (lf 7305658332095684329492) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1630343) (lf 139647305891892) (lf 7231862355198526914592) (lf 1630343)) (node (lf 16040452267) (lf 954857684640104492) (lf 16040452267) (lf 16040452267)) (node (lf 16644776148) (lf 1144034160575987798) (lf 16644776148) (lf 16644776148)) (node (lf 3416479) (lf 6051162634893771505672) (lf 3416479) (lf 3416479))) (node (node (lf 116558232961156) (lf 126453166194790) (lf 1071957877524906022) (lf 116558232961156)) (node (lf 34638576115739) (lf 119852807700532) (lf 34638576115739) (lf 34638576115739)) (node (lf 55531981545509) (lf 134702523547656) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473717) (lf 7231862342004387381256) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293663) (lf 6443155480) (lf 8781623064364780814404) (lf 53330676293663)) (node (lf 15235326147) (lf 100062001168438) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176132714901618730) (lf 1130512368456482842) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391845) (lf 828752500785184780) (lf 3391845) (lf 3391845))) (node (node (lf 7046832165) (lf 786490) (lf 7046832165) (lf 7046832165)) (node (lf 7449731147) (lf 136347495776314) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 1103509463463952426) (lf 7986798679) (lf 7986798679)) (node (lf 126452897726488) (lf 7305793440084505690132) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 77978150488493595035746308) (lf 704523) (lf 8560009908611962896406) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 15301640264) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 1144019866924957760) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1121531563521933496) (lf 134705745166440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1663115) (lf 105562176553024) (lf 8560181050895361425440) (lf 1663115)) (node (lf 3959873587) (lf 864785692227010604) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 9371972930014716657754) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 7453151213295266594824) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233367) (lf 868376) (lf 882806693846089776) (lf 48930482233367)) (node (lf 96114251522628260181950494) (lf 981901273039798324) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 65428391780423) (lf 138001058463756) (lf 65428391780423) (lf 65428391780423)) (node (lf 3547567) (lf 8191120055436793167880) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 11543150636) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 981884781439172662) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958065) (lf 1130494776941264932) (lf 1958065) (lf 1958065)) (node (lf 3359091) (lf 5682272796012252938260) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 16644137080) (lf 8191147084731138834454) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 15435874390) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426780905495) (lf 119853881704520) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056381) (lf 1130531062973005892) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 1035944471588290644) (lf 855785095276511268) (lf 1433759)) (node (lf 11437512780695877238806) (lf 9371900847131911159852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 1035953265735155812) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195163) (lf 7969669054559328321544) (lf 3195163) (lf 3195163))) (node (node (lf 86871821664394) (lf 7113965592) (lf 891817192172601406) (lf 86871821664394)) (node (lf 175926223028256) (lf 136347495694388) (lf 175926223028256) (lf 175926223028256)) (node (lf 8781695141208057757862) (lf 1130507970007253012) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244363) (lf 7305766411889671651336) (lf 3244363) (lf 3244363))) (node (node (lf 125905692565637) (lf 12885426228) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 981890277923356730) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007251) (lf 1103512761596231716) (lf 2007251) (lf 2007251)) (node (lf 3375485) (lf 7969714097152671875092) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221601413) (lf 9328721972) (lf 828752501724708890) (lf 13221601413)) (node (lf 3154468903) (lf 15301689444) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 1035944469373648980) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555360443547838) (lf 1103509466550960216) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14161191059) (lf 1144034160575987719) (lf 828759099599880230) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9150620983040286703660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 1130484879457419272) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 828750301493461000) (lf 3244331) (lf 3244331))) (node (node (lf 10805829783) (lf 5771952152) (lf 1071965575314260038) (lf 10805829783)) (node (lf 869299194036617376) (lf 100062672142390) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904835916005) (lf 1130522263792844822) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539291) (lf 7969903241739952013320) (lf 3539291) (lf 3539291))) (node (node (lf 819750800901554310) (lf 119858981978166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119860392116362) (lf 7114244154) (lf 119860392116362) (lf 119860392116362)) (node (lf 958517) (lf 1130531060959739942) (lf 958517) (lf 958517)) (node (lf 196619) (lf 8560036929110215540756) (lf 196619) (lf 196619)))) (node (node (node (lf 4899086345) (lf 1035927978913873974) (lf 6494001599448057430048) (lf 4899086345)) (node (lf 8781505959783715651750) (lf 1116987273641361452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52233044189211) (lf 136347495694422) (lf 52233044189211) (lf 52233044189211)) (node (lf 3547567) (lf 828739306377019400) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 1144040757645852683) (lf 8560172046994641551398) (lf 47832447000599)) (node (lf 11585104751532957909018) (lf 136347495383092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678058756990325784612) (lf 1130511267736879112) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408183) (lf 6272640657369000624136) (lf 3408183) (lf 3408183))) (node (node (lf 10625612834976808763408) (lf 139646433148952) (lf 8560262136579375169606) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 1116992771199664182) (lf 15235375299) (lf 15235375299)) (node (lf 1639370194860933164) (lf 1130531060154433562) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3359079) (lf 8560027917512914272268) (lf 3359079) (lf 3359079))) (node (node (lf 1333122666856742920) (lf 16643981370) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1728595) (lf 105558888218688) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1130507971886301232) (lf 16712130791) (lf 16712130791)) (node (lf 139647037456408) (lf 8560199058696801173524) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 1335429) (lf 14630871130) (lf 7231862349700968775702) (lf 1335429)) (node (lf 59926403964965) (lf 17046683720) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510599237781) (lf 1026937269984591944) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056315) (lf 1130512370872401982) (lf 2056315) (lf 2056315))) (node (node (lf 9887652990688889487364) (lf 1035933476472012864) (lf 6494001601647080685604) (lf 9887652990688889487364)) (node (lf 1387172460461703204) (lf 864785693569187884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321749) (lf 1117012562409242714) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 8781316786604770230280) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 819749693805658136) (lf 999900284157935664) (lf 48929945329673)) (node (lf 140200686117039) (lf 6443155508) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214755541699262988326) (lf 1130514566540247052) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260741) (lf 7305703361494888349704) (lf 3260741) (lf 3260741))) (node (node (lf 15235080355) (lf 11543314476) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1035927976699232310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 1130500274499485732) (lf 974947) (lf 974947)) (node (lf 3506547) (lf 828744804740546580) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630585349) (lf 94563771711499) (lf 999900282413105174) (lf 4630585349)) (node (lf 103915728511117) (lf 14630518874) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348821) (lf 139646433230920) (lf 53332287348821) (lf 53332287348821)) (node (lf 137455329837244) (lf 1130525565549002822) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 3288473613) (lf 9328918614) (lf 972878685588357156) (lf 3288473613)) (node (lf 105015777091735) (lf 1116987273641639980) (lf 105015777091735) (lf 105015777091735)) (node (lf 17047478490) (lf 1144039658134257764) (lf 17047478490) (lf 17047478490)) (node (lf 3326235) (lf 6051225685288554807304) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 4832313368) (lf 1044939579503476798) (lf 1302559)) (node (lf 106115691421873) (lf 1117018059967332404) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908841) (lf 1130488178931875862) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 8560145008904202862600) (lf 3375445) (lf 3375445))) (node (node (lf 125355399856260) (lf 14630469684) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098123534404) (lf 1144019866924613690) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2023635) (lf 101166210785318) (lf 2023635) (lf 2023635)) (node (lf 3473789) (lf 828752501322055700) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1105927) (lf 5771788299) (lf 882806692369694746) (lf 1105927)) (node (lf 7449468967) (lf 136354877866086) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 9150611997831264501844) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 1130531064717836382) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 126452897726560) (lf 8560081975002093977638) (lf 12013756563)) (node (lf 136902151184567) (lf 9372062976718496792620) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 1130491476527284232) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 7969714090555602108424) (lf 3391789) (lf 3391789))) (node (node (lf 12819095707) (lf 136347495497752) (lf 1044957171689521246) (lf 12819095707)) (node (lf 5033730115) (lf 8043645207327418089526) (lf 5033730115) (lf 5033730115)) (node (lf 61030211084363) (lf 1130491477735243802) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342687) (lf 8781623031379431981064) (lf 3342687) (lf 3342687))) (node (node (lf 8486322024707295297670) (lf 12214681654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 1035947767908483130) (lf 13624713357) (lf 13624713357)) (node (lf 2023543) (lf 138001058709546) (lf 2023543) (lf 2023543)) (node (lf 105562176487448) (lf 8560054943508725055508) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 9195012228) (lf 9328721978) (lf 8191102054232423186464) (lf 9195012228)) (node (lf 4362477613) (lf 8412535047308448284716) (lf 4362477613) (lf 4362477613)) (node (lf 52232909840411) (lf 1117018059967332438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 8190984947447971807240) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279848181766) (lf 1144050654123114616) (lf 8560181054193896308774) (lf 84023517546408279848181766)) (node (lf 12886450348) (lf 1035933474257109044) (lf 12886450348) (lf 12886450348)) (node (lf 128108474425509) (lf 1130522262853320712) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 7231871349203642138632) (lf 3391803) (lf 3391803))) (node (node (lf 1319070) (lf 125351037239320) (lf 8781695132953935151192) (lf 1319070)) (node (lf 11953940559313576148996) (lf 8486457137089800208438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826438324303) (lf 1130496975696117792) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539303) (lf 828755799320117260) (lf 3539303) (lf 3539303))) (node (node (lf 32438747488291) (lf 12885606464) (lf 32438747488291) (lf 32438747488291)) (node (lf 14698586323) (lf 1144019866924679232) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 1130512369932877872) (lf 16577781943) (lf 16577781943)) (node (lf 1138740) (lf 8560289130689348747284) (lf 1138740) (lf 1138740)))))) (node (node (node (node (node (lf 286725) (lf 12886007872) (lf 8191048005539336503318) (lf 286725)) (node (lf 90068884532267569981440010) (lf 12885770304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981901281160872082) (lf 9371927879724791709760) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1693419988264583256) (lf 1130531061630828592) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 106507) (lf 125353654517818) (lf 891813892027105312) (lf 106507)) (node (lf 12953460911) (lf 94562832302124) (lf 12953460911) (lf 12953460911)) (node (lf 122610379350171) (lf 136347495776342) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 6051198663690790535176) (lf 3244301) (lf 3244301))) (node (node (lf 100065692762246) (lf 589848) (lf 7305703380186586021930) (lf 100065692762246)) (node (lf 69823350956087) (lf 5771952180) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099004218327990436) (lf 1130485979237498892) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277119) (lf 8560036922513145774088) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 1035953265466703896) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 1035927976699150390) (lf 15369674949) (lf 15369674949)) (node (lf 110621361574202983892762670) (lf 1130512368859136032) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539307) (lf 7969786150348663422988) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597575) (lf 15301959780) (lf 7231871356900223533078) (lf 1597575)) (node (lf 11068532859376786292772) (lf 126458065109076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002017000365523092) (lf 119852807929928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 1130534361105285182) (lf 2089211) (lf 2089211))) (node (node (lf 385041) (lf 9060483144) (lf 828755800930730020) (lf 385041)) (node (lf 34638307680295) (lf 94564443029548) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690034775) (lf 1117018059967332448) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 6272568599774962565128) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 1035922479140667416) (lf 7969876242132420296752) (lf 50031738740763)) (node (lf 1144019871287656622) (lf 119853210615860) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 135805324288199) (lf 1130534357749841932) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260743) (lf 882806691161735176) (lf 3260743) (lf 3260743))) (node (node (lf 3557072931) (lf 125355869110316) (lf 3557072931) (lf 3557072931)) (node (lf 126457193447558) (lf 1035927976967716918) (lf 126457193447558) (lf 126457193447558)) (node (lf 811091) (lf 1103489671851704356) (lf 811091) (lf 811091)) (node (lf 3424633) (lf 8559964871516177481748) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630683653) (lf 1144008872412823596) (lf 8560172038198548529174) (lf 4630683653)) (node (lf 846771849111306380) (lf 139652607492186) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526963769431) (lf 1117019159478976584) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 1103500669518282826) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 136348502523990) (lf 7969885242734605287460) (lf 1543675923)) (node (lf 105015642841239) (lf 1026915279752134700) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690051161) (lf 137999850315814) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227943) (lf 7010456377123196321800) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 105557948629016) (lf 999906881764573252) (lf 2080595991)) (node (lf 106115557171377) (lf 864791188308705334) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032807) (lf 1130500273559961622) (lf 8121032807) (lf 8121032807)) (node (lf 3408215) (lf 8191237149027105013768) (lf 3408215) (lf 3408215))) (node (node (lf 3691307043) (lf 16643981364) (lf 3691307043) (lf 3691307043)) (node (lf 58829979639883) (lf 136347495497786) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 1130511269750145062) (lf 1859795) (lf 1859795)) (node (lf 3408255) (lf 6494001592850987663380) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122439) (lf 126452897726516) (lf 6125057710773940551712) (lf 1122439)) (node (lf 16040468655) (lf 819749693805723692) (lf 16040468655) (lf 16040468655)) (node (lf 16644776148) (lf 1035947767908483158) (lf 16644776148) (lf 16644776148)) (node (lf 3293443) (lf 5534653800828964536328) (lf 3293443) (lf 3293443))) (node (node (lf 10182981044251920580612) (lf 1117018061242564708) (lf 972878685722574886) (lf 10182981044251920580612)) (node (lf 136352328261814) (lf 100062672109620) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 1130496974085505032) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 6493992579054663139336) (lf 3375413) (lf 3375413))) (node (node (lf 8191210140627843104918) (lf 116555346771992) (lf 7969885260326791331908) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 954863182198407222) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261609034) (lf 138001058578458) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 7046832167) (lf 14227767354) (lf 7046832167) (lf 7046832167)) (node (lf 120959836651660) (lf 126450951569466) (lf 120959836651660) (lf 120959836651660)) (node (lf 8523800679) (lf 1130512369530224682) (lf 8523800679) (lf 8523800679)) (node (lf 119855827861528) (lf 8560081965106489327636) (lf 119855827861528) (lf 119855827861528))))) (node (node (node (node (lf 286739) (lf 1138760) (lf 7231844335302459260950) (lf 286739)) (node (lf 95669055742090) (lf 704584) (lf 95669055742090) (lf 95669055742090)) (node (lf 102762974726248130400632900) (lf 9371972915721065496640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775325369) (lf 138002266783818) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155211) (lf 136348770959418) (lf 7305793446681575456800) (lf 1155211)) (node (lf 3691421747) (lf 1116987273641410604) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675162) (lf 1035947767908532314) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 828743704423596040) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 786456) (lf 1044936280029069354) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 126450682888244) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 1130494775330652172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 7010528434717234380808) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 1144040757645852696) (lf 3422904355) (lf 3422904355)) (node (lf 1026937276495052932) (lf 981884780768084022) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139654017630382) (lf 1130531060557086752) (lf 139654017630382) (lf 139654017630382)) (node (lf 3309935) (lf 1071957875780075532) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335443) (lf 1138794) (lf 7231916392896497319958) (lf 1335443)) (node (lf 103915728511147) (lf 14630469718) (lf 103915728511147) (lf 103915728511147)) (node (lf 48934106488855) (lf 136347495612488) (lf 48934106488855) (lf 48934106488855)) (node (lf 893021) (lf 1103500669115629636) (lf 893021) (lf 893021))) (node (node (lf 1433739) (lf 136348770959432) (lf 7305703376888051138596) (lf 1433739)) (node (lf 65425170161687) (lf 1144008871808401452) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909938767) (lf 1144040757645852768) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408153) (lf 7231799291609604079624) (lf 3408153) (lf 3408153))) (node (node (lf 10404369013426501148682) (lf 4832264216) (lf 8560181059691454447664) (lf 10404369013426501148682)) (node (lf 1581121) (lf 1117012562409111604) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 1130493676355878932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 999900281473581064) (lf 3457353) (lf 3457353))) (node (node (lf 6778429477) (lf 139649520484396) (lf 6778429477) (lf 6778429477)) (node (lf 57730333745223) (lf 9372062982216054931510) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023669) (lf 1130525563267301412) (lf 2023669) (lf 2023669)) (node (lf 3539321) (lf 828750302298767380) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221568645) (lf 105562444922932) (lf 6125039693076896153626) (lf 13221568645)) (node (lf 3288719399) (lf 16643981408) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882073) (lf 116554675699796) (lf 66526426882073) (lf 66526426882073)) (node (lf 140203773386943) (lf 999917872384557144) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10134659219) (lf 1035947770391609434) (lf 8781623046772594769956) (lf 10134659219)) (node (lf 135802505322647) (lf 1026915280154820652) (lf 135802505322647) (lf 135802505322647)) (node (lf 12986944728738600517664) (lf 138003608412254) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 6051252706886319079432) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 1026926274868150296) (lf 972886383511928902) (lf 6375596055)) (node (lf 869299194305118384) (lf 100062001053750) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258185) (lf 1130511268676403222) (lf 7047258185) (lf 7047258185)) (node (lf 3391835) (lf 8191246156226359771144) (lf 3391835) (lf 3391835))) (node (node (lf 88859811120685952352403462) (lf 12214403126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328519692063694858) (lf 116554675683386) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 991349) (lf 1103500667102363686) (lf 991349) (lf 991349)) (node (lf 9059893259) (lf 7453232284685629177876) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1122313) (lf 100064618414134) (lf 7305649331493499338784) (lf 1122313)) (node (lf 12819226791) (lf 94563771777068) (lf 12819226791) (lf 12819226791)) (node (lf 2031833) (lf 125351037239382) (lf 2031833) (lf 2031833)) (node (lf 3449251) (lf 6124949611188743929864) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 1117019160485757030) (lf 8560145025396877279270) (lf 116558232961156)) (node (lf 34638576050203) (lf 6442926132) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 138001058430984) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 7305649318299359805448) (lf 3506485) (lf 3506485))) (node (node (lf 35736342700049) (lf 125351037157400) (lf 8560289157077627813956) (lf 35736342700049)) (node (lf 13624729795) (lf 1026920777310076982) (lf 13624729795) (lf 13624729795)) (node (lf 7315742821) (lf 1130514567479771162) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 7305649320498383061004) (lf 3424613) (lf 3424613))) (node (node (lf 7046733833) (lf 15301640250) (lf 7046733833) (lf 7046733833)) (node (lf 6375989319) (lf 139646433312826) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 1130531061228175402) (lf 7986798647) (lf 7986798647)) (node (lf 126453166161944) (lf 8560172037099036901396) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 1106053) (lf 1138774) (lf 6125057705276382412822) (lf 1106053)) (node (lf 26941055131685) (lf 15435874376) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 9372062987713613070400) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 138004280049768) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155085) (lf 105562176667712) (lf 8191327234213792120864) (lf 1155085)) (node (lf 12282388643) (lf 8043645201829859950636) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 1035947768177016922) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 7969660047360073564168) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346057) (lf 16643981336) (lf 891813893100847152) (lf 48929945346057)) (node (lf 106115691372719) (lf 116554675683380) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 1130507969470382092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 828759097586614280) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 100067101294636) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 9150566945342316298294) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908913) (lf 1103475378200330276) (lf 1908913) (lf 1908913)) (node (lf 3391859) (lf 5903633724897170210836) (lf 3391859) (lf 3391859)))) (node (node (node (lf 872488965) (lf 17046683659) (lf 8560081966206000955414) (lf 872488965)) (node (lf 103915460059277) (lf 868438) (lf 103915460059277) (lf 103915460059277)) (node (lf 103367511432038939215151174) (lf 1144034160575987784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007261) (lf 1130534361507938372) (lf 2007261) (lf 2007261))) (node (node (lf 95668115947654) (lf 119855827861590) (lf 882806693040783396) (lf 95668115947654)) (node (lf 101717107957927) (lf 981879282807259180) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658228184424664121374) (lf 9150621013826612281444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 8191029983444245594120) (lf 3244315) (lf 3244315))) (node (node (lf 119857371897994) (lf 136347495333912) (lf 909831590682116158) (lf 119857371897994)) (node (lf 1441187619047604256) (lf 139646433230900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 1103489670777962516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260747) (lf 7453340364479616499720) (lf 3260747) (lf 3260747))) (node (node (lf 94569074278532) (lf 589876) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 1035933474257109050) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007219) (lf 1130534359360454692) (lf 2007219) (lf 2007219)) (node (lf 3391869) (lf 8560009907512451268628) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074183301) (lf 116557292929076) (lf 8560027925209495666714) (lf 11074183301)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 1117009263874277460) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555359906676926) (lf 1044953869060997208) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10403111059) (lf 1144034161180262490) (lf 7010555472807673069606) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 9371981911925203976236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 1103464381204840456) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 7010483398720960593928) (lf 3260715) (lf 3260715))) (node (node (lf 12819112095) (lf 6443040792) (lf 1044946176573243466) (lf 12819112095)) (node (lf 869298094524989600) (lf 1116992771199549494) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16712016103) (lf 1130525562327777302) (lf 16712016103) (lf 16712016103)) (node (lf 3211615) (lf 8191264170624869285896) (lf 3211615) (lf 3211615))) (node (node (lf 1035923583015338118) (lf 12214599734) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663173) (lf 136347495612474) (lf 1663173) (lf 1663173)) (node (lf 2040053) (lf 1103512761730449446) (lf 2040053) (lf 2040053)) (node (lf 1138712) (lf 8781397857995132813332) (lf 1138712) (lf 1138712)))) (node (node (node (lf 4899151881) (lf 1035927979182309430) (lf 828753601639006240) (lf 4899151881)) (node (lf 1450033) (lf 1144008871808237612) (lf 1450033) (lf 1450033)) (node (lf 51133398212635) (lf 139646433230934) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 7010393326728413020168) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 1144040758518464614) (lf 7453376409769309945894) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 105557948629044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076771388835266596) (lf 1130512367248523272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 6494001586253917896712) (lf 3424567) (lf 3424567))) (node (node (lf 10625756950164884619280) (lf 119853210615832) (lf 8560289158177139441734) (lf 10625756950164884619280)) (node (lf 1613893) (lf 1144014369366540342) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1130534358689366042) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 6494001588452941152268) (lf 3408231) (lf 3408231))) (node (node (lf 1333122667527831560) (lf 17046683706) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5839167571) (lf 105559559307328) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 1103489672657010736) (lf 16712130743) (lf 16712130743)) (node (lf 11543085067) (lf 8781559987581718446100) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1597573) (lf 1106016) (lf 7969732112650693017622) (lf 1597573)) (node (lf 26941055082509) (lf 14227783764) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 1035944469373550664) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 1130514569895690302) (lf 1040507) (lf 1040507))) (node (node (lf 1206988890464952330) (lf 1035933476740448320) (lf 828753601907441700) (lf 1206988890464952330)) (node (lf 1387172460461703188) (lf 9150449846254446313516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853205) (lf 1144034160576118874) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 5682272789415183171592) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233353) (lf 94561892663320) (lf 1044936280431722544) (lf 48930482233353)) (node (lf 140200686117023) (lf 125351037157428) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563297027211302) (lf 1103500665357533196) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 7969786148149640167432) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1116992771199860790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 134702523777060) (lf 974931) (lf 974931)) (node (lf 3539315) (lf 7010438369321756573716) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1409392645) (lf 94567060553772) (lf 1044936278686892054) (lf 1409392645)) (node (lf 103915460010125) (lf 125358956118106) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106603593) (lf 1035953265466703944) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089087) (lf 1103509465343000646) (lf 2089087) (lf 2089087))) (node (node (lf 2214731785) (lf 125353386082390) (lf 999900283352629284) (lf 2214731785)) (node (lf 101717107859607) (lf 1144008871808516140) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967062686) (lf 9372063008604333998182) (lf 14967062686) (lf 14967062686)) (node (lf 3178785) (lf 6125012661583527231496) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 119852807700504) (lf 1071961177267748926) (lf 2214846491)) (node (lf 106115691421857) (lf 1144039658134208564) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500755045) (lf 1130491477466808342) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 8781505937789120135176) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284114751620) (lf 786484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527523827993837576) (lf 116553870278714) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2023603) (lf 134702523793446) (lf 2023603) (lf 2023603)) (node (lf 3506557) (lf 7969732111551181389844) (lf 3506557) (lf 3506557)))) (node (node (node (lf 73735) (lf 9328836660) (lf 891813891624452122) (lf 73735)) (node (lf 7449600047) (lf 139653412798566) (lf 7449600047) (lf 7449600047)) (node (lf 53332287234073) (lf 9150621005030519259220) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 1130534363252768862) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 136348770959456) (lf 855785095410728998) (lf 14161240211)) (node (lf 12886417590) (lf 100060390408244) (lf 12886417590) (lf 12886417590)) (node (lf 15504023779) (lf 1103472077786349576) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 8191075019440519381000) (lf 3440941) (lf 3440941))) (node (node (lf 14966579355) (lf 139646433034264) (lf 1071984267011932264) (lf 14966579355)) (node (lf 5033746499) (lf 8486367065097252634678) (lf 5033746499) (lf 5033746499)) (node (lf 61030211084331) (lf 1130493676758532122) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375457) (lf 8560289124092278980616) (lf 3375457) (lf 3375457))) (node (node (lf 3288653861) (lf 136351656640566) (lf 3288653861) (lf 3288653861)) (node (lf 1810629) (lf 119853881704506) (lf 1810629) (lf 1810629)) (node (lf 8523817079) (lf 1130507971483648042) (lf 8523817079) (lf 8523817079)) (node (lf 9060286488) (lf 7231916391796985692180) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 9195012228) (lf 116557561364538) (lf 8560036935707285307424) (lf 9195012228)) (node (lf 3288702993) (lf 8486322023603420708908) (lf 3288702993) (lf 3288702993)) (node (lf 50033349713947) (lf 1144039658134208598) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 8559919828922833928200) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 11543085080) (lf 8781559997477323096102) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 105560230330420) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1130525561388253192) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 7305658325498614562824) (lf 3440955) (lf 3440955))) (node (node (lf 12886220958) (lf 126450683084824) (lf 12886220958) (lf 12886220958)) (node (lf 97926681115941660810297348) (lf 954863183674900534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438324271) (lf 1130500274231050272) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359083) (lf 7305676342096147333132) (lf 3359083) (lf 3359083))) (node (node (lf 58827831894059) (lf 119859653066816) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 954868679890862144) (lf 14295916739) (lf 14295916739)) (node (lf 1144050661371723958) (lf 1130514568956166192) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 12214255627) (lf 8781695095570539806740) (lf 12214255627) (lf 12214255627)))))) (node (node (node (node (node (lf 155655) (lf 12885426187) (lf 6051252714582900473878) (lf 155655)) (node (lf 96218878664867) (lf 136352327729216) (lf 96218878664867) (lf 96218878664867)) (node (lf 1744981) (lf 1026926274868412480) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 1130534360165761072) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 221195) (lf 126452897726522) (lf 972878685319921696) (lf 221195)) (node (lf 12953460909) (lf 954857684640153644) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 139646433312854) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 6124985639985762959368) (lf 3260685) (lf 3260685))) (node (node (lf 100066162565254) (lf 14227767320) (lf 7969786166841337839658) (lf 100066162565254)) (node (lf 69823216705591) (lf 119852807815220) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099005867796758692) (lf 1130488178260787212) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3350935) (lf 8781397851398063046664) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 125351439925272) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 100062672371766) (lf 14295801989) (lf 14295801989)) (node (lf 17114718439) (lf 1130514567882424352) (lf 17114718439) (lf 17114718439)) (node (lf 3342701) (lf 8560081960708442816524) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1204363) (lf 15435874315) (lf 7969741119849947774998) (lf 1204363)) (node (lf 11068532857727317475340) (lf 14227947604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834291348) (lf 6443155528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 1103490773510832196) (lf 2056411) (lf 2056411))) (node (node (lf 253963) (lf 9328918600) (lf 7305676355290286866468) (lf 253963)) (node (lf 34638307680279) (lf 1026915279751938092) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825498701915) (lf 1144039658134208608) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 6493929528659879837704) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 94565113888792) (lf 8560172052492199690288) (lf 50031738707987)) (node (lf 1144019871287656606) (lf 1026940568519524404) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 128108608413863) (lf 1130485979774369812) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 891813890416492552) (lf 3293511) (lf 3293511))) (node (node (lf 3557138469) (lf 126455380754476) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 9371981917422762115126) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 1103490771363348516) (lf 811059) (lf 811059)) (node (lf 3449251) (lf 6493947549655459119124) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 1144008871808172043) (lf 8191327228716233981974) (lf 9463472261)) (node (lf 846773498580074636) (lf 15301640288) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287348761) (lf 1144040757645852744) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902398014) (lf 1130525565817438282) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812111379) (lf 136348770959446) (lf 8560181053094384680996) (lf 1812111379)) (node (lf 100617327796375) (lf 1035922479141093420) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690051105) (lf 138000118751274) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 7305604282303086018568) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 954868679756480536) (lf 1044942878038360132) (lf 4228112411)) (node (lf 106115557171361) (lf 100060390441014) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274569) (lf 138001058545686) (lf 7047274569) (lf 7047274569)) (node (lf 3424599) (lf 8560172030501967134728) (lf 3424599) (lf 3424599))) (node (node (lf 3691372583) (lf 17046683700) (lf 3691372583) (lf 3691372583)) (node (lf 58829979607107) (lf 139646433034298) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 1103490771497566246) (lf 1859763) (lf 1859763)) (node (lf 3441023) (lf 828753600833699860) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1237127) (lf 126453166161972) (lf 6493992592248802672672) (lf 1237127)) (node (lf 11745452199) (lf 864785690750517292) (lf 11745452199) (lf 11745452199)) (node (lf 1777876) (lf 119853881704534) (lf 1777876) (lf 1777876)) (node (lf 3318163) (lf 5682227753418909384712) (lf 3318163) (lf 3318163))) (node (node (lf 10000416900) (lf 1144039658134208523) (lf 999900283486847014) (lf 10000416900)) (node (lf 16644571321) (lf 1116992771199516724) (lf 16644571321) (lf 16644571321)) (node (lf 1035953273856082082) (lf 1103478674856214536) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391797) (lf 828752500516749320) (lf 3391797) (lf 3391797))) (node (node (lf 1318945) (lf 1117009263874179096) (lf 8560181070686570725444) (lf 1318945)) (node (lf 13624713411) (lf 100061330079798) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261609002) (lf 1130507970409906202) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539297) (lf 8559955859918876213260) (lf 3539297) (lf 3539297))) (node (node (lf 7046750217) (lf 704570) (lf 7046750217) (lf 7046750217)) (node (lf 5302214727) (lf 1117019159478976570) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 1130514568553513002) (lf 8523800663) (lf 8523800663)) (node (lf 9060483096) (lf 8781442893991406600212) (lf 9060483096) (lf 9060483096))))) (node (node (node (node (lf 548883) (lf 14227767307) (lf 7969714098252183502870) (lf 548883)) (node (lf 94569476931722) (lf 14630469704) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726248130400632852) (lf 1035933474525855808) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136904835801273) (lf 134704671424600) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269899) (lf 139647037456442) (lf 8560172043696106668064) (lf 1269899)) (node (lf 3959857203) (lf 1144008871808286764) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029609626) (lf 1117012562409160794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 7010429355525432049672) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 15301640216) (lf 8560262121186212380714) (lf 48929945346069)) (node (lf 96114251527134608856825886) (lf 136347495497780) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616103) (lf 1130496974353940492) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506497) (lf 7305676339897124077576) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 136347495776280) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8412697182392592056374) (lf 1630279) (lf 1630279)) (node (lf 1958121) (lf 1130534359092019232) (lf 1958121) (lf 1958121)) (node (lf 3342703) (lf 8560262104693537964044) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597587) (lf 16644104312) (lf 7305703369191469744150) (lf 1597587)) (node (lf 97318390292621) (lf 786518) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 139646433149000) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711434936395595868) (lf 1130525565414785092) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302663) (lf 139646433034251) (lf 7969786163542802956324) (lf 1302663)) (node (lf 11437512784544503578662) (lf 8486457131592242069548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451415) (lf 136347495776352) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490073) (lf 7305586267904576503816) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897410068490) (lf 5771788312) (lf 8191327243009885143088) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 1144034160575987764) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 1130494775867523092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162443) (lf 1044936277747367944) (lf 3162443) (lf 3162443))) (node (node (lf 55528894341157) (lf 12214255668) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 105557948629050) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056437) (lf 1103509463061299236) (lf 2056437) (lf 2056437)) (node (lf 3187075) (lf 7010483405318030360596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 9060286516) (lf 7010483408616565243930) (lf 10000375941)) (node (lf 4228259887) (lf 17046683744) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 1035944469373567060) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678942) (lf 1103503968992739416) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403094675) (lf 119856096428122) (lf 8560289139485441769508) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 9150611975841031946284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315872) (lf 138004682154094) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522857) (lf 6125039683181291503624) (lf 3522857) (lf 3522857))) (node (node (lf 6375858207) (lf 105560230330392) (lf 999907981276201030) (lf 6375858207)) (node (lf 869299194305118368) (lf 1026920777309962294) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032777) (lf 1130512368188047382) (lf 8121032777) (lf 8121032777)) (node (lf 3440987) (lf 8560181037701221892104) (lf 3440987) (lf 3440987))) (node (node (lf 127005875298467) (lf 116560447045686) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 116555346772026) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958565) (lf 1130525563401519142) (lf 958565) (lf 958565)) (node (lf 1138695) (lf 7969741118750436147220) (lf 1138695) (lf 1138695)))) (node (node (node (lf 4899020805) (lf 100064618528822) (lf 7969732118148251156512) (lf 4899020805)) (node (lf 16040452263) (lf 981879282806980652) (lf 16040452263) (lf 16040452263)) (node (lf 16644776148) (lf 126450683084886) (lf 16644776148) (lf 16644776148)) (node (lf 3482023) (lf 6272523563778688778248) (lf 3482023) (lf 3482023))) (node (node (lf 14228299908) (lf 1117019160754192486) (lf 7305793449980110340134) (lf 14228299908)) (node (lf 32439015923739) (lf 126450682773556) (lf 32439015923739) (lf 32439015923739)) (node (lf 107598678076773038304280644) (lf 1130507969201946632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 7969732104954111623176) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293657) (lf 7114244120) (lf 8781560015069509140550) (lf 53330676293657)) (node (lf 14161600707) (lf 1035927976699035702) (lf 14161600707) (lf 14161600707)) (node (lf 7315742765) (lf 1130522264061280282) (lf 7315742765) (lf 7315742765)) (node (lf 3457381) (lf 7969732107153134878732) (lf 3457381) (lf 3457381))) (node (node (lf 7046832137) (lf 15435874362) (lf 7046832137) (lf 7046832137)) (node (lf 7449731143) (lf 1144050653250650170) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 1130534359763107882) (lf 7986667575) (lf 7986667575)) (node (lf 7113736203) (lf 7969885233938512265236) (lf 7113736203) (lf 7113736203))))) (node (node (node (node (lf 1138821) (lf 14630469639) (lf 6493992586751244533782) (lf 1138821)) (node (lf 26941055131661) (lf 868424) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 116554004594760) (lf 119311307530389) (lf 119311307530389)) (node (lf 9187586568371679461560) (lf 138004682702958) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9887652990688889487364) (lf 1026926277217255488) (lf 8560262115688654241824) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 8412580083304722071596) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 9150621008329054142554) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 8191020976244990836744) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 17046683672) (lf 909828291610361904) (lf 18143619751945)) (node (lf 106115691372703) (lf 1117009263874179124) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214782563847118798918) (lf 1130511268005314572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 7010555456314998652936) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 11543199788) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 9371927874227233570870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15973810352) (lf 1130496975964553252) (lf 15973810352) (lf 15973810352)) (node (lf 3424627) (lf 6124994653782087483412) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409359877) (lf 94561490010123) (lf 882806692101259286) (lf 1409359877)) (node (lf 103915728511141) (lf 16643981398) (lf 103915728511141) (lf 103915728511141)) (node (lf 103367511432038939215151126) (lf 125351037239368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007229) (lf 1130514570432561222) (lf 2007229) (lf 2007229))) (node (node (lf 1140957193) (lf 119856096297046) (lf 891813892295540772) (lf 1140957193)) (node (lf 101717107957911) (lf 1026915279752052780) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658223678075989245982) (lf 9371981942711529554020) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 8559964864919107715080) (lf 3277083) (lf 3277083))) (node (node (lf 119857170497674) (lf 1026920777309929496) (lf 972881985465417790) (lf 119857170497674)) (node (lf 175926222913568) (lf 1035953265466703924) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266164902) (lf 972858891627593748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293515) (lf 7969849198544423469064) (lf 3293515) (lf 3293515))) (node (node (lf 125355869642914) (lf 14227767348) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259970569) (lf 105560230330426) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 1130496976098770982) (lf 2056439) (lf 2056439)) (node (lf 3416479) (lf 6125057704176870785044) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 116557561364532) (lf 828753601236353050) (lf 13221666949)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (node (lf 48933972287513) (lf 8486529211176512684116) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 1130531064315183192) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 1144034161448697946) (lf 7305703377987562766374) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1116987273641803820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 1130485978969063432) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 7231844327605877866504) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 125351037042712) (lf 999917876880851032) (lf 14966595743)) (node (lf 1597507) (lf 1144014369366425654) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 1130531059885998102) (lf 16712016101) (lf 16712016101)) (node (lf 3277151) (lf 8191327221019652587528) (lf 3277151) (lf 3277151))) (node (node (lf 1035927981061849222) (lf 125356540198966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1810635) (lf 139646433148986) (lf 1810635) (lf 1810635)) (node (lf 2007269) (lf 1130534359494672422) (lf 2007269) (lf 2007269)) (node (lf 9060122648) (lf 6494019607249497178132) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 79791760533807327459983364) (lf 1116992772475125814) (lf 7305658338692754096160) (lf 79791760533807327459983364)) (node (lf 3288719405) (lf 819749695953223724) (lf 3288719405) (lf 3288719405)) (node (lf 52232909905995) (lf 1035953265466703958) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 7305541231908302716936) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 136348770959466) (lf 7969885243834116915238) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 981890277923356724) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304034852) (lf 1130514566271811592) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522871) (lf 828753600028393480) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919787536) (lf 119853881704472) (lf 8560262138778398425162) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 954863183003811894) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324327) (lf 1130493677161185312) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424615) (lf 828753600296828940) (lf 3424615) (lf 3424615))) (node (node (lf 1400875) (lf 12885491776) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1026926274868215872) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 1130511270421233712) (lf 17114783975) (lf 17114783975)) (node (lf 11543863340) (lf 8191327227616722354196) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 1138823) (lf 786443) (lf 8560027923010472411158) (lf 1138823)) (node (lf 59926672416805) (lf 119860995244116) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834406084) (lf 116555346772040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007723) (lf 1130522266477199422) (lf 1007723) (lf 1007723))) (node (node (lf 11610988677) (lf 1116998270033264704) (lf 7305658340891777351716) (lf 11610988677)) (node (lf 11363716796102272647188) (lf 9371810775139363586092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810651) (lf 9372063002007264231514) (lf 1810651) (lf 1810651)) (node (lf 3326229) (lf 5903633718300100444168) (lf 3326229) (lf 3326229))) (node (node (lf 10330573015638421454868) (lf 94562832187416) (lf 1071957878195994672) (lf 10330573015638421454868)) (node (lf 140200551833775) (lf 7114244148) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608643271) (lf 1130525561656688652) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 8191147077034557440008) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 11543429164) (lf 15235113123) (lf 15235113123)) (node (lf 13356253318) (lf 8486529194683838267446) (lf 13356253318) (lf 13356253318)) (node (lf 974899) (lf 101166076616740) (lf 974899) (lf 974899)) (node (lf 3252619) (lf 7231799298206673846292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 94567328989228) (lf 8191210135125922136086) (lf 2483134469)) (node (lf 846773498580123812) (lf 126458467762266) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526426882133) (lf 1117018059967332424) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826975227967) (lf 1130531063107223622) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288473609) (lf 126452897726550) (lf 1044936279626416164) (lf 3288473609)) (node (lf 135802102669479) (lf 8412697176895033917484) (lf 135802102669479) (lf 135802102669479)) (node (lf 139652943790238) (lf 1144050653250650218) (lf 139652943790238) (lf 139652943790238)) (node (lf 3211553) (lf 6272586614173472079880) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 125351036928024) (lf 891820490707484740) (lf 2214846487)) (node (lf 106115691389105) (lf 126450951569460) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273498697) (lf 1130493676490096662) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 7305793433487435923464) (lf 3490133) (lf 3490133))) (node (node (lf 125355869642884) (lf 15301640244) (lf 125355869642884) (lf 125355869642884)) (node (lf 12101532535098123534344) (lf 6443040826) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2056419) (lf 101166210834470) (lf 2056419) (lf 2056419)) (node (lf 3539325) (lf 8191093040436098662420) (lf 3539325) (lf 3539325)))) (node (node (node (lf 188423) (lf 119855827861556) (lf 972878684917268506) (lf 188423)) (node (lf 11879702699) (lf 16643981418) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769369) (lf 1117009263874359380) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 1103512766159634536) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 139646433230859) (lf 882806693175001126) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 100061329932340) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 1130493675550572552) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 8560009900915381501960) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 116554004594712) (lf 8560181067388035842110) (lf 12819095703)) (node (lf 5570617411) (lf 864791191127326774) (lf 5570617411) (lf 5570617411)) (node (lf 61030076801099) (lf 1130494776270176282) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408225) (lf 8781695088973470040072) (lf 3408225) (lf 3408225))) (node (node (lf 2617548809) (lf 139650191573046) (lf 2617548809) (lf 2617548809)) (node (lf 1613965) (lf 1144034160575987770) (lf 1613965) (lf 1613965)) (node (lf 8121147495) (lf 1103489672254357546) (lf 8121147495) (lf 8121147495)) (node (lf 116557561364504) (lf 7305703368091958116372) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 9195012228) (lf 119855827861562) (lf 7305703374689027883040) (lf 9195012228)) (node (lf 4362477585) (lf 819749697295401004) (lf 4362477585) (lf 4362477585)) (node (lf 104576584825608357357961290) (lf 126450951569494) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 5534689829625983565832) (lf 3326217) (lf 3326217))) (node (node (lf 100615985488019) (lf 426008) (lf 8191327237512327004198) (lf 100615985488019)) (node (lf 35738356244535) (lf 1116998268757737524) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474179749) (lf 1103509461182251016) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 7453232278088559411208) (lf 3522875) (lf 3522875))) (node (node (lf 12886220958) (lf 7114326040) (lf 12886220958) (lf 12886220958)) (node (lf 14295802051) (lf 9150539923744552026166) (lf 14295802051) (lf 14295802051)) (node (lf 69826438291535) (lf 138001058627616) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391851) (lf 7969759128750899150860) (lf 3391851) (lf 3391851))) (node (node (lf 90067113590792198824411146) (lf 12885688384) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 954868680561950784) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 1103500667773452336) (lf 2039929) (lf 2039929)) (node (lf 12214951990) (lf 5903651740395191353366) (lf 12214951990) (lf 12214951990)))))))
set_option maxRecDepth 524288 in
private def p35188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49846f78633048a063c6eb825300c200c405c922b010a189c0b1815f07a639746ac8e4b15aa032423d9258a4cb1ec435952619a4a0c9c92f92571b1e02e49158263010a084c3138625045608446da802d006200fc91c8d75012e1a0432b86b124c20ca40b1815f07a639746ac8e4b24c7032423d812aa4c30c9c91e925f8c66090c123809104d2496a92ec24724b70644108471f8f5e1c7a92cc12b01521acc331c7b10d1d002609586b30d6e196c331868f0e6a02a400483c8a4af0554312826306860ca2193c3271c2d495635e8174a493032402f9248a4a720b40fc8802a4a318cc31283250656098c1aa521d8b8616dc033806905aa2a92193d21d064e381c19f8288a49f18940aa834106510c9e9198def064e08546da82171a4a0144926c08d0141491e02e80c12456092c044924702c6057c0ad8e5d1ab235d456a81112497032405492498d1a1a3c34886570cb6197c35e86b30d4a05d409584a501ed491e312832b057249160f18dd6a487014403c523982b6486290ec327246637bc05682631c0e085410b8db51a4a2ad602880a08d331ec434c4327a472385c19f8e07156a0c9c31281b71b6a07746eb921d24770ae41955239956a189490e8328956b2ad491c923aa43b0c9c13682631bae381c0ee81b71b692ad6313816302be056c72e8d59243a392c8e48e4308622ad2920cd8f0682385a91fc7c30f2548ee313862502c6057c0ad8e5d1ab235d423d8e4b239248ec721523d867e385a91dc431157948ce0489232a473058c72e84af133d48de02380788eff1edc3bf523585760402914c627245148ce134820c836f06dc00d81bea463189415d8341064948be313922d811e04d2915c13b0c4e04f409f8d751ab219d60479228864f0c9c5528674a453035409c52278f5e1a32912c4bf1cb948766ba86271cb311ec4d04ad9809e028256ac62707da0fa4569ce432392392a552c625015e02c41954675954a09b41318dd70cea381a556c53b0b2d19d60f186751a052a961938625064a19d46818e17067e381c0f181e91bae21166da8841831e074a3aec1e31c0d19b603f8dd703c6340a193c3271a06019433a43278cda16dc2d783271cc2184c15c81e71bad19be20e80ea864f19b4193860f1c2d19b63ae866f0c4a2b6c56b861b05fa2104681855115a6136c2f288450eee19b43e38644908b14ec72c85189083210433ac67500fd19be29d83270872189430d82fd154a19bc2f08abc8ceb16fc2d7804b009a1412337c2fd0c360c9c21c853b154a18945568ad9108a18043d087a90cea19bc3b9872d0aa22b5426d85191cb2340c2df85af07820dd403e804b0a0939660f185951c0d2a962ee8645231218023aec3270872189c312861b0b7e16bc17e85030a02487472c8aa3155a177432287c1070a19d45508aa50eba126425384ca9cb301649118e610b7e16dc1d88e431cb2467290ec5bf1cc216dc555854715a6396637b8530864f16fc2db85af1cb20c9c90e85030a021844730805915560ee4911d1991a0548761938557243a2b5a910c01d006206d290ec53b064e39643128aab15b6154456985e509b648743e3866d0eee145c1d783a71a0638d490fc04d233148763128adb0c360bf4322521b8c8a333e3e086750f671ecc3174327864e333a90cc627242b023c09c4ccf8dee39642df85b705fa35646678e610a62189c31292150856397490bc163098548562a28ab8999f333c312861b0a76462c55686251cb2112455e518b8bba462a37bc2b91c2d0c9e15d8e16864b0c9c05983248de7161c32846738ce61bda335c2f30df21bec33a866b0dca1e84379829b0c06078415751f7a3ee1be2909c1990336172a302c40f0e7e1814338c6710f5548462ee91faa3cf479c37c520f8f4648363db86e6a41717ac1ca8434a413058c26052078bea175416d8614a3cb17548f25205832a00ca901c6750e1148062f48646a3ff05bc19951fd8e121bc63e186f0a3f7187432346e98dd20ccc336870ca3f31f048fbc7c30dc947d614e91b98c5e46e437451f38b9a18128f8c49f0c7547be07982b0a3db0a340e482ae8f2f1e5c2d551eb8c4a17c432846af8ce21aba8f4c07508963aca8f3c7c30f4147962aa8610a3c719b437a82b0a3c316ac3a787a70f2d1d0e3e18742a3bf139c2e551dd8f4e1ba28edc2850169139e016802f09cd47662f7844723af03cc21b51d58c02474e26591d18f4a1e9c3b051cf8bae14028e6c5e9060a0aba8e5c5d1087a0fd420651c981260db41e951c7819a039a8e2c0e7005a06ea8e1c1610979470631291bf85f218ea8dec7250a4b1e2c353451f8a3e14942e551bb8c5e1db48dcc7a70f7106560c981950b9546de035839ea36b024c1e951b38be212ea8d8c15302f146be0698404a35b055c25e46178be6185a8d5c15302f546a62388625233646828d3c0af02f918662ea8618a34b17542f88614a34718945f651a199ee11ec67e519f82ae05ea8cec06b06ca0e828cdc157097d4666032807aa32f178c22f8604a32b1f0c3d9519384d60832104c197041146462e6860309e2463e3d1876b8f6e1daa8c6c5c90b7605640ad82d2a317180c32291898f42461e3e187c0a30b17342a7845b0c0d460e2e685e30c0946061fe83ff006545fe0cb826703b545f624b8621094a0fe423f46018b9a18021ddc3950775) (ReplayFast.packedGroup 6 0x80405486630da1197e9718d0b1a1d0e861d0865b80ca02021d0c1fd0cae078c1d083eb07de4a221d0c1fd0cae4b7c0f180c100c209449778ce5011202a434786950cb6199c398878d0cbe085c1d08cd08cbf01840fe8251011202a4348865f0d8a1a3c32d86d1031618941008563251214540e682a305020cb419243a1811209441ec8cf70ac61604284851519ea01ac1d0835707954bbe0488269041a497c11992e4a5db058c05a52e18c4e379c8e48de4a5bf195c97092df03c6336a975cd19006a0262974c18b0a2a0732973c0bf01763342972c1dd03c6337a971c21d042e365a970d2df00ca01e496dc04b25b307746bb52d382be0aec966467b8f3e19ea966c067020d4a263138cf7239233d232bc1fd0cda189432b806702be0aec19580ad04d236dc0808e151abe189c312802f07a6372c2b18a4108f64b3232bc66d25124b3c31386251a82195c09f814d25a635e2944c083010e02246af8db702b64a22967c0bf19c2019496746578cda350402f81fd25ae0944054868d0d22195c32f86bd0d4a4b6c6db92d91af24b7e0aa92dd868205fa96cd2d92586017c313862501ea03dc1518325065a05dc25d8dcf086212942548dc9193a47242b18dcaa5b7024413482110036008c0c88d9303d201e467052d98222042c67092b91a5d4b5e31383eb07de4b566e591c91b914b4e8cd8dcea5a3017c054928b01f94b3e05f80bb19c248dc68652c38186032496152cd8986373a965c29b23ee0bca964c7c30df14b1e28785151c7d4b1605f80bb07b23342961d2391abd346631391c907b23462960c0c1017e336a95fc5d30536483c30152bd82b648ba95dc13f028a356a685c2151a154ae60249198a56f18942e185b702aa493c16a832aa56b372c28a8e36a5671ec434152b187b23432957c6271abe35b428a91c91ad546562d5862f232a1e4a667cccf0c8d4ab6278923f8b5648fc3b452ab8f621b42954c13d254f02a404c92a58d1a1ebc34052a3811a011c05052a187d60fbc71b46698e5202a43348696a53f197c94ec69101514a6e3cf8722a5331b243ac8726a52f01840318dc8a52b18cc31285c30b6e0b541aa8324a5270d74218839ca523189c31284c2a51348641349287805a084293bc62707d60fbc914cdfd239237ea911c56306ba11ec1e74e15811e48a241fd1c91c7519b6336925f246607f470a883f1bb534c6313862507e2466c6f44d138186032491c8d60907f07f43368e1504da01a431986250112488c41f8355064a0ca415182c90276058c0ad8d471afe49dc943810b00f20124698483fa44607f43368e1524be09b40aa883f1a2549c60259198907f01a441f526b80f201240258d2c907f085c05a8093107e158c7065269a45e3592911c1fd0cda38546f84e59812602d270ad25f246609b403486270c4a0ae4927832b03a602ac09d816302b6006c0188183031e0f4c70a8e591ac634446cd8dd91c0237f423d82191341396602f8e59244649a410a82171a15488e02f926b1b5539663138d0f1b2e35846f38de9043a396270ac15f015648cc9118d428cdb09b4034866d031e49c4336826d03fa18cc3128e150276058c0af815b02aa0d5419282a325114a3e94580a8a50b4a14054528d8f3e1a92944c08d24ce37c4944805124f549de1288d471afe359402f80c9018203d493b928b8d4a1e7c3485289a502351c943cced00be094405f8d7f1aca49dc08880c9250b1a4c29280f48dc71b8c6764e1584da023403480b48dc707bc70a428181521a5414086670dc54a0e9418d71029a34ea941c14502923552940c0870112358293fc18f24fb01440da466d84da0234034866d016949be6b081451a852b660468ad8a4c31ebc350466d8cda09b4046926700d207f409d816302be056c0aa926f0112095c93e81d3057248dc930527d80d2366c69f8d5d1aee36b406083f12496042c0888d2d19be013c03c524b80be492a93dc06900f1489e05492270ced49e621880fca4ef351c708805f07e202a293ac26d24e701a4938c2b903a549be136806903a60ae46ed526d8f161ada935c1e9042a49a403c8cf6a4d3095c044862707d6158c56182010da2196c34780a90182356c23d8d8aa4c337c40f48ceca44700b491c80310c4e058c0af83d31a8a34fc69d8d511aaa08542b1847b158519b600d863304da02349338327847e02820fec633064e07f4046866d244609b4930823f24cf065c1085261a446490c70b52598a120e72923c1ad18d9490e312833f05720c92911c66d1b6a07f46eb81df2445490690e80b4a447340c37bc047233119b60fe8327047201447039223015e1bdc336523d865a0a8c19246f780d209b40c786f703a548ae0a280f4a447488c6c781792482488e91180b1247a48ac681523d83fa0c9c911826d1bae08e43ae522ba48607f2911c16703fa0c9c11c8e07046637bc02886330c4a0ca41aa9247244507f60fe80ab247907f6692832724be495c6c780b904c6021431992611bde091492c923d015e058c0af815b1cba35646ba81fd0222042c93341fd8192017c56a922b0c4a492405482531bae074c15180f50d421a8c32b865b0d7a1acc0ba812b0252129c0fe8a60a47b0c9c92f82630c4a48f2933cd391a0601548cc5259864e497c131862524b248f691e8328a4b33494193925f24ae363c01692391aea)) (q (ReplayFast.packedGroup 6 0xc2418582011abe1b4c15e879f1a761a9496f5201821a045c69d8d5b057a0d2c70fcd5f03c6358a6a9c0e10c6216bc2e08059084a34ce4e18d2d9226038c5134cc9875635a209ac625026a27c44ed830714c1199636b80130eb2199264dcd550c823562648c26103a52e1e3018b5f8c5e1e8c3db87b48d9b1bac3c886cc967f01e459cc019026d2cae3c58692963f2c7c69e811d19ad2c7e08a811319b52b966a98d89022233ea552c067019a0412302c5cd07ee116424c86048ce319c439f493984c2210237cc1e91ab904d609a89f08743189419f8324826b186c09a83a10346029c57243a18df2189459f813512720e840ad832b04d22d7c19f86330c3608fc5728a7f0ba60a3c0d392ca87432d7c19f8aa504da09c41d0874c954b189c5c9862517560cac0b18b871ae124e637c8d6502b649a237cce09026a2b9466492fd026a18945d585af0b7e186c14782f30df21f0c37287a105360a740d181ad1742140c29d866b1752183c49c810f1c3d19ae2ee8602826b2cfc30d8625052619ac0d18135064a33249658afc826b04d47048aa51aca05549174aa5a4a2056c6b241358c4a2c7c19f8aa5065602b413682710e9a04d41d0cd6303c6336491883a0954b2c7c55283410cd6068c0ad815f02c6356c69d8d71260e042c088926b19b12c7e33592fd1ace2c7c6f9834b1b0248bc0d180af02ba38849839305022249ac6774b1f811e18cc313827526020d423a6c6571b711bd63db874c8cd734cc2f482930c3619ac58f85d305e61be437e86ff0f861e9c38986e50dea1f2c14d82af035a07245958c9b0c8d2cae30d92010b5e16fc59c8b2b0c4e32542578c7e9673189c64884af18f12cae2a98502963f34cc30d8b1f240234b43e24b1f8c4e2cac2578b1e8cd717a430d85cd0cd62ce430187a31a5b1edc37d8d2c967316bc2df853b0a96140c59c466b8b9a0a4c3354d338526186c3128d33197e17342f1866b16854c16982810d009633ba09ac62702b604d2901d27119b134ce14986251686174c312861b05e61be43e186e51a6638246b2815b065609b41318b431b8237c40ee829a9a6718c42d785bf0c4a17045a1899105360a740d181ad01c2038c65d8c610a06183c2104b3f8b5e16fc30d8625065a0c946648d3305260bcc37c86fd0dfe1f0c3d387130dca1c243d086f50f964c249858b3f16860a6c0d181ad1976155c2814b3f8c360a4c17986fd0f4e1bd437c87c30dca332490191cd03ba07940e4829b1c46155459f530b8c36189465f92011937189465f8627193612bc64253098bc6180c15781e506614c1e3138625132225dc981c4af12dd34ce312832d064a359c04792fd0c4e24e49818e2102ba04e400c80cf1a664c16086919919dd4c0e3138b930c4a2eac5c3c4af170d4c060a881348f4b1e9c3d252ff8d2a02a297ecd671c2a352297dce151ac91cf63db873ca5f3174c085829ca5ef174c147829ca5df08446ee4c13865a304c97791a2a5eb304c5db52f39abe359c2e185b71a760b641548c1316a54bc619f8d649827189497882ff060e304a978c62517560c045af52039a5a0cc490186f8a5df0c145a952e38bce12a432352dd851e0a6a96dce1d07d63892967c08f259d4b560ad832aa59f083c106802d0166486293cc151245d38560ac8e14a343023c3138d2f819e04da696c293060e0bca3e0c7c30f824842549cd610ac635b2024c275152619b40248d2c952701245498d2d9b8207740f18da124e233b2689d1a119b12a4e13886251526012490e858d0a461b8c05a8a9f802e466254ac6270c4a466a549c271009248cc13a86330c4a04ec0ad815f02c605542c6928106aa4a54296832505462a4c7058e1107da09e413f8d471aca10c406492d09527189c3128a9f152a2a4c2578e109587017c6f48de51a26053493c404984ea012432b8271246a493c6978ac3057235046bc92b919c2044447e4ac3809209d432b8d2d04e2493c91a92bb24664a043138625154a0c94195832d02c616345618d411b6e4b3c6e7805f04960a0491cc3ed07d24b52561c1d30a46006c0c79199158634040f48db09a5f09c491a924f0c4e189469782b90656058c47e89ad134226544cf80f3095e3552697cd411af24b7469752358c4a057c15d832a9a5b09d432b82710c4a056c91c832b005a006415c919919c206d40f48d92958707ac0f78ce119be063c0da41bf81823422053c5d3158501260df80a704e2493c8cc80190092012c96d923511fa0774696810b1a7d06fe0538271249e06fc00c923503c64b9466d8cd700aa334c96ec10b11f948d6033815f246906fe053827103c607949728d01037e154495ec6250b19029e971813b014e0194918921924df006403c523180ca04ec8cc801925ba48d495d4ac3851e4b2a053d2e3014e04ec12680612466189c9188ac31516078c0f292e5024a33946808cd903164864100802d003200bc06180cf0da606e48da8cd30f3e13fc67b865d19e60d6c0228012a4634b8c09d923124de4aec90c802d003206d497252bba57634ec09e8d3ca4df4b8c918813b0c4e189470a926f029204f42618d8aa4df078c66c5231a5c607f49199231249e02b497792bd24dd4bbe2b181e30276189c66b8cf7028a0f4c66c802f24314b8e13a83a0a5bf03d406480c51a51342e03086930d8e02a42bf81cc8ccf) (ReplayFast.packedGroup 6 0x34fc0c781d50a124d243208582a68f38549538d412612350c09186470156189c0f68d57268635642b18d51268b0f4c0178136a68702cc31285230b1924e670a92a71a824c246a181230c8e02cc05780ab0c4e24e464881d91a7e00c40f683d31aae354429185631ab14a9e0a8815d02b6385409d80b300ba4a9c69e8d491aaa02f412c934126964d0c9a280a91a0a1a3401a9346a697385495381e31a894a9e0a8806d26964a9c05e92c11af94a9e9a592a70246191c0a8815d027602cc02e81e303be35f4998933b0f164d729b0c3f115a94d6e2c98d8ea697056c0f3934b016605440ef81e726a64a9c091864702ba04ec02e935b26761e2c9b0815126ba4d469a88d8ca6cb189c3128b9706022d2a9b0c05d02a2077c0f393530246191c059813b02ba4a9c9ad933b0f16062c044856326c24d8e2ca8e5aa6c3096495381510276017431383f101521a443cf86c5039a14549ae935f9b0e47246c2535d8d4e354a9add35b0b2a36c29add3070b2a37b29acc69326af1e2c38253559af64c1c6bb5353817a16546c653518b22363a6a9c13b0156017431381111aa603d2953c15b254e0aa49a7c1e303ce4d366f9934b8b2a388a953c15b1c2a4a9c0f1933ca693164c6ac52a79c2a4d14682803502ba35549a0815b1a9209640a88d3d017a04ec02e80b326864a9a9a3c7af0d0202629a2ce1503be1b9c69f5343811202146a1931b1a094d0631383e907da35448e48d4ea67f4c0c108533d9be60aa46a2533b84a6062c04486250d261b1c05481cd0a1215e42c68ad51cb94ce6312826325a91ad694686b4a66f304c5db4663802602a43318658a66b1a540ff93338eb21b5a998cd9b1bb2496e048925aa65f0aec1d0532d9b020cfc173532b819a4ca2993d3271ae94c1e0c89306820b019c082532980ce0584081532785da37ba992c3d31bf94c7e03380cd263d1c663cf8718a64706dc0dd819104854c8612f8db6a63f054c081531d8d2e0e6c394c7070e514c5e124931b1b6e095c98b531b811a08bc1065319a5ae4c5e2c88dd6a54b4a94054531580a24c4e1199311832206d2987c68f01514c3605e92791af14c2e6ec82ed1be54c26048830aa60f0244115820e8fdf04343f7530584de165a981c02d026d49d61438242963f063c93a4ae5963e2b92980c0c9190f044464352fd8bfe0b8a080c06702be0402979c0c901e94bc617681fea4d7125c1fc84a50901499e2528ca69adf18946b7523180d224e26b7c15b1a5f098c1944d2b811207fa335c5cd0cd534a613d83369673023c3138b389a4f0c041984647801649e43234cc38c66091c122898f84be0842323c00b1c2a023c3138647131e045c0888d2f1a4d191e0058cc302ba191c1968e150c4e18944c889771a5234ac9818d549a57002c04786271a56354e06181369a5704d41518c869a53189c4bb862513224c0c6c54cc3a45e002a37dc7b70df5321e02e80bd027e05cc07a8941a51a1b02499c78b0da91fbe08b8d3c8c8f002c64387ef129e191c19881e91aa624ca323c9410c4a264430d870b0e221edc38986fb0f960bcc2cf93070c8d321e70a898f022e04448d08d26931f385469e810d00ff4684695400b80fe34a400592b919b1002e0058d6303de35cc6b2898f1803183c236498f8016358c0f48d5d03de35cc03f8d2900aa078c6af818f037613fc31885af0b82107c077400b80fe34a495c8cd900164bc4005807f1a52330c09a85c30b6e18946008d3b05a60b6416d834b1ab604444c88941131e24cc147829d0dde1c4c3d6866b03da357402a818f050e06d2600c07f1a5203346438d5f03be49aa005c1351ade002c6008c870b8616dc1688d5f03ce35cc30782e6990f04d415e8d649803002c97e80711ace017469d92f3022209846ad8289042605e469d814b0c4a02ac0ab92671ae235849408255246235ac2188c0117a60c04643523180d204d41518627239235b41f480a90d1e1a4434a87b10f3e1d6436887310d4a1e341008183002200340ea83cf01fa142429684af0b0a35d2005d30100ba04d415186270c4a495c1318d5b065248c405e813b02be058c69d8d71022201dc33b87af0d421cbc07d80f50862002c0078d6b239235b41f483cf095e2642980c62500ea4bf4131832902c64c1c6b852fd9ace1fbe31287eea5bf01ac1b2839e9adf35bc965c5951ae549ae6ae926980aa039a344c6d70eb21a22928c15702f948c601a80391a0e480e6ae920184720a226b7c5af0b6e14ec30882e71ac91b9e0468239156901fe6b286e71aba01fc90143098f4a1c3203fc07f061204d43128af116862bf44998301021a359c15d8d3a80ff35946b7807f19b135be3738309026a0b9c6a9810d023634ec6b782bd0c1e357c0f38d729aa7186c31289911282253c18080a68dcf0c2409a86250dce359403f8cd903d2077c6b18d5f24860af46b38d3b021a1fbe4c889410602253a03fc0e10c6216bc2e080651a5a1094026807e8dcf0c2409a862515e22d0c57e89331aca0c041738d6705720aec6af8d3b03c2043c6b9860f1add0c26184865b19b10c2e0cb826704210c2609a8d6505b603846618625240226444a087ef1266263c18487b70f4619ac2a281ef03da079c4c58d631aba357c0e782871aa606d2184c28f00ba330c09a82a30c361b9c37d829b05e60bdc0d281a703be))) (q (q (ReplayFast.packedGroup 6 0x55c0b18d80a65b03240439203065a1a8400080f1027602cc31292c303c6077c0f3934d256e0c946bf8d7d26aa36346c4c2a326a6094c9a883f125a210ac6c4860f26594c663db87950b554b0e71092b71b15480e35080f10b8616dc17e82d9240624e494ac1e303ce4d8c70052499ae2055c6ad520385524d943128b490602277a5a4c62516ae12bc5a446a1800203c403f80b30156189c2e185b70c4a357c6bc92b702ae0b646e18dcf0d422ec423d8dcb23920f4c6e48031086208446db82ed16920c145eb4bb18c4e18949b282ff060a2f7a350c0011af2055c6e79239016603c495b8dc30b8616dc16c807f1abe021c09d80ab00ba189c3508db704220834018821307a6372c23d8b5b050e36e405f824f05012d6e313862516b630141838bb28d4300046bc81571b9e02cc07892b71b8601fc6af86270c4a0bb43508bbb17662ad62578bb08d4302cc07880011af24adc6e1825502ae373c91c86a11b720d2c6e046a180fe357c043813b0156017405f82810caf084c10b82151a1a2ad46c940018d42480c000865724920a8c1d08dc0a4931a8490180012586321a32bd2030d4200040b380f11b724a5432b86c78b1e07bc6e9400182c602f403f813b0156017431386c724924c6436086c30f3e1e2c32e86a50d2600040f181c7038a358c7008087019202a400983e906ae4c92000c111017a04ec02e8001000600d407b81e3038e3804054843107d234646fe5319827602f40888172a4931b1c15181630742384492481df1b41492603f8d65010e044405e813b00ba4c1c6ed81732492094c36180a90f160fa41f6868725d63832363c07f03c64c046b18d65067e1b1a965d2cb1ac54c5e1438350a61b0bb41865303816618942aa858c8d43189419686a105460c9490152ef816602ac0c1818b25dd480e03f816701e2059449cc6270c4a12ea350c32d022202f4078807f027602cc02e86c71abe021c97986a10d4e1ebc3c586810d2624e405492031b2600e40f681e91ba636e414493170426025c686520380fe357c043832d017a02cc13c8db90dce0a246868d538426298601a8096927302cc31385c30b7e16dc31292d72472375c6e7858d02c60b646e19365065e304c1e28db91b964c648e485348d8f01fc0f186c71ac6079c96546c78276078c08880bd00ba021c97986a70f161a4c363893903be354a49cc05d022204ec97986a70f161a843d786811272480c5304db18a121632530c0bd016601740ef81e70512084c9818a6104b64a9c2c88ded260e36c2981c087016602ac0c180050422025c6874a618d26021c09d80a90d8e02cc31281cd0a12163495385791a162982953cdef260e36d2901c05d022204ec97986a70f161b543638693010e02f405986250316094c05481cd0a120a242c68213040207fc99d857905da058c7124939822202f409d80b300ba24e404392f30d4e1e2c34986c70daa078c0ef81e71aa64c6c14492010426365c6d8818b04a6164410080a9039a15e46da4d53827602cc31293310316094c05481cd24ee1424548c58d1c0d24e603f80b303c6077c9018d6280ff02cc055862702ba4a9c03f930d1b9d01fe0a8815b016618cc3129309268a24e403f83e907e20fb456a92e10b1a4d0c2968e3f1b0a386c71b85931a320f641ea8351048637ec714832f042e0edc5484939811202140458d0f0fdf0f646f3407fa61205440ad813b00ba01fc6ee8d7b017a24e43f780a892734c2412e824f1bde164c6ec47ef927205449848d7b2606354a03fc93902a238549ad87ef022201fa9add35b268a4c0c49c815b027602cc05780ab00ba189c09b802d005e030c1e980f50d4e1e2c34987250152095412b81d51c3a3894284852d2526386a9adc15100da02f496080b726b635f29b7c255049637ca9adc1230c8e054405e8d0907b24d6c6c35345a6124c0c49c815102ba056c09d805d1c42362c6f480bd011209549a280a91aa71a443cf86a51aa54d160ae80ab0c4e4db49a28e46a6db02cc31283e707d638ec72e936b8a5a1632981d30302ba0a8c9538dcf108236b49848de90246191c05980af0156189c0f681d31cb600c49a183d31cba4cfe2b18e46a6074a9c05980ab0c4e4c0c986d30d267e36da986d2a7247224e40ad8dc3261a048c323813b01660174312808904aa02a4348879f0e464dac6e585631bae163428492931b9214846e981ef0b2636e29b5d2a7247224e4055805d0c4e47241e98dc906ae0d9c21883970756371291cc62724714da612e8deea6b7158c9ad5367a61221046cb5259816602bc05586271c3a47241e98e1b00620d5c218925903b54c0e15180b3015e02ac313930303a54d1e2188bd6908302cc0578840908b0a8c05980af10894d060f481ef1b6124e695381230c8e05440ae815b1c2a04ec02e8d411a7a35246aa9309017a4d046a1808904aa02a4348879f0e464d1c151935d1aa2158c6ac93431aae24e40f78d44a6bb02cc05780ab00ba189c8e483d31a9e00c41ab836703b63534284934b87560e629a4c50903a94d1e70a815d1aaa4d040ad8d49254e35049848d4304aa054469e80bd0276017404480a90d261e2c38293471a8a0cbc0f783111aae19049a18d58a68f38540ae8d552682056c6a492a71a824c246a1825502a234f405e813b00ba022405486950eb21e3405980af268e) (ReplayFast.packedGroup 6 0x4a0409d80ab0c4e080c60985631b4202a4348879f0e464b0c1568d5b249235b40a991c907a634ec6b5835706ce10c46648396a5873684055805d0c4e19042bb91a302ae361c8e483d31b0a0d5c1b383990756360a8d1c0ab00ba189c72391c907a638ec1ab8367269536863138da107e24dc2156c2ed1a4601fc0009309250204ec02e80a90d1e1a4434987b10f3e1e2c35987230e0a0c4c15191a302a60ab4931c0c90251468e98486330c4a21046bb823f1a63085454742ad80024d746a842a7855a0a9c8ca4c13a50204ec3128d7b1ac234c40a981570152350c6f4868f0d22032432087b10f3e1acc352926325c210c407e82ff17ad080e940813b0c4e18940058c130546080c6bd8d3102a6055c6a18de901924b443208431193a11ec97042038276189c17691a30c824b0c10186d10f621a3c0548da126e30fbc0ab883ea6834724723420384f6080a961c3eb01521a3c3d886d10e62081400883caa4b34c24940813b1b2f4cec6c08d671c4a377471081532406352405480c90d1e1ec439892c30276480c05486910f3e1c8c3138e1d24b247241518e1b08624b42691c07f00024c24940813b016602bc02e86331b2e348c336859726b64d04109823f0486063c1ec81d503a6149c15192a101520a04348832f0f3e359c9a986a526cb044497952a1a542390c1f38e4aa6a738840b08d48a68307a40008939016602bc9b28daca4ff1a340544d23a6a64dc410b821300024d0c0f7934124fe348a9bac3d91c394dc6000934326124d8a9a9c00126864c249a9936383de37b29a9c0010c664c249b8824307b202cc312858d0a5a059c03f928102760174125935302c64d8c9ba832f1ad635b41f38280a6eb092c00093430c664c249b8824307b2059c03f928102760174313835126c60cbc176828117662edc1e2937383de39229b8c0012686059c984807f0c6601241a8936303de35cc5418deca6c700049a1935f83de388a541c32f05da2a0a6cbc001261202cc31986251b2e0fc41f483ed15aa4b842c693430a5a38dc71f83d907aa34641218e29042e0edc4cd4d978946059c03f800126124a0409d80b3015e01749b1866d0b2e05949ad80a90d261e2c38281e926be0cbc140821326ca36d46ae8d970c820bb41875365831e07542a881b6a6bf4d7c6d153638946059c9a9c00126864d4a9afce09057a21029add36f049e37729a9c00100fe01b49a086e310820af415c8164800300049a9935b0d8e36e29adc59300014d5605f85931af94d4e00081e303ce164c2c78e04a407189c1f483ed1c3a0aae8e48e1a800300040af82ab0e071c0c12d825d1b851c0e6eb82591c490aae901800102a6057c38180b301560aac6eb8d8f1c4a39749a98def042206440ef8db4a6a701fc6ba80870276017456a80a90d1e1ec435982ed025204b4001847b1c964aa49a2c3d91a490aae901800102be1c0c03f86270556373c7108d71268a37a4176935307d60fbc41fc83f1c8d4d4e9a28de9031601fc6b88087027602ac02e862701521a3c34887b10f3e1b4439182050ac6391c8e483d31c760d5c1b3851526974d2c7175345816602ac108819103be36b2155d2030002054c0af813b00ba18cc313862507e24d4c1a882ab26aa021c05486910f3e1c8c9a2935f1af2370c6e58db90c824d6a9afc0b303c6077c998535b865e11ec602535988f637f29aac07f1c3d0aae9a9807f0556387a9a9c3f1240601fc09d80ab00ba189c9a986471abe4d549408d61152602a42b191c907a61a449578d6b06ae0d9c3cf8d690e464d2a9aac07f260e077c6ae535387e2480c09d805d010e02a4348879f0e460aac9a2868d0f5e1a04000815f016602ac9aa864126a611ec6f3820d2636084c5308d1aa6ab021c05980ab1bba083498d821314c234529a9c6270c4a29129a8c64108f629129a6c6270c4a37746f3864108f632629a2c0b30156017431383c307a600c41ab8367042237846db92cb25c10aae1f892030276017404380a90d261e2c38286910f3e1c8c34787b10e621a343d786810002054c0af80ab0c4e0aac8e483d306ae0d9c1ec934526a24d349755351810e3714686934f807602629a6c08700ba14541cc806f07564aa468b534580ba35e46c28d83259714549a542ab810e0fc409d82ab1c3a4b0e23d83cd8ac60f32155c6270c36189432082ed17be0c4c5f6847b08f211cc2b0855d1b96332c152c2ab054a46526d8c6271b62360294ac56317b9480e000815302be1c0c03f80b30c4e02f405f80b71ab636046c58d8f1afa342498d83d91af636c66c382ed0ac611ec5ee4d89817e164c6a2470382c200060008d4103c635140f385951aad1a8605980ab0306062c1088d428003170c2db80f100021a849018d8905fa0b643814da18c4e0fac1f7935e9a174d640544b4984260832381c07f03c6079c96581e703be078c1548259027602cc02e8625010e2d246be935326aa062c1768b57061a1c0c382879f0f161b1468581cd1b62363a5a4c1df03c60aa40ab929501662d2417693311b420d2c4e54da19bb64c1c6d04b498c4e2d245a54d898d4236249a752b78ac637726c4c0b301e2000499d92c30d424adc6c4532d850e48ca6c4c07f1ab60324043813b03c6077c0f38d7f1afa4d546c68d890741480e00080f100fe02cc901933b265a359c95b8d5aa677)) (q (ReplayFast.packedGroup 6 0x2b54548807f00024c24940813b00ba05940fe8d4d0152095c35380c91a8535366a69327a446304c54880012612189c0b38155108a377471293251a9210c470e856308f6319a979d22318262b54548807f00024c24940813b00ba4bcc1cd80a9264e15f6313862502ca15f40fe439ba446304c101807f00024c24940813b0d1e1ec4359812b01920e6c6a452f3a446304c56a8a9100fe000498492810276017409392f301521a9c993c16324b3377412b8e248d4f0004984807f027602ac02e862702ca07f412b8d7b1a8637a4218847b24b2379c35383d30f160d5c1b38725072e0eac6f052f38c4e189425d8d4d8d221e7c352868d0f5e1af49118203000201fc09d805d0c4a05949218d7f1a9a48f60888173247a4bca6a6d22315aa000405980af0156189c6aa847b1aa20f4c66483671a99488e6098ad5152201fc0009309250204ec02e80f102be4d4c6ee8e2504ae02a434787b10e624c949118e1ca64b01fc000930925022b5409d805d18262a447128ddd04ae02a405980af0156189c1e98cc906ce38622bec2571a8637a42188c670afa31aa64dd2810c4e18949928bdf025e032464d5325a64e0bb46a18de90c8210c425b531d95aa2a44000807f016602bc055862723460f4c66483671ad14b0e20e846ea4b3017408880f69ab715440dd4c1380024c245488c1324b237bc6ad8de6a4b32a4460991a300fe0004984928115aa04ec02e8d1701521a3c3d886d105da4b0c0ff821324b14b0e5488001071e080c05980af030616fc2db92c303a949665488c1323460bb403f800126124a0456a813b00ba345c05486930f161c141c78203016602bc2df85b724b24b0e2ca852ea4b3076414482a3065a0c32924c32d05112f5e313862517be2f5c23d84311aa1468e000930900fe36863238d97952635d26c6c563079d35b617591949ab70004984807f1ac2348c49c8de89a8f0bfc0b94d238c4e18949a84d1784aa4da2609cad5152201fc0009309250204ec05980af0156017431383c307a60f541ec8c131bde378412e8cc90151304e0188ad5152201fc0009309250204ec05980af00ba09540548c13199238d46b48d170c820bb401a8d232552054c6c14d238c4a4d1c6a64cc98d221e7c3918357006201741d593490731304e03f800126124a0456a813b00ba095405486910f3e1c8c05980af1826055c9a491a2982701fc000930925022b5409d805d04aa02a434687af0d02304c6c1934f1a11304e12a8ad500fe0004984928100ba304c0b08d711c5e332468f4c1384aa2b5403f800126124a0402e8c131a9a341469d8cc980764aa2609c07f00024c249408ad50276017412a80a90d221e7c352868d0f5e19dc05980af0222304c6b4803b075601da609d2f30546074a56aca9107de0fb449c8e5c9523164c1014a8587a6379a422d33b1c4205546c546f9a48638421cdd2431a8d080e000807f027602cc02e86250406358c37c8df302aa057c0b1866d1afa3514700858d26860f1c08880c90a1238146fd83b107da10c407b91bd07351be600093090406376403f8d6301660bb437c92771c0e4d0c1e38e051bf60ec44f146f980024c241018dd904aa01fc6b19281027602cc02e862701521a3c3d886b30da21cc437c8dfb239237f400883c71c0e21062b183ca878f18949b5401184aa0bb40078011025e0f1c10246f980fe000498492810406376412a813b00ba02a4348879f0e4602ac31386f91c0a0ec4420839906ae0d74992484181661894284850d15211be6349878b0e0a01fc1018d63000204ec05980af01564d0c70386f91272380237cd3091bb2095417686270c4a19045ef831308f60a8c6fe83d30cd300c40e942ad886219045eb420380fe00049849281027602cc055805d0c4e189469182030b1a4d0c284852d055a093c37c815302ae19a405486910f3e1c8c42081ef1cb6355c94984311c920e741ab83d2908307bc71f466980024c2403f86330cd235ac71d8de51c7e0fa41768e371a320f641ea8217048638a41db8a848cd30004984807f0c660fb41f392491bd2396c72382ed07620f6468f82430cd11be610180012686348c0f78d8c8cd3085c54242ad8406000405986250b1a14b428493431a4601fc98492810276017499d82ad1af636046c68d851b16092c0af83b107da34f4054843126390ab6691933b0406000405986250b1a14b4284934300fe4c24940813b00ba054c0aa8d4926b6388c70d8e21076210c41f686690735080e691807f00024c24940813b00ba19b49ad8d9704060004984866d26b6348c03f9281027601743198625055a210405486f90d22356c6bd83510f3e0bb45dd8bb70e46158c961484187d6368237cc1571a460004336930926b6080c156807f250204ec02e80a90d261e2c38286f90c8249246f482ed061a0a8c42081e91b591be603f800126124a04336935b0276017405486930f161c14101831105460c3c37c81e926cd1be603f800105da210437c42ad80fe00049849281027601746c7932702ae397456a80a90d261e2c382830d03d22112101c001261219b49ad8d2300fe4a0409d80ab00ba189c92c82031aea363c993815302ae356472e80c915aa02a434786910f621e7c3598723025e11ec72591c907a6390c1ab836708620e5c1d58e348407017403f80011a4619b4984935b24b2) (q (ReplayFast.packedGroup 6 0x47241ea858f17ae361471483b71c7d36161d883ab1c6535de02e83ed253e35da6c1c0bf016e34426bbc05d0e460e641d58dc503c637da687cdd9190f078c6db4c6b84de0994633cdfd03c6372a5ecc62715092f5e3128bc7094e2efa541d2571bf90e7e04882038422008c09241fb9a36090c093c2171505049604880b4803f049c0fd8125003e02c4138839f1c41007e6aa80010c4a007c710832b06520a8c1968c871b16493c708401f85da0e7c6f48023003e0842092c125010e0174101866504920994138826b182637749018df3016e00d410b8bd1a54a025a332c0010c4e1994542c0930d070f4c01280b48ccb163c2c9847b26e637f22bec2150091080e23d862705da080c011801f004a02c41088a8483f7019c0fd839f1c4209c491a8e10873f000417682ad1bd107ee03380010c4e189423d820303f62b54138832b059215f42c791c91c92079c6e541fb80ce080c23d8127024a021c000805d0c4e0e3c1f6839f0afa304c70e80b7006a024c1e9835701321a14341879f0f621974347801303f602a22bec5bf0b6e1894138858f065616341648534873f019c000807f1bce3774049830f84e202d2101c00105da080c35382ad812209ac05a4239812209ac10880310c4e0f4a101c2ed08f60494043800100ba0e3c1f6807f1bce1fbc04980b7006a02d404c8249254901fe2df85b70c4a0244185826b0b1a163c29a400180fe080c05f80b70002358c68383d90b26468a000c203016e02fc00080b30c4e08e40aa8157055a3464187839b073e15f47108e471cba0bb494a457d8c4a0c3c313857d17be2f442548bd88afb08e40aa80b30002080c05f82ad07360e7c1768e25016e346470e85631a2a4c24985830f0c4e30cc1ef85951c320edc711439f8166000410180bf055a0e6c187823902ae055498480af0c4e18946ee8de51bd237bc3208c35073e0e8c1b285271bc20edc6f6439b878e164c6fd430f855a08e40ab8001040602fc05b830f1c6e055456a8d190736391c3208d1b1bfa4c2435382ed0c4a2f1c1ef85951c560edc724439b855a08e40ab8001040602fc05b830f1c6e4c24353815515aa0bb423d85630406055c05b8d1f017e38045e183df0b2a38bc1db8e5a855b08e40ab815502a6080c05b80012612189c312866507362a442be82ed17ba2f445ef8c670ac619045eb82ad1aa9319e72e84311ab115f63138e211a92389468a843107b215f46334a918c4e18946ee8d431bd237bc218864118d50e6e332823902ae054c0aa8203016e02fc00093090fde2a4460982ed055a2f5c23d839b1c010ab69a282ad1a0b0f6468f42ad8c4a0ab25ebce4b1c8e19045eb439b80024c2410180b70472055c3f7815518260bb40a98a9101921994052807f25020d7423d8e5d1a3e158c1cd86e71b59304e7108d1508f64dd2548d22307b234123f7cde91a1e11ec3f746658472055c0a98155040602fc00093090c4e362433285932616380449cc43117a1199610180bf0472055c05b830f8b26344470083d926b108e610180bf017a00046be8239248635fa11cc203017a02dc68483d91b0e08e41ad83df1b0508e610180bd016e34241ec8d8700024c246bd830f1b1e158c05f8d7d014a01fc9408d811b620bb46c581611a7a03241cd8d77031e08e493e439b80ba00e40c3866504090c3e10180bd26a9080e000807f0166189c1cd82031ad647241e391a2840724e40009309061e2a44059839b1b0a07f412b82032486376a187ca910002080c1cd8c13061e01fc9849281027601740549249248607f492c924b0c4e472403f800126124a0409d805d01521a3c3d88731061e498c6c68e0ca4c702bc1ab839ea4b30e6c705524b80024c246ed52498d1e1ec439886b3250204ec313812d0256003c92482ed1c3638948e48d8d1c39492634787b10e620f24970523da3920f3470e46978c824cfa334c69701510c3e1cd820300fe00049849281027602cc05780ab00ba189c187815302aa055c56a8d850d4e304c17680a90d1e1a4c3d8878b0d661c1454886692392498c911cd5508f6354271bce5d08f62b4a334d3090d4e0bb43138e431c7611ec3208e3706260f4c15186689b0b361412a82571c360f1c7124d85a61237746f283c71a2d0c3e49c830e9ac31e7c32e4d4d9a2e4962420c01110810c3e1cd820300fe000498492810276017431286a718260c3c0b28d4d03fa095c054868d0d221ebc3cf86bd0d4a35846aa923d1b153586000930907361a9c03f830f02ca35340fe82570406304c940813b0c4e11ec6c291c91b0e35846a84d85873601fc0009309250204ec6c28d4f1ac304449254d4d8406000403f816524860e6c05983c71c150c3e00082030736304c98486a700fe4a0409d805d0c4e057c56a82ed04aa02a434787b10d661b445488129001a07fc1028213061e38ec72e91c9267d0c3e03f800126124a0409d805d01521a4c3c587050736080c059847b15a61904924830e9827189c2c993611c764db49a04ad38c4e2b4a56ac6271c3638848e4847b1c391a9e970847b1bd10e6e03f800126124a0409d805d15222b541cd8d751ac24c7412b80a88737304c54880012612189c99392f30d4e2f741cd81631bba3894992857d8ac638721cdd3270d4e488c56a8a9100fe00049849281027601742be839b01511a9e49c93272446) (ReplayFast.packedGroup 6 0x2f6c64c82ed1bc319046e2c1251bd136c634787b10d66051c00f80870df20bb40964d198c82346464c83951869004600883c89b5b1c846bbc7b10e61354e31386251c76390c3208bdf11aa0bb46f2812584be04921e6c3cd1bb9346632084b69a2f36dc3328d0c9a1f34543328ddc9a0b02a494580f69997189c312919b1b01332631391b498cf158c5a94c138c4e18948cd8d7c97cb189c312919b1af619946844bc39bde199469248878b7e16dc312888690831acc368873110810f1e13783c692870cbc5db4039828e021c01c4841828e021c420488784ca16342c88534803f026c00f46f99bde02441858dd703be4a9a2b0c24f04b236e2152c26b073d026e31386250002130a01cc0c905524b4200fc01f0072026c15287151c42158437c4715910e021c0a382ed0e29221e05b8d048e2b397412b8627239238ec1f7805d01521a343d786810e2a38041ec86831a3d1c5631391c91cba38ec1f7825700ba02a4348879f0d8a1c5472e82571c76000402e85bf0b6e373c29c818b0a2a073444382a30552041c6aa42a58072026c6f480930616373c152800104be2f6204dc01f00723974723809b017a02fc05b8d8b1c02347c92b8e210cca37a42b182ed12852b0e2868be4928701cc5e1488f9b9e39742df85b71c7614e43aec51517c9199612f931a8137007c01c8e470136388433286f99b9e1be433646658072158615280010c4a098c33283288137007c01c8e5d07d6021c02e814704ba02a434787b10d661b44398809b261221046f4409b803e00e472e83eb010e051c02e825d01521a3c3d886d11b9e026c6f4856305da062c102409b8072373c00f8e5d07d6021c0a3805d04ba02a404d82a583c6380204dc0910d1a1ebc3408039010e097c98d820d1aa6347a01cc01f00020a9401c809b0ac21d7405b8c1304da2f623aec039003e0a9404d8561013a095c9b08149010e0174054868d0f5e1a043ae866d1be61a0c609475d854a026c38ac00104c22f622b0c149010e0bb42b082610eba024c313856107a600c4130825526c2017405487150d261a54320878b0eb21c143c683130b060a8c034850903ad1c569b0825500ba02a434687af0d02381c9a28683842e298204dc039054a007c341809b0e2a02dc60982630eb91c5600f82a500721a0c04d809d0126189c1e9836706ae09248e493610292021c02e80a90d221e7c391888f04c61c546bb85150e99223e00f809d00ba2b546e192cb1c31026e049862707a60d9c1ab82490b6e47242df853903ee4d840a4808700ba189417e82ed04e6026c05480b71a324d143208be90a2a4ac204dc2490b6e16fc29c81490c4a1a4c3c58705013619041898be903921fbe6e4850d0b2a374a04dc6930f161c14348879f0e4616dc2df853926c201746eb8e431c6a026c1d584af072d1d363a68dc08e2b37240f18dfa8d070a942b0c62701260004341409b8c4a2fa40e483128073007c00086250072026c9848ddd04da0cac194866d05460b2419692571a864c046bd409b8072026c2b0826904be370c0f18df28ac3026c152862708e7024c2b0409d83fa389204dc0390c4e0a948e4801f26c20524043805d1bde36dc6ee825b013a223c94f809a813b00e46ee82631a1d026e35280010c4a0cac1518ac31a8648d46ed4039854a024c00f93610292021c02e86330c4e00e412483d3006200741ab8367013a4c2413086a71bc2376401d83ab017e1fbc05480950d1a090c3d786810e2a026c1bd865f09d206e204ec2a50126189c01c83d300620924239825f041e02743aec3d91b050276109801f054a4d840a4875d0c820f64043805d01521a343d78681013a4bac68685151b111d763ae8dd688e7007c6f78473016e1fba01cc2a50126007c9b08149010e0174313888f007201a498486a71a2e02a41ea8de119920f4a447c093000202dc10187ee8073007c17e87030c4e0a9404993610292021c02e80a90d1a1ebc340803908e61586108803107a511ce320801f26c2021c0a482fd0e06017405486950eb21e343538db70a2a160a01cc093010e37bc1068211042606446da83d90072026c69242a588f6223c1528e1d04da098c63342a588f636b46f3888f049202c400f8e4b199611cc23c93610292021c000805d0c361894176864117da15742b082a504c237f405f80a90d261e2c382831305460a9c6d842a5803e11ec72586411b5a379c176888f04924d840a4808700ba0a944a180a89b63041c91149438c4a01c44a142a588f6372c312864105da2fb42b0855d199611cc23c81490c361a4c3c58705054a0c4a6d6c01f26c2021c0a4888f0492017423d825f1bfa02fc056830b1c9609a470e86410162362428483a325693626054869518d71d643c68582911f007c23d8e4b08e611e49b08149010e000402e86251b5a379c12b888f1c3a0cac1518a8301521a3c34886930f621e7c3c586d10d4a1c146c48c6a950702f405f8a831b0d223e6f3862505da1904448888f016936266c4866c9b5b11ec6c24d898592495c91193651b0d31ae00086251b96362470e8c6b065136266e5818b04ae332c0a480870c360bb432081ff040a0c4c2b7856105493616048830b0422372c0c881df1b5531ae0f18e0d067e37f25ebc1e31b9d007e00f85930b1e38040f78e5a8ccb0cfc708401f8cca11ec00f862718d6))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c6ec856305550286138924f248101fe0388011017a0f32038c071014201fc04e801f002202dc68a83d91c3a158c31382ab80e630ca038c0710143004405f807f017a02846098df31c0e0c2c70040a1803e004405b807f017a189c3128bc317ca343c05093091bd2190415540a1802202dc68b80bd17ca01fc5e18001003e02846a9806b1b8a0c2e3208011003e189c31282ab80e630d2050c6270b7e16dc312838f0a2a14e44658de1193101fe2c98011017e000403f80711be5026e932872080e30bb4008801f0c4e01c449e401185560044050809b03fa19b432b81e325ad026e05080110556000403686330c4e189413883290656163c5ec809b05720d548cd86e30615026e04d830b03c648e46e7430b9bfa0fa470040a180220aac00f86330c4e1894050830b26c2195c36382ed17ba2f7c2bd8e5d23360d446c78715865e2eca363c01106164d8404d8e20861702840088001061601a41e3826f17b2233470d83e71c390c2e00092910d8e2f5c18546c780220c2c0f192388d67085c544430b85560044000830b1c520fa4712468397622d6a185c01105560fb404d8e008143004415580a126c2195c18583ef07d6026c313883e861737bc048830b2489195e93b8e068143004400082a50cae4b841f480a08caf0fb4050c09b1bd101fe1528dd880230aac008807f014219b43a640a180fe0044000806d0c4a09c4195858f01420ae437140a18022195c363407f80220aac00f808700020174313839b00fe4c249ad80a90d1e1ec435986d10e6221fc4bb868311aa4d6c1cd80870c4e0bb4440812f001a031c0ff8213042e08540508db11afd1a0e4bb887f0736021c02e8011055601fc984935b01521a3c3d887310d1a1ebc340801f0e2a027446b8e1d07b21a0c68a471592ee21fc1cd808700ba0044155807f26124d6c054868f0f621cc436886b3003e0004313862505da2204097800d018e07fc1098217042a02846d88714814334e46928db500aa02824bbc87f055601fc9848ddb12ee37942cb852780d2149c1d1497780fe4c246ee887f0736021c02e801105564d6c05486930f161d5c34787b10d6601a400f8123000218cc313862512ee2ec45ad83512336041c64d4977a612189c31282bd09862a4243fc01100fe1894137887f12ee1634291935e92ef09bc03488cd803e00046c2487f84de4c24312858d0a464d8a03fc011119a25dc1cd808700ba01fc38180a90d2a1d643c686571bae372404d806b10fe373a4bbc011119a007c03f85b70b7e0e3c29c839b010e017438180a90d261e2c3ab86270c4a195c6eb809b1a32373a32bc1e3002101fe1cd80110556195c9b7807e919b078c6e1465780223834643439b828e04f466588cc80ff007c043805d0c4e02a434787b10d661b440f18dc305da2204097800d0cae07fa008c2ab003e0004313801100fe381c1cd8e29073e37642b18c3300ea25da1cfc269073d0e6e3368db91c0e18cc31385bf0b6e0e3c28a8539192a2f6c0ef839b03ee158c0fc8dfd15820f64121439b9bb209a4998407f80220aac2c782711c0a01fc1cd81e71b7101fe00082710c4a1634195858f0b7e16dc1c78535057237c2008c2ab010e01746f981470022381c12e80a90d2a1d643c6807f1bf601ac6f98e0704ba026c700887f8c82160c28483a280ff0aac6f981470022007c03f809b1bed00461558df3028e004403fd30910fd00461558df3028e007c043800100ba1584054868f0f621acc368873100fe38a415280111bb101fe1558df3028e0e3c03f887f90fe3762715c2ed05522d2a714c62724511d360f1874c9c4b4a447004e0d80020a926fbc38f0b6e16fc29c86270c4a37cc6dc8e071c0235163208515193121fe043805d05564dbc054868f0f621acc0fb801f0002189c985887f025e030c06481031a890aae155826100d2007c0008627103602d26c2c6271b0936c6313862505da19045ef4d8d815235dc3474d8585da220405a4d7f8c4e18942618ad38c4e38ec6f48e5d23920bb494a8e468e2b130c00f80871cba37a438a8e4711af0d746c648d59c3648f404e48cd828e05247104697a522391a155c2ab04c600043128329067e487400f86270d2e2f642c980b51b9607f404888cf0ac636da34bc2ab003e164c0fe826300021894194833f243a189c34b8e0b2392383405a8091119e158c6ed46978556098c000862506520cfc90e801f0c4e16fc2db838f110e07f429c8515119a02d21e6c0010c4a098c194833f24ae35fa155c01f0002189c34b83cd0b264b6c46a82aa879b1a5c00086270c4a0f342618e20879b1a5c00f80870002017431381490b261c0c04e80a90d1e1ec439888d51c3601ac8e48e1d11ae02d412f83cc91af189c04892b7119d235604e8dc30c4e16fc2db838f0a2a14e446588cd192a2f6c05a825f1bba0a0c0fc8ac08d2f007c00086270c4a1a5c26186270b264d8472e83ef07d64d046a9469781361a5a37cc28704191a5e00f80010c4e18942c986971b9e375c3208bdf11aa235c05a82ed26411a5e0a3808700ba164c38180a9003e189c3128db1071e472437c8ad305da2f7434b8bde95a7189c8e4838f00d600046e28d2325c2097c6c246f9828e021c02e80a90d1e1ec439886d10d66007c37c801115a536c600f80010c4e16fc2db86250a72354c6d885151196) (ReplayFast.packedGroup 6 0xf4c67780a1079a3772050c3d30b264b6c04e87030406370c9778e1d000233bc050813b015e170c2db85630d4e0b640b2933b246e01840008cef010e345405c80a90d1e1ec4368807d0402012c10c8da282cb0594704834b05b91a9e0b0888e87a70f4c000865b19ed0f4e2c98703040602cc05586a702ae0f4c9838665042220fc043800119c2340c66d8cdf19a201841f5803f0e9b02e495443d387a6164c2e185b705b21d34176875d1bae356415489c88e9b189c30d86251bde331c6db8d430552274c4e489db0e62277a353c5c30b6e0f4c16c859301420e3c10180b3015605943538211107e1be600086270c4a338466b8d031a2633f415488ca8d4f1a9c17688f10e991a9e6f78db71a860aa435343d38b2602841c78203016602ac0b083d30fde006c10886f88fdf02bc03e46f98c4e1be417689e91c6e1d762b189f08e9b189c5a98b4b0ac638da37ccdef1a4637a21e9c0011a06348c67e41838552032412c80610c4e1894176818b16962d5c0e684af11ae1b22078c0af000248dc67240a1810e080c09d9297110e4a8438180a11c3a370c04e8e1b25de0d7428a80f11a9203240c185631bba343c9838da3007e004c32c87b10d1e1c840549293017221120c1c5b71b86221c04e8e1b0a2a16fc29c8a5881e3370c443809d1c3614542db85bf0a72189c078935308f628fa050c5b70406221c2df8539016602ac2e186250142372c72592b50df2221c72592b50b6e16fc29c862502c2391c3208a5c8143080c44385b70b7e14e494b8087016602ac2e18a8305b20f4c0ab874d014207dc983820d0422084c0c1875d0fde37246a08d791a2e364c1ae80c9007e02e400988cd012d1fbe1548d3f0b2a07846ab475d93b21fbc4ec8595258d02862db85bf0a7202842ca875d1b9236dc6e982ed0ac62b0a3a6c5b70b7e14e46eb8d591c8616541548e610a2227621e9c203110e02cc05780ab0e9a23cc1e9869d04211be616c8d5105522d445d382ed0602379c37c8b5c8ebb0aa43ae82ed1a8502860508a9185da319a541c203110e02cc055816111e61d341e683d387a637a231fc25f079b20fc1084203879a024412f820285d70bac31f919492ef18944ef89c90602272a479c5b70b7e14e400086270c4a33846818cf51a26351467e48cd9ac21a1241fc0230d3b006c03c43cd8c4e189434e859310fe233441f83cd1c3a02742b184c3111f0e3c3138ad514810f362e185b705b2189c31282ed111e372c6a88e4b05520f345ab48d78eb21aa407e488f85da170c2db82d90c4e223c46b8bdd0556158c1548dd691af223c31386250986235a478c8d715a61a0c6d8834b1c2d235e23d92230552373a447c2ed0c4e18945a58b5308f6158c912483f919a164c2db85bf0a7220fc2db85930b7e14e4466887f0b861a7416c82ed111e372c6a88e4b256a0aa45a8488f919a164c447887e91ab272418289e08ebb0aa46a78d5905561d72466c59310fe170c2db869d05b2189c3128ddd1bce36dc6a18def055202841c784c30d4f189c3128de90d4e232e3208b96814337bc66386270b7e16dc30d86251bca14e40508b5117222e9c5d2873185d611f423a863f0abe156c8ca46e38b8616dc16c80010c4e338466b8cef1a2638aa34ec69d0b2621fc3718730907f20fc70e43cd8c820f32447c6270c4a130c3a6c2ed0c4a1d342b18bed0c82223a3a6c5b70b7e14e47218e5d08f616543a6487f9b2e002a41fcdc31c36027428a856314b11d3631382ed1b622f6c6eb85111cc11cc6000862719de33dc68182ed0ac62f749488d128dc7019c93781028d3b0004672806701010f4e6f785bf0b6e379429c80a1269904e605a80270205007e23d8e1080231e2c34e4001800248bc00f813900021894136832b057200446b2430b9ade4ce419f82d482731b8c185801f002200042e185b70c4a098c194832b067e4bec16a407187ce0f1c70d401f8022007c3718d66803f01c400880010c4e189409c83d300d24c24092874d003e189c8e48093002200043988001107e48bc008800100ba189c3128d631a764a046ba80bf07de02a4348879f0e4633241ab83671ad20eac1cb8431098635c241fc001199200bc081474d80d209bc72c401f8986007a1e6c4c31c8d04e609c83d326121b8c1e646c7865e05ca155c2ab1ab1191e6fe8dd90ac6381a1e9c0710dc60c2e0088e1e8273000491780710022358c00881ef0b1e35ca092d36f26b63762038c0110c8e00043138593024a359c04e808f027200bc038856307a63872038c12500e2097c6ee41258b260004092930904c248bc18541258022000431386c7024a024c8e4873187a635ac0178138824b1b1c2c98001245e00440008d6b079a01ac09246c78002189c31284c30b6e164c2df838f0a721c0c008800100ba189c312801f0d8e0f0c04983d3005e0d5c1b392191ad235d46b892af07560fbc320839911e61c8c3cf8691015202dc1ec8d068d8f164c000922f0d8d1b8e000922e8d8f16dc2df838f0a72004400086251aea357c6b883cd0c821454048825f11e202d21e6c0111b410c2e0088647000235d45ec8a928557158c6a140a19bde14546db407f8e3e19da038c0110002189c6b38ddd011e4a1c09c401f8296053c6aa8e151ae100460008627003e004405e80bf00e201fc6c18d7d011a0f6454180a103fa)) (q (ReplayFast.packedGroup 6 0x2a5466b8d13127233f2040c00119d218cc31386250486466c359404d80724c240348001009a339203ec0011a062a540ff407182a602d2023c03926124a0403480010c6602040788cef1c3a37cc6ee8071013a158c03e804b008e08fc32f89a880e337cc6c080c1027a00046779309024a189413783c700e2386c031835d01521a443cf87230b1a163c2848e2307320ea490f8e1881e318cc040835100724c24034800101e2049c67b40f180720204319835101e20596034804d80fa18c4023804d07c903c6984800119ca33a466d868f05da03c419783c719ea163c68083df175e0ea46794081807201a400080a1010233ba050c03900d20004050808119ed028601c85930142041e034808081434c246a6826100d200042d785bf1a0633941f5856305da21043d88789014233d42ca85811a0214240ea919d031e33cc2808cdf09da2f8a050c3eb000216542c0850d1a0101e604891928073028401c8d5f1ac6000466c81dd24e2357201cc0a10072370c6f9800119de01940ee807d0096368a01cc6270c4a00e48cd807880f711f423a919480f301ec0508001020e33dc7258e470c8201e40008cf724e205b2083c107007200040b281fb19fa01e6032809124e206fc03c41fb8b8616dc0fd41ff800233946898db119f907ee23d868323620b62083c0a10002041c67b8dcb1bfa49c40ee8daa82db36ac6fe86330c4a379c11f82ed1a61041e050832d00f60004313862502ca07ec0b68ce11b9e019423d864111a648dc083416d83f605b41968061020e1bdc98a92e4820f0fac0b680910ac2051c0438633030602c4059810724e2091c34e820e820f000467e92e70c8202a4349878b0e0a0c4415181070df107ee0b680011a0649c4102416d81220004674927102da06fe00d80471986083a0b6c001233233a20b2c16d014218cc01c807b0b8616dc0a982d902ca1be4938823f254505b603d85c30b6e05b40df82d90dee1be20dfc16d011a01ec050827300ce02d20b6c0392356059201cc07b014215840a380870c66170c2db862506a206fc05580b30072372c6fe8e4b1b0e018419780c10406391c0b082d91aa24bd41548b4516c60bb42bd8de716920a0201cc1bf016602ac31980a106a201ec0b68161007208340c1823303f635e496c8d7c83f7084c2e185b705b21a0c23a847d0ac2051c043861b03fe0cbc06092f5078a08142af855b05d633146a082a703f50bae0308280840b375c0ee8db483ff170c2db82d91b724cf44bb41fb8d0611d423e861b0c4a07fc97a40398b8616dc16c863306a215840fd80391af235ec6c78d3d05522a4201cc68308ea11f40a380870c36189419780c125ea0f14155805f01521a4c3c58705040a158c2af855b198e36dc1548039168a2d8c2f38d6c840b051c6eb8def05524c320fdc64726164cda0b6c63301420d4403d81fb1b7235f432b8e071c0201840b641bf8c6602841a8807b037e37f46c3832f0d2e080e72586250c8228220dfc0a100f606fc94881fa83ff157c2ad8b4505d62d8a0fdc0a100f618cc1a8862504060cbc0ff81fb00c222843208dce8407363c6918d8a83ff189c30d8625065e07ec1f5816d199a27f44f08a090e6228120fdc62707a639720dfc63306a236e46be86571c0e01840b68e2483070244319925d041905b62b08147010e189c312847b0c8230144bc816f02da12d40548b2b0ead03c60008d0319ca336c2b182ed128501ee05080f1012209ac10881910046006c0c1807b00024b9467041838046006c000807d19d103c60a380a10b8616dc31284b10166163428480f11b96379c0df815302ae0b646a881831c8d06fe0008cf7015e18cc1a881279b0e48dc0fd40f1896202bc093815302ae059407892370dc50596050816504061fba0b2c6330486170c2db82d90002189c6728dd91b6e37a46a1847b0552059453c4127896202bc05086330b8616dc1a883cd02c20b6409380f105da48dc0008ce119d2336c66b832f05522d12093c63301420d442e185b709621894059858d079a058416c86830a1215840a380870486163c36882ed0e2a06fc6bc81271a1906fe030818b037e07340f282a91aad06fe0c580610d921b143ac879f0d2a1b4c10281ff078a085c0df80a88e2b170c2db82d91b724cf44e446d19bb236dc0f28dec8d1f18cc121800119ca1c5467444b1814215840a3808700021d7467b8dcb1bce01840c582ed10721bdc6f38dfd0c66189c31282431a36085c05d8a8903fe2a3c36887b10d1e02a4258919b1c8d20e66f382ed1bfa18cc313862506a2361c19784c30c4e2ecc3128bbb156a391a0fdcde71bfa18cc0fd475d82f61d72101c2ed014215840a380870c66189c12186b30406085c05d8a8910722a2c23d83c51b9e02a40c593348d6700043138d130d6633423f7c2ed0c4e18948cd80010c6633a4700806508f649c411f8d9b1512086491b8d108ebb189c31284c307991c560008cdb024e3342353c69301510f3631980a106a20f3437b863304861a9c17687150eba11ec6c581271a3d1d763138bb315120cbc10b8d088e2b189c700847b13d11a9e3138dd91af637a419783d388f627f21e6c0010c4e33946748cdb1a260bb438a42038c66090c3138d111a3e11ec5448165a4e2197a050c001040602ac05980a119b2164c1e6887e8143080c05980ab0002) (q (ReplayFast.packedGroup 6 0x15a630f85688acf187c2b345658c3e1592241c621090511fe310847e89e7173c27944f58b9e13d2094c0870251080604482008257021c095412f810e04ba1ccc0630731025e04280968797022c1e5439780c60e5a1cec063073904b6043812c81fb017c07e40f780be03da07cc05f01f103ee02f80fa81eb017c07a43c981160f2204cc08501310a7e2e9829e853b174c14e42a18ba60a82209c5d1082510462e88410881f1744207429b8ba60a6a1e7c08b079d180e2e686028c87187432142f18c460bc2240c62109010bde31182f685eb188c17a42f38c460bca303c5cd0c0d10362e8840c8c8b187432244f78b9e13da277c5cf09dd13c62e784f08e0b1e9c3cb46ff8f4e1dda37cc7a70e8d1bce3d3876c8cc31edc33046db8f6e1b6a329c79f0ca51a6e3cf869a8ddf1ebc93f46e38f5e1cba370c7130e211b7e38986fe8daf1c4c37746d38e261b82367c7130d9d1b463b287628d931d943a846c58eca1d22361c7650e7d1ade3c887828d671e443bc46b18f221cb2352c7910edd19563e186548d431f0c3be469d8f861dca2b9c7070ae51a5e383878e8d2b1c1c3ad46938e0e1c72348c7590f191a3e3c587568d1b1e2c36146518f621942341c7b10e2d18be3df862e8ccb1ef431746618f6a18ba32fc7bb0c5d19763dc862e8b571e742d546598f3616aa32bc7990b5519563c985aa8ae71e1c2b940138cc2004a329c65d0025194632c80128c9f032402f922a8c8f01a4648463f8ba64b7230bc62124d5185630e92e28c27189437946118baa185a281c5d70a05074e03481d283b701a40ed41d780d2075a0eac06903a9076603481d884230244108420b8122082a106c091041908260488208841f024410745af8c4a19522bdc6250ca11586312864e8a0f189432945058baa1842210c5d908411236313848c891f189c24744918c4e1242245c6270915042603381088207019c08145018bae141a25ac5d70a09109e2ec842688471764211441f8bb2107a212c5d9084912c62ea8612895b175430a4133811e04ca09bc08f026d124e3138492874701ac1d1400b8786002a1e9c091131d0f360009288878f17cc8f243c586da46da1d2c06922fd0d8e0008d0286c3000467e4327800233ea188c00119ed0c2e0008cf485d7000467942ab800233a2153c00119c909ce0008ce0840b000466f42038002336a0ffc00119ad07ee0008cd2839b000466841bf800233620bbc00119dd05b60008d0082cb1bac3c886de824f0be411f41259a5a2bc2083c1532599027625784ad1a160c4a026c06b0749011e0ab84c0807f24cc35b401f8c720d32005c0390b8616dc0058e150615002e01c8625007e0c949968047001600e4131803f0742189c52080390c4a0cac0b1801e808f00e401f83a11aca00fc01c80470742189419286271bb60a1c4f481f91341011e01c82630c4a0cac0b183a1003d00fe01c82630b8616dc312803f05aa057c194932d007216dc2e1803f05aa057c948804d0072098c31285b70b8600fc16a815f06520274313804708f6206a023c0471bd1027601c85b70b8600fc16a815f243a098c05a407d8e0e1ce2023c28724a61fda01fc2a30072495c131808b0c4a0cfc9978329257602ac0b18047007e00e41318625067e0ca4057807d246e00e4131833f013a0a2203ec2a300fa00e41318625067e0ca40b180011a26189c520407d808e00e41318625067e0ca40b180ab24ae4cbc95d808b00fa00fe98386652466263c109801b2332000466c8cdb1a26337c66880c9007e02e404b812b0d0202a63d786b080fb00e41318625067e0ca403e8289015e48dc04ec63324e2091203ec001020d011e01c82630c4a0cfc1948163265e01f413a808b05fa189c30d8d411a7633043508d5524460fa41448213013a350c02382531806080464e8bdd0da61b5c17783310f3e1d6438586c50e6e1edc0e683cf0f2a17941b083630b5502760008039265e335c1318625067e0ca4055863e808f164c1554039808e03c404e80388143021405d821d007e025a023c03924f200e400080a1007200040b28047024e4c24092863306a200e404e808b1c2a000467492c119ae336c02f814b065e468466980c5021648bc0ae8cfd07d202a434686910f5e1e7c35e86a502ee03d407b82a3094a1a0a0b2c09d19ed049e01c8e150b8616dc16c8633008e0d4416e4081818a042c07a4047807249e40238039010200046778b3924f5041e67285930ac6340a040c04700d200e4040804704c24c240348039000233dc67285931a06041c67e86410ac6000470a8cd719b618944c8810b2342334a083c08f02ba02d2023c03924f2011a078c00119d9011e01c80470002028604e8cee808f00e470a85c30b6e0b64023809d80ca02060478627167d01f602f80611a81011e09181350002338467b8cdb00c2096404581410b26340c1f5856319ca4b3c98386650426337c66880b9007e2f4201cc0392612011c43f807d000233649388d6304de357495e81eb0a4635ca03ec04700724c24026c59310fd011e0238039000205946774047808e041c01c4047809a0bb4050804700724c2400086330c4e33a403e808101e22ecc13d8a8919da08fc0c7809c81e300048d44081807218cc1a6809d00364c24040808d0c6602740c78326813b00041e38cf504de01a431381d3057a) (ReplayFast.packedGroup 6 0x359e32f86b70ac91a8635086e49acb040c16c4d63937e243c0718a228273019c09c4d6180d2075401480b49abf161c2fb85609abb177c3004d598b4e0a7a6abc3771aab135c2774d538bf20c642834c9d82aa32726a8c5dd0c01353e8a48f310756454a6a6cef721be0eac8704d49a1a2438c2b190ea9a8b483414f48c99a0e088240ac0e1053d08864018221102a20ca309c5f70c2522ee10e8f7a905b06a427b4815905a205245bc8b71176129c4644d418be612c2416c0ab105a12f43ff82b11a1a350441084a51035350e1ae86629a831f54079903a9a7f02b401481d2905b0ac42ce882d0962127c049808d0056005c2ab838d07c934f614c85ca905b02ac049808f0b7617c426084928fef3304266422190421fdc3ff82210b3a1734311881b0faa125c8cb87a30cc215bc416422185621ffc2f185cd0c4602340488811093611443fd91f30f464834330863f0442086c7bd4d3b897a16ba69cc57505fa15ea698c5750af534960468017012200a40dd82449a47023404882429a3f13c468dc6a50dd5341e17c8d069a330a3414e4d1787d63622689c69125fd22c62eb863a90fb1e8c906863e8fbf135c27842b19a1a0ac400b91990ffe1f542ce881b0156203440a84bd104201d407984a51d691676049808f093a344a158c43705621ffa21bc7d50ff6038c40842b18126023c158859d092a126440187d50ff6206c149829d11e6123c37283f3102a128c3a185ef01e6110421b42b1804e005c0738d0d0122023c3ef887d10ae0a4c14e86e50de222c42f780f31a2e0ac22cec027002e039c056802903a646646868091011e200c3ea87fb05260a7437286ed0de21b0c68c8d1b0b3a39fc07988148b3b0a4c088811d1a2e0ac42ce840e9a373ea47418f950552078c7d7833f1f553466055817a9a2f3e641768f929a2b17bc8f74d1387f61242688c017005206d2687c08d01220912686c0ab004e0422447c88f0489342e35b85669a13005c01481ba951f2a3c2b34d07811a024493a4d058c461982681d1e30f8d340667e82b099ef1b5c67b4cfd8ce61eb2338c671081d2ec65d8840c99f718e41aa4cf78f5a180a67ac267032e0752679c26119d933be0ce819f0b9533b60c781d499d30fac1ae8515073933960648c9499c3022c1f486ee99bf02ec0608e6899b717943224cd982aa02d266bc19104151f063e087a099a7463c30144f589ae13d2668c2dd0959333e12682511fa9333623d83c88d13085c3444ccb80aa03aa344c0970d1234aa663c563079533160a280c90251330e131828899831b443324777808a1dda64ec09104d202d264dc26d03a5325602f8d048d6b03140a281290d6a03da648c0590065321e2718c678bf6172a619c24b030e08541004c1387de14341cc40d582b2035408440fb827e4a3c07d4c058936132c3af87610e7a1e94209840f075216743004c03a3ba1c325f2c4d509e12f7e1fa843b081d2f6e26a92ac8f931b443e440ef819e04ca074c0ef003203a25ecc5c5239d2f5e1fd841e86db0db40264bd18aae14125e1c6f30f012eee28285b90a052ece14686d705352ec63618664972f12741fd8420972315b44c74b6387f6109217ac30105e92d6e1fd8b57870a10925a9c4a9088a13322b4c65f0d6e15a25a5c38509692d2637e91dd25ed2d162548b3f8ebe132a59cc4e10065120e253848296571b0c3d591f295e317748f94ad584d20ca2569c7a323e52b0e0b784d09583138426f8032956b0fec2454a95850602d2549c58b01692a461848332844f1b4c1134a8f8d6e197a541c2fd066529863d9828f25920bda4f0cb5f0c01264614782f6931f022c044894092ef2d7c8f949438f4a47ca4a0c4d70ad124e613492d4926700640da48f3893e1242478c6b30cad1e460b98791012d0c4e176831291af01540dd48d391ae051446948d791ae40040a6906091af052c0a3814f2009234e0a48147207d23360ab80b4919700f402f80b9012e02049308680914340d41d8902e911f175c0dd407f80760eac1cc807f00ed221e4439129076a448a443c3ab075e449243fc021242921160ac80d5026521060a582a901e920e6099922d01ba122a3dfc7bf03011fbe0af81028f8718f426147bf809e03bc25085d90f751ef61b8836f0b951eee1a4863a8f73013c8e347b780ce057c05a47b5805a039a3d8c3450c751ebe8fe83308f4f00648cc479f892e1972038c06700e11e760b18322847708ec31d479b84c64bb23ccc163061d1e5e1ac83968f2b057c033830e8f27040c01791b682eb05d404c8791a5661afa3c7c69b0d091e3614782f08f1712842104789853648343c3c70b0661004e29280128f07175431d477d899210ac0ba894101ed1de637792548eef102c072477381ee1ad4095476f82c612f23b6c02303691d96250863a8ec706540de475d8caa1b923adc03d012d1d6632684c08d8b1b1432c475782be4b323a8c3e10c750dae1b2838c86d30dac1b485ca8e931bc437247478cca1b44265473f819a040a39cc6792566026216bd2ab0e010b3e16785bd05ad1b5694c8398861b1b549ab830c8013022c0044731810a2f42397c61d199d1cb604492f08e47018c974471d87d24a4a38bc61d23151c5602a91c4810304fc0404713810a2982053c623014d1c460008d128e0f01540da407780ba01da2b5c61f0ad5)))) (q (q (ReplayFast.packedGroup 6 0x1d3241ec0af00d2019c02d80211f8a3e5c7e68f61017e333c1f38035107a084c17c8731026605f40a2813f209920f60348fd51f9a02c4011820b1f86085c2b1883c9bc337840f18fe69bc337840f18fe09bc3145412d83ef0162008c1ae80050ac6082c0f18fd69bbb0cd44624ddb8222420a6eccdd9076e0eac8a84dd9a27e0ec48a34d979b26365a6bfc4ff1afd375e24f887e96af12845ab4dd38bba190a07dc2a904b203ea462c45b088623126c5c5f71b15373e6d683c89b970c049084dc986ba0f22672c14519c921fe057887e8faf01a40328f0100b63d6c3eb825b1b113716010801501cd370e05780650c4a189c6dcc4bf06c136d63d18daba41a0a6a6c7c1ad0c7d35f60d7857109ed35ee19a846c8f1f02643c780e49a8b096c1268f310b223c525e8c73d0ebe126c26648d98be212c2416c57110590d5617c828706a9226e0338065113522e62fa82db096122ae2c891ea91470fd42064789851a1e2244ac42d202901fe1ac807e90c3427c0f490d690b307740ef8f1c909f346c14d47d780d601947ad85151e950cd6427833510b21f7445587d70a0a01a40328f01002a008c2ca8d7c8faf1f5c0ef81e30a0a005401185950aae06ec85747d797a21f5a42cc84f11560cd45e88895015e05fc19a8065002a008c0dd88590fba21840ef81e103ba3d642ca8f1c90c3019c032901d1dde04448374859802a008c0dd88a5114621642238861035a2362452c06900ce01947809027022241e244ac84f1156351419a806900ce019400a80230a0a22543ee8f01204e155c0dd87d72142044483c834b03d243623ebc7d700d2005401181bb0fd206b485048a380d2019c03288a290b3005401181bb00d2019c03287e110b222f40d688a39dc2045480a4895912a1f763ee88a51172117445148a5888e112c45247dd8fce1f7422187e0915702bc4554895909e0cd40578065002a008c44a84c10be235ec2828d7d9e3a07746be8eee912b213c19a85d5015e005401184bd112a21cc17c81b4912b02bc2608d7b03c6077c857484f866a2254427886f00d243fc0f381e322f216548974895866a213c44a8d8e9b431a0c1bc4d8f90de019c034902903ce078c825859520652256427842d066a21bc034806b21f2079c0f191750b2a44aa437c06b00ce01947ab8eb5085a3d32427c3351a8a019445c8d8f1b423d5c42788950fc202bc032816f02fe3b72427c06700ca3ad416d87e110de044c42783411db9368619a8d451b1e368416d886f03920f1c45f4da1917222546d087e1015e019c0b7817f2021368619a8895117202bc0bf87e102de045484a4d8f80ce01a403290ff1e0640a408a87e09a8b0cd40328d451e5a0cd46a2806700d6455c8a7903b075e10b44514d45815e12b4455c5f1098121b679581131d510cd60578335098221b244dc89711363a3403380651153042c754489b80ce225c0328ed2912f225c08881171f35225e7d6810d2011224e010801501d521ce31391f090db1f4444b860f0042005440e887301ce21b2439c06900ce224c4399028912f1f44033881d112e40ec0889088912f01947964893822236aa436c06700ca3ad44368edc90e7019c0f3904a90db042c74b484f80ce019475a82a91e712076057817a900b17d425847db86621f2e37087ca8fb307747904761a3ba1d823b3c38508cd0cd66d084390c1e0cd416d806900ce1d9c6bd85970aea161c3ec807510da213c45488ab051a07242f684db0fb640ac86d8519021a07a46a287748fb702bc034806703de4084088817b1b611f666bd85970b0e1754034806700ca20143ed886d0fb23a8c07988a2900b02bc0348065002a008c7908f5d1e0a19340ee8ef1036a0be40bd83508fb701ac0348065002a008c2a388730fb23bd477e81eb07523b8477d81b507ba47023ecc06700ca079478f8ea70c9a0aa478b47678fb21f746bd85970b0e1fac0e48d8f0fc10cd619a88050fa205bc40e4335815e05fc2f8806b00d201943b3833511261f6c03a8ed91d9e3b7c288854d1136361c44b47679b6a1f9a19ac4cf0ece1b8419a4db580d601a403288a500ea3b647678edf0a22153446d8d8711b10cd603480651b723b7c83e8db503c60cd26dcc06900ca36e476781e5066a3b426dcc1ef1b620cd619a859305fa47aa6dbcecf03ca3b426dac06900ca35ac76f4db183ce07bc8394dab80d2019483d8edd03ce42626d1cfe51d16079c7e24da188ce17c425880af004200542c784a10ac212f41fd80e7026610941ea84909b371fac3ee83950fc1365e03480651dee434c0f4909c9b27078c0ef90aa9b1f01ac0348547072a43ea6c5c06b00d2161c29b4d8780d601a46c2c4dd0a69360e0ef90b69b03078c88a4d7f802a008c0dd46c58bd61b149054d7d8aae06ea6bdc5930b2a47ac2f8833f0961223e31b888e9af3006c0e94d758b8a17240d04d7186b20e9c1cb4d6f946211145234d6d803a009401580312302108a6b5d08103c641f235cc0c702551a262fc857a8b03094405d929c890f121c90a400da426074a002c3cb0b021a4439b400385da085c00281290006003434440058d7249b499986870e5a001404b4d1388f604ba344c24b0d1103f60a280c901f91dce0a280c902161dca34bc0630a2a022c2b1818b1a26080436c86970b01344e13e8d130b0135a61c580550969) (ReplayFast.packedGroup 6 0x22c1f3835d03861a8c420913b038a422c040813f1bba071c94e41c5815e37ea0e1c067207a01a487480b100b6194445f81c503864434942822b027e052c144908b068644ea0a6c14d086203da700d0df0b2a078c8894dfb868605f22c0c81d0b0137c611b876c8b0316040358df11bf641fc035806920ee079c2ca90929bf737c42c0806b00d2078c83b4df18b0203ec08b87d09baf375c31d4ddda51a031404081c50ca5370e0ef90ac8edb00543b6458180ca01ac0338eaf01f6160440e8ed9027e031408580f70d4601940358ed91b8600f40228e7707be3cfa6e1d2b300ca01ac0338eaf018a01a477e805b0fce39dc1ef8f3f07b2370c7a48f0f06b622fa6e1c015249a01a403580651dfa370c1178eed1b8b077478d4dc3802a4c4a45fc089031619423f3c0b901310086057802102651e3e01e80b90f1d16062c080fa8fcb473c3eec5c508491a5e1c28c048cdf164c299458180d601943ee8f4b08da0cd4251846700ce3abc07084a1103a3b6408587e7094a1f941fd848b07aa109207dc06b00ca03ec6f885810cde1a5c6e1806b00d2019c0328c011b8a3bec7568f47086214440f28f190b2614cc45f4dc59802019401080150752039c74c46978cde160407d806b00d2019c032805b01e233ac7938ef71d523c941f688db029a10c41ac858f0b2a35146a78f150a2a0e743948dc51ce60f841ec863b1e52377434b82351e153716042824d017619a26e1cdc51d2133a61268ce8916b128c057806700ca0094010862703fe332490c84310e2222d2674c2531e1119be03580690cde37ec67483b70cde01ac6e28dc31fe1376e10e809699d319bc2c0806b1b8a3faa602c4dd239d2316126874c8cdf19bc1d883ab0b0237c403388c5180a04446009044980b300440e908e918b019c81b881d1bb519be07d8581075619bc449c4310fc119be0338dc51f3d16066f88021002a19bc2c0483d80ce01940a1814d1d3d160603281fb112623b41ba80fb00ce16042188e7f076220f47d2458180ca07ec07d889311da0dd42c083b1107a16041f6806900ce3f4c7d283d507be05347f98f67118a33a460248c5816e022c0348fd30162016c011872125364acc94e871304a6084c1058fda8b0301941f680af00d2019c02d80211cfe3a1c46283d507be05347498e6306ba160474c85110e3a1c846bb83c908e211ec90a8e808b0301940348e8700b6163c2ca8e9b1d1633a494d85809bfb1eb430348939be2224c03580671f420194748881d0fa204447d84df79be63c9c1da913e9be70ebc1d38f249be337dc6f88df3075e37f46e281e31fc537f60348dc51f9d37de03580691bee37ee6e28fca9bef37c40358df71b8a3f7a6fbc1e31be737146f943ad875a0ecc79f4df380ca1f7474a4df180d601946e28df11d223a541d685951d3137c66e28df107620ebc2ca8ff89be301ac7f783b90b2a3fc26f7cdef22ca0ee48b34def876a0edc8b94de987560ec41d7916889ef15c40d782a11a3613da6f2c7c10cd537867a783a71e8d377600a924c999f17c428248ed804a00542ec85d7071915f62be82a691c3002c18840fb9b8a03ea449c41d1125236e79783a91e4921563d1920d1a3103ee42a806b00ca3a4407d88e090ab03ec0348855076223b47e98ffb1bca236c28a8c059bd23ff2476c8550756333c03281fb1079238603a87e690ab019419a87dd10a92316042808b1cc60f6c74948a58c0219543d0485f885a1f8207dc06501f60cd46ee8dc510ab11b474a47eb89ae15b427847d989ba140a2afc7d91e0914de043874c81f735ec07d853b0abe008c29b83af0fd6301430387a30f56483436884cb092a125c45281a31a6a0a8442f8bd710a9229603488a48fd714dc1d783ab01f6157c19a80690046231447687eb11c2229469ac4ff11ad23862c7916a918b01a4011855111ae229645281df03d2165486c48a5a142078c2ca90ae8fd70cd41d785150fe220744524537866a231407d806b00d243dc2ca81e3225103ee2af833501f61fac4708d35118a14da69ac3af1bca45e2470c7eb00d201ac2998335258623841d590f30b26078c89348e180d201ac29990fb0b26078c89647eb866a0ee41d8846d0a6f02bc035853722e103ee2af806b01f623841dc83b70fd634d440e90909a6b0cd403592c3103a42323f5c3b7066a01ac0338d352586410408887ea9a6b0ee4035806903ce43da3f5c7f10a861faa470c335118a01ac19a846d22e503ee19a83ab07620ebc07d846d22d103ee1d783b10abe0cd496180fb103a425a07dc3af066a157c96183b107be3e3c05b83d522ee0f9c0458069220245e403383ab11c202bc02d81110fd60e5428a80fb22f61d648b148e1a0924b0c822455f866a01a469a8de107560ec41d78fd31ff63fb41ea8ff307ce0d746f28def1ffa096c28a800511da156c2af8c050c0e22cc3d183850ed613bc4704def80d23f4c6f4c59303c63f926f3d20d0541379605785369bc334d403580691f96079c7f845379b161302299c5370b7214ca69acd3500d201ac7e58dc38b2a078c7ef4d359b860eac41e8ccf804a00542ec85d7071a34d241ec5950b1e01a441e8fc903c63f7241ec59507aa0f7c1ee863b107a37847b28ff5010a0fbc6674de181160f9c667cde1015e016c01082f9026605f40f18fab1ec63f9c7d3803504b6)) (q (ReplayFast.packedGroup 6 0x18ea4c8c99123ee18fa3e0c7c123e52d0e1ca85169523155c2814a6189b615dc2b5498f86ee472a058c0b10065215642a9182926b1d0436b8d1891db2a448c148db871223160d984b4917f1e9433548bd8b9a174458b48b58cc21e8c33548b38a863282053c301014d20262278451187d002600488088ad3173c2b448a182de23fa44dc5f10a0d224e2278451087630b243fc44f0876254a437c15102f915a630f856d0ad121963118a608ad3135c2b448618c3a17744bb485f96be181a420c2df1c1d20f630e881d8c3e2d0a3f9c45108a624d2002c3eb0009000e12780028efb050c3be4175817205d23f8cdb11ad50c4e12a8312846b023411a47e99bd237ba3f3c1491a251cb62b68d568907125c241472384aa1cb238ec2570e451c5e031871c8b03173438b4199833216023f0c03d0fcd13d62b684f48faf02fc66f471389362f7a057c0b70e2501ae3138137005e48b48da815b00710196057806500d60c2c3138625116a36e206ec15d01b908261338208844f0214044882b0fea089c41147d1810e02244c84785831e074a113c98f035e089c3c247cd86321a223e1c541035215c45f2476d84c207623a6c02d003206ea2c0c2b503ad12260c781d6890f171c29a43358b920b52187c5eb0bc2179c65e424d8bf6137429740dd81ba121a11ac065061d06e60c881b883ff0fec246418582ba03ba07dc5cb06d2019e272803280b71484026402390c2078c6e140218042264c0d689a48043069c0d489be802b1104223844d18a900260338065002a160400480210046207474f40238756008c033881d07ba4032010c00900ce019400a81ff0b0203ec010803707560ec419a81850c76019c034805b093e21fc1ee83d7204a41147b490032086165404283e7118a40b20c2c3e100470eac19a87cc804303ec00a806700ca0084732803d010a01a475180090b0202c402d8023030a0f7424f83d71d5a21fc75883a91d3a0f9c75b874d0b2a0844674418580ca019c66a876c80430054004806500ce33540ff8750801300542c080fb015e01a4033806500b620743e88375075601141d48ea31d3e061475b85950b1e3a9c75c80c1049a0fbc28a823500420f6474e8eb1018e04f4004847b1a2e11c43e18eb4846b019403380691d461654753824d1d3e03040c2863900b639941f2874d046a3a7441e887f09123ad23e8c81d00ce019400a858101f602c4034805b00461f447518e9f030a3ab41ef83d51cca3ac401e83e706ba1f9c34086e3079211c443f8e9d0e9a094c1088ea48fa30ec43e88067076201ac03487d72056077c0f1901f1be222823ebc06700d216546bf87d703be07a481047d780d2019c80a81e3202d1f460338069204a41142ca81e320591f3603380650edb07fc31d433580ce23b46a5423580ca019c0348ea300b61654753824d261e4acc6ed80971d42084c3b641858162019c0328023011202147528e65046a082a00ac0fb002a043419a40818942109200ac015030a03ec0408581066a042c23680650c1e20743f083a91dad0cd60c285810fa211b200ac1850102300400a402589320fdc2064015830a02042c080fb0fae1f340868015066a11b200ac025002a0e343f48d870c1a11aa3f4c06900ca1f843f48511103a3b3a3f4c8b301c6219219ac33508620e1445e854d0fc3019440e8ede8f9b16043e887cc8faf061423680fb021616043e8c89306691f360c287f108d6061421c858100d601a43f083851b3610c421987e90a6615242ba86010f42461c3218d8b0fe51e46321918923e505d601e817489a33304268470f827e030464a46a9836a12d21a1c5d90397175423241c7807a070e05c8790830b03ec0c2810d0fa1061607d81850b02043c42f41858b0206140e183930fc1070e0c2806501f620743e68edb00d23c042c0805b038e3d641d48f4307aa0f7c7a98e7906ba070a0e3c13f00d2019478080c5015e165478e824d01823254218886f0b1e130431e87d6838b1b44387418580ca03ec085881d1db5020607d80e10102207444d4081810207140c286a90d561a44394858100ca3c941ac88db00ce3aa40348ef7015e01ac2c78d451a9e0fbc28a8583073a18f421884c11e5906160328081039601a477b80671d5203ec06288411e4633ac07880af038e39cc0c283d70c760cf40be41c787c2071a0e5c065010216040e28df31e5603ec0338ea9018a3b4c09f80f7086235ea0e3c63b067a469a0c2c58100ca020479483e7011603ec0e28f25008a0d6446d80671d5203140348ef719d603c402d8095030a0f9431c8d450b2a375c78a8ec30176051498741c581f6019403380811d5203142c083df1ce600f41ea8f2906ba061435181c5028a00847614185810a01a40328ef70162016c01192b30ca222fc0c28f0b1dce082c109822b012e02ec78a41c58102019402d80fb00d23bdc0338ea907be39cc2c083d51e520f9c1ae81c31da6031407b842d08623cac7968335235a11941fd802111e5070e01e8085018a04fc3f380b90d0a1a0494686530dde072c07a40818b0201ac1d88081016e070c6ec83df1f15070e04080bf016e16041d5859522260f7c7c040818b020eac0358069010238046ec4081810216546bf8d96810316041d8808107aa4552040c581076203ec03490e903c644740ef90bf00ce40f4062803700b6) (q (ReplayFast.packedGroup 6 0x2f9a5fac1e903ba3bda432c5d310c9113e2278b7e92cf259c22a845117e925d618082f092a340ec4ba84af12d521fe43f895092f325e4893c4a512e544968698d931e2903ae02b80ea97970c141808b5497932f242578bcaa07b034406985ca9f17036416c4bd181c62f426dcc29705a132ae31f83011b712d36147828d16992ff643e866a97e740f42f44b3f894e2cfa4a4c1c91955251e301866b1f151e2617f8788917f22fc6e94945928e251422b843d1291251e5fe8bf10896251a4a2c94508822fca4afc45508c2257a494cab1157611044944fcd835e3f32640c5e51901448e26b8564a11712bc845511d81e640e2886d0770c2543e62fd8530a1e7187430f8c60a13f0c14198508b87f2475a83fc2dd09611b4e36982288b3f167c278406789c6019a79fc5e31e7d41ee1bf84249e7f135c2b68f3e8f8317743e0496980ea3b9a3efc56d0fbd117e222845f12d13cfe2a58f3ea0f315c42b68ad6a0ef161c6af90618f36165a826c6e30d012b4e2f18ad28fbf18048c787dea09717cc2aa84b0a08b12f444d504388ce333a820c2dd11b137661468dd8a07f06b453a5031821a40c281ed1f91c5d40ee25384a912d140de26b8566a06b06b481a4f618c3e3d82369c6d30ee140d67178d1b0fbd40b60d7902b909e1f7a814c4db1595342e32f84d71a1540960e485189507128c541889aa02b1ef40264e1d8b9e3872801c26f0019305e8e78059036925468018c17088e2542802d005184e11044aa46658c3e1992322d1f323121912808c0d902093f567ea917c90c317344304b3f892e2cfc23f500d82de1fda802c43d08ae25aa801c44308ba257a7fdc4670c31387e1fc84a523b1319e01680310809190e33087c50c85315613781d2983b128c2834bffa3a647ca5bbc5d709ba319a599c5450a9e3072227cb9d089e2dca4b3c96717fd2c5613d83308fe71fcc5878b33089e2c5a3f9cb150fe6116c5814b159612115458a496788b62fc2449cb7708aa2daa00acc5511263dec4b3801518a1315662a8e1f1ff531566268c55089230627fed1b70a652cbe24b8b2e9ff730e421e8c729feb038c7f44ff38bba178c2ef8ba6965f185c2528b3e95bf178c2f08ade96332c6459784a516452c6625484a7163124be22f8445125d217e2e6885e9fe33fc42268461184d3fc64aa844912d53fb62e991f49fd746d41f24e5d88ba39726eec3f30b5237727f3c28b05353f962dd84150a091f6e3ed86449fc3069c14d4fdfa36e14d26eecddd08493f760ca81b49fb7069c7174bd188762f427ebc4351fab1be43a74fcd8cd63f2e8c887a30b4e36aa2cfc59f109d335666a86069f93346c5f246a98ae21aa27e1ca530ae226a2631c4a718c503ee00480fa9f6315542c485331f5f09842cb4d59a3ba3562354c1af0d513ea62fd84e50b953e9e25784a718e53e86526849714853e7e4de849713753e6651e8497148d27862e689e09f2f17747c54f9389ba15448e74f8b8bbe29727bdc45b08be2412734c4db1cd126962b6856f13493abe2b68eae9ed312741fd8f6780b2015421246a98ba61aa27b2c56f0cc1314e7b28a1e989f313c6294d51a3a635427b2c49714413d8e182878899a715b46698d54989f11146274f61a3763552393c6910e4d103e071840e9e431b5c7904f53889e0ddc206470d8de61c327a6c059071919962b786649e9315dc2f2864295a70a3498c8ad29e8f12bc6364f3f83524642790c59f05353c7e24c849b14753c662288b989d5f15bc54b4e9b8b5a16c4297437386e646d2749ce4b0cc93a4625486429cd30e542a184491cd139e624d89d49cef126c5244e699cd247ca739c69d0f4139a63d486b30a2d399614685ed0ca9398623383c69687136c2bb8b42967314042818389167139760b784d09c971b447254e5988a22842725c4a90995391e2fd82d49c87155c71fc5f51c77119c2824bb18ba22ec271bc0e3120936d66da91829603126c4de4afb95f62c0271ac5490e5938ce2f885609c5f0a3414d4e2b834638921b9c031003a0dca714c4db0aee15925d9c5b30c751aa65d9862e86e70dcc1b386a8853f346c14f4afb8aee2bea712c4dd0aa2140a711c1ad17c932962fc850692ef174c4bb4bd189522f443894c7b98f63292710c56d0cc1387e21f8a2e9c3b187c26b856d1c3746ec2784db5851a36d26b3c61f09ae15b46b34e198b1e15822b4c56910c5385e25083d5083e0ff41fd91b49c2b4bdc14e828d169d383690786069c0f179c257872e9c031f242654dfb899a47443004c638952318a4a1c6fd0bba250a6f9c2f90f0537c606780e69bdf17342e78b3a9bd30f5420f48ed85fe23b20e2c1c5066d2cfe37a8b3e9bbb038414e4ddb851a0a7a6ecc0e3053918160718604928315b44a04c7b887631ea6cec2e71b3917a62f483050c89375e017801d01d5370e30f84db0bbe4c646ab4db9a3ee1e326d8c3010cd6479c3c64d9ba47e13ca6cbd2f7241e19aa239c26b08e5361e2fb85389aff46d41b98367239d067e0cf81910a0522fe45f87c69af747e4322467582b219d26b5cdb50c0d22d630e88b49aaf1e8c3014d4b8aa613746a54c058aa630126a7c60f1da5352e2f9852e9a8b1b9414d4d1783920aca689c0f323d1337e071891690ff114c43f4cd59bce1e8a637c4af18dd33060d68a5297bf00740dd4b5f8b5a) (ReplayFast.packedGroup 6 0x6b45fe50258bda4092954c5572532165a953d25d22c71db42cb4e0d81c238320afc2d105aa057c8b181029c1b4bdc21c8e0ca54723cc0c2848a8b3f06bc2cf52a184da0ae4006510d8aaa4432922c1ad0b3d436e1718354a16312841c2841e99fb0c1c2f18545216233f433550b1839249122afd0b10abe3bc2858d0db03c6077c85850dba14607a486d457d8c6608fc2be48d7831e235a7e6c5dd0ae23f3294fc5d90c4e127431d52999c661e6c8f54dd3894e374a8eac5e1094a475294ac057083d0bc6183829305e1304606780d309192ed6899851121b92d766088bb5060e2d72949c26b042148de2f681c9246d45be9078506a1fb128421350f5a2de43d428690fca2df1444287916ea52346dc00e9198a51f069c0d48b3a94cb299457181a714f529960d681a914c94a2e0258fdc9ef3078c7bc486d90da04740889038a03b4a2c08e901ca5173bbc0898ea0857f07640ea82bf24254a2677883af218d03de06480f6a07b40f40735287867618ea800c14120014a1603581bea50300d403b527f82ba04ca93ec161259906f602c8033070606f26bec2c9057a0d4a14fc29f1af949ee3e682208d171a4c3454a03949224440b78a02a4f3286c50884a7141d099e26e85530a05065e0cb826703a549de86681d901b202cc08452758be649be0ec80b3259949ae3d38104a4c712a448bc9fb02de2422157ca09149e05bc48b401385660abc02f8012a4bb09bc0ec4fcb81c2365a2cfcfcb0b36167a7e5cfcb0c052b4e2e98ad29a57161c29741bd80b206f2685c1cf03690abe15782b3029603da478c8f10a2d12ce25986a6861b0c5c1a942e98dae18fa0c6c2e9031a0c346954a8385f24c5a3fbcccf087219843fb870b1505228e2e78d0a88e710fc4518af0847314542879150845b08e4239822d0b6618d4246422d84d611cc106822d23e1433690981d6825700dc06380bd0256433403b4d7187da35c292cc3e706ba0e5a92ac0c7027a04aa927c33d0c75147628e924f056507fe24e81fea03b044480e5253a1ca0aa489b4c1d85fa3072927c42f0ca9340e2f38d030c29492e8ac914d0a224392924c2ff05e70a3c179524585260aba921c5750f214906086810b1dbd48fe311828f0ca948f69068623051e195433084951bb948e677b85151e4d19c63388600a46f0a4c17f82aea46b15b43b5877f17ca40dc0d181f7047d48be143859691471e8c39e88a2a45717ec44985c705b11f763ee84b4a45314b48944313828e0c4a911c10b2445448e2b69122a06f15b481b4f1f8c4a22c2629cf1f18a535562b68d54846b058c11a475b81721d6a5f6c61d17d92f5e24e8bd69bdf174c6f7522580be4a12911c13f234533960438ce48f93132c3e491fa89c7138c8db521d8be21584138889aa0c3357c2c386130aa24182908c6250c75099613288cca41f0c7418d80b4a4073fa4795810d207147f6046809307c945fe047809309213d0e3f48f4322fe3d628b8d17922e20ec47ab51f9851e0c0437451f589be0e0c8e751ef86022ba2058c0ad0161472e2e385b905a543369328678861f1774187452b8a56172a449c5fb0a69113e449844ea187430c8e590cca3d30fec1ff9214a3cf13840d88502a3cb4c248f18530833f067c10851e38b1208428ecc15124292eb65d68c14a3af091412384b50506138410851d3a1963d640ef9100a3a309141238283042135ee1808d7b0c7d30ae16085ca844b07e411248a98a8a30aa44bc8971da622a474646a183f245943508566841f0aac10781cca31f0a3c8e84bed8c46187c5f6510787060ff421250a9870a3e4a852c2150f193ece32090b29f0b0c048c748bba20622ec8524f7f81263eca7b7cf6f220e3e1410c90ae9edf3dbc10a821d1efd3dbe7b782172151474618082f2a3971904864457d855600e42be8204a38f02b414451c588ca45628ddc4c1091d46c60fc82f09f1344447c4821d216546a602c91cea34f02cc144420fa466012410b82a6832306441074c178b8e064c60b51679f462542807c15b242926460fc8990926700b44994fb386ce00ca5dfcfb3177e11545e64fb388a2459a7d1d00f1f663a540888fa2a347031407b51a1850e091a807d1971d66045c80751978216043476d517b850e08fc1a88fa784d208425a0cb4114e515f6919857c9993158c1004c8f999200e23f7c2d50fde0b42634cfa718d212a464748939126116c8bd46e98dd20a6a640cf2b2232078c87248bd8ba622f2187c30f1901465613681d4a32709c42c651258166130256dd12515b52eb65f782ff175946461808332a31f2c54601863ea3173d5c89781e321fd458684a9161065e44ba8bfc3a91e9545ee5b28b6b08a22dca680c5dd1a022bc28b5c5bb1fbd2f2e2fd91210b952ee65e58bb8a2d32c446da8b749fe30c045a34be197c212a45ea4d93806e01da002c5630009311e2a28c4692d3069c4b44bf597ea3b9c6c9909c9ef73dec7f8516788b62ef28b2c1a70c7d458e16a915581b2172a885d119217608548854b4195e607e45a05125997e07e45f75121852a44826e1c5cd1b852fd65fa9124a2430a5c01950eda2423cec0f190eca2933adc2188f4ea25309bc0ea46458bba191288dc4c1016616323c8c5dd0f2140ee8738f2d03c6446a5dccbb9060e2d8257ed0e52176077c7954afb95f62bf25f3cbeb0aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c01487268e2f13742c385f70e2e14ba3c3c5c50b7634aa3aac81109362082001c80d0a9e000a39ac4a1070a47f2393c1b51c491c8e25287468e2f4b7c7c946cd8056009c20246b98156024c04791ba8d1f07e4451466f83ce07bc7e24003805646dc00145858b9e359a261c5bd0b8e14ba249c2f90441000e00187d500ea2032243c0ab0903167425e447583ce07bc0f6909a87330f9c6a1432387f2120216bc88103f2233a07ec5111ea1000e00182d681371b3431f4003813603f429d824d09ba224c001853b0b260932001ca9f0bf602b4055808d004e0244047853b1f2638942c38d111a0e090c1948633106612c493482b50fae2ddc7f284371d1e3a2c7318e8900063a0207ec0fd015a02ac4648322865739bc1958e6b042a39c2195c21704323b9207ec8331006026c54f80ad0a760e64243847501fa0cac47544878122023c78792e31d8d0cae288832a88eb13742f985350f0a1f621ccc53b199e0e642e291cf082a119a1ccc0ab0126023c479904485af20a42a3880c855302b40558221064504be2de848681372a7c1cc812f01361fec23a92e10a1a144431e82a3015a023400b80910052023c29d88d903aa06ec7708ef31d7a39b4783818704320aa477c831305ae1c8a154c63d0576193475182a91e0511d60568017012200a4047853b11c623bc44488b9113a07540dd8867035a18fc75d8ee31dc2483417681e50f0d0e66097809b015a02ac29d839911de23d444488b90652227418080ad002e00a40ea81bb1df207847744399825e026c3fd853b0a22150405680ab00522394474888511720ca444c830103aa3be2097c09b0ff602ac0138017005204bc195851110ea1fb408481bb073203cc0f08ea0865702b42c680ad0052076c0498eff01220caa097c0ad0052076c0498091025e11d477f832b86563c1c28688ea88eb18f40558093004e024428888e310ea0e64084854d0fda03cc7528eb11d72094c1f3835d0ac616143938c1287331444460412f825e1444460851110ea02ac01381090fda03cc0f285931d4d04be01380ab015a00a40ed812f02123a8a097c0ad0052076c0498eff07ce0234736808f1d7a0244779863d00c602ac04180c9028a0aa4781864d1df2095417684bd08e204bc93686a70176164c77a42a9811e3af40a280931dfe0d741f3843108f612dc95a875481fb3434056802903b602442c680fd05520cac288887511ea0c1c444432b9de6158c78342a99e1a158c79e40fd815a00a40ed80931e6a3ac477f90f5055221d204dc493073203f404d82fd11ee1fec05680ab0a760cac23a88b9065111d6049808f11f62344463842d086610c47aa8ecb08ea1f2446e4493813623dc049808f0a76130c24985bb0b8a14d491d84b11065130e47b88ca81fb23dc05584c101f90e6647b84c281fb03f40558027020503f628487fb012600ac00b808f1d3a3ad4758847b07da05241ae83c90e661cd494d926d073a0e6435c8429075239fc7598ead083a0e3204dc8f70ff6024c048808f1e1221346868dcf1196234c04d8e9d1d4a3ad4758847b07da0d741e4847b05da1cd4936812c813714ec4268d0d1b9e1424048808f01363b2c78982ed04aa03f40498f5506ba0f9c0478ecb011a39ec03180ab0056005c29d839d073210b41d491711e8a0e3420e8e97119200f40bf85371db9026e28480930056005c048808f07da10c404d8ec91e220bb4337839d06b23d041c6859d116d19be04780931d9203f639092651989026e284808d011e1c5c3909265013619bc73382ed01921f9a04dc7170e4a1a3c292843107da052c048808f1d7e032423d80fd01360c1c25b466f8a121c5c94d83ed0296018c041808f04aa224494e80bb1d8234fc3374dcf8a12024c0478f351d8a232c75588911e71232e05584c091230d741f3847b1b9e1c5a426c5f30a7612c429d88b91196224442688850a9a21ea426c017005206ec048808f0602226473a884c9123005c01481bb0122023c474889110d639d60d68ed09197005c01481bb01223c340468e751dd2086415180ab004e005c0f08ef9057a05e47558ed51196039c7474f0990d2239400b80910052023c44681bb035a3ba4768cebb05da3b8a47bc8f70c25000e0a3800291ef14ec78488d911ee024c0488f0b1e52161c2b18f30813702440478ebf1d4a3c4c38b809b0fcd1f5e055808d1da239c40bf87d69da302ec05c817f1da13c2629d8587015a00a493985329cdf39bc771821d1e11130e05584c2a5c70bb4799523b815a02ac91d47fb802e00a40dd8eed0ff606b441252e18a82239296ec031005e0a6296dc46d17ad1f7625083850fb940d62b69034a5b327ac24d89e4a5af00bc200927f91e649fc24552d59452126c52652d18c5a49162a59244a59f126c51152cb93d212644f248c587162312963c4e103622d2a6d5cdab0b4e13ca07cc0c501f136662ca8d98a58717542ec80149b43368433c4cf7835a295a598c5e319ee38ba538cb31035229c295ec1ad034e2b127b0c5a705351d2e38f874a8b3f15c42cf4c7ba5661f8262dc14b234524a62b68f608fe717542ec87f30bae24a40d78c7b18b5202661b8809183525f62eb85d906d51166228845912f94aee51480e313894ade2c48596a56b35dc1e452b1a2fe12f24bcc95112f2260a957c5fb05b14ab60fc82f6a557) (ReplayFast.packedGroup 6 0x3eaa737cfb52482404a736c0db23be04ca735c28f1ccf06b472549ff93f2126c4ff455d8aba080205dc0bb0e61250e4a1918e9a87350c5784e6393ca038c481425984b209548684e5f85ce33aa72dcdb71495392648289f702de28423e0c3010f8139062de85b50b8617241634e058b8e16f42e185c919de47925c5c5e30bba2e2a64fcc69193d30662f28c189aa310f46a8412b827a04aa6f6c49b1ea5373e2f38e908e2f154438b43d187a24b5a6e4c5f524e908962b782249b17152c9554d738b8a39026b8cd8b0c252ad61f38dc88b6316c46e74a85894241ea107d25f041d0c3e05b9280824f0a1c09342d7885235c2156c63d061d019624e8ab4809305543138271150a163c03288cf000639240478d730c4a466c72d847b24ae3814319808d055a090c02482d71bd9392e2b6902a9c8310048b54e138bce422a707c56f2059362e6c590769baf043c8cb4dd585f2468261ac2951f5130c61b2836f084930966128c35095230c26e8c0552409362607380e900ae2f5a07bc14501ed1df6089877c866b16ec19a4641829e19046c44dcf8b72171c2df90149b8f09b40ec4db7922605bc5024db3a646091a3e4c4a90f9117be2a685ef072a13540e4851a823f03cc08f4da98aae22e26d1c1d519e613842814d9d8b2e48c496f85329b2b161c3e64d9181e6340a6b3c28726464682681c3070526340a6a8c49b1c9534561498d148f97179c1808d270f9647ea45ac5cd1169351e226911c9a870c248c84d3f8a8e072487d48eb85f223aa626c5531171306e2b685711535306626d85770a3117462e785d11835035e06b829892c34a4c120495f8892257a43fc87f200a30644b0844b189934ae250841e991b107464646678112199a3ded2dd0f7934062fa85550c26161c46c82b90a6133c620d80e899d70b4c16a826d1131338683a902302223bda66fc26d03b50996132850699b3178c5c3c5cd170d21860d68860999b188c14993188d1701041bc868b013121862e9865f0c5e1a9436b8860999315c40d7876b241a21867b084f0898f0c044308af10f821eb426386e12321331e43e8af0998b0c0430a477782321dda095c11702551c8e24b84430e4512ae22d84ab1aa132c6291925c84cb0d3c1a682650af53246099813702ba122a460c3eb1181323602b8dd707191d2e04a82171175118e016803116720e32025c22b00950e5e1f684c908520e5c3a5846297f70bfc1838bfa98cb0fa4666439981160e62627c0ab02f930ae17c929e9827033c8ec4be98a9631025eecc6919611abe0d686af05412ee62fb85f10ab12eb622889e08da71b4c2784ba389762d760b1861296a312843c148a38ada228a4bec38701011abe68d84f2823f181c08f86af0f5523ee017801d01cd116622c8c4e91ef31942548c8c91eb480c47a8f9b02363aa247ac115021e3a32477c5bb0b920b4a475c287069921b67ab8f5b0c823cda414c86d105123a68dc8fda91cb0c1c14980f3089a3402178c1f905e1238e0d18b4a91a711b421048d18b8e16e416848cf84e23362460c35b198d22de00a8fe8913b48840264899a4260752025c04b2621016e1b2805a8a57050c67045298a5214aa06cc29701b230aa449c0bd023a01da1b4c25719910b1e677821080d301a416385cb06d203648c084049123035c8aa475982c61d62447c08904aa4a72444c7bd236d22161b48c9091032d241794875962a300c7f046d58c3e1b52433cb5d17d20bfc5d3484d96ba0c141808b509053421c7698115201120865dc8bac9023460c5d147fb822a046c08e8f948e3b23f44ce80e313251b56310862317b9001632d80048a5b48a4296852f80620132002c005050e2132117c5951bd5001643a88110b2a164c2d885ad0daa142429786350bae46dc1e28031003a06ec6d28005045e0f92002cdb30c6e09146ca825707b236a41ad80048dab16543fd85930bae175414186d519e607546d78db3006201346d3850d11091b5640885950ff6164c1418287110248041158821009a219c71888291cbe37446f58e3d05460d641f7871d0a2a1b52433c5d70baa219c442cc450a9630f2440cdaf03ce3642408c595050e0f7c440822b102236ba43ac2870baa0b9c2ca81ed1c2521062ea884090cf219c28785111c81219e6ea850d1b8d20462ea81ed1b391fee43387fb102238c471383b10cb633c2408c7fb243e17542ec846510ea2042440c5d70c6e176412288211e9921d62ea85d9002a38e41d88cf8902333fc71e83af1ca51fee32d88670ff64b7c67847fb8ff60ee414388108ff7219c31b82831c6225f43fd801b00b2084412248678baa0a1c1738867076e384a433c2870cb621362ea82e719d520a62ea82df1c252086018801d111d20462ea85d905ce11bc70747fb80a625f2007c00f072d1fc63f890bf21d2077c79747f18fe2079c0f08ee68fe342740f68ef68fdb244451280e313811f9e3f387ed1ce2079473647ed83ce07bc7ba47e79f0e3de473e448582ba121491647d78fe236dc76f466f99be271a327c65b0869157e1a3925088eb368c23a8e9903c63f4a06dc0db026511d633781e51d0d10d62af864f08ea10d42af864f08ea3b923eac3051fe1193e2af81eb03da078477a443583ca3b820e2c3f9086904a60b781c50999032606486850d021a1c94680a90d1a193c6a381288e4f)) (q (ReplayFast.packedGroup 6 0x10924a9c9530a9225b25e3c16301692ebe31f8c031a4d2d6630e921a9613187c5f14ae9862e02d2551c4a9088a1e4248fd2cf148d18162ee8a69123e2a843028aa295bb3c4c5054a0f83462fca472c68f14311f7e0aa817a8d1f1a3c3ef89e3120a239450647df85c2286a3eac5c10ec91a3e1708b7516da1a3c5a346a9984a129c2578c268d1f362c56e45d18ba22d642e88bfb175d17465e382ff0faa2dd229ec7cd0b1e22e2170c5d105c2284c29e89e3142a26d450b85411cd514f66af84871eb50b8650c8a131e6a284c34782e1166a0c643098a17133628545ad853d0bbe12143ef468f85c223243478a130ba21aa44da899b1612167a354cc2b141d1a3e5098ae90d520b8459a87cd0aea3c0c4cd8a11142e125c3474b358f9a162c18c8d531a0e2cd2354cfab14263c0c4e6899b142226d424b86a895d32ba45094fab8c4a17447d582e09f7318947d5c2f90ec92e8e5d184bc9f530bec31d42e185c224127cec54518793e6e31287649ec307e481b42e185c228647c38a1285c337bc50989f7090a06047248a111ec217e41708f9588da421a7b0cf031e6a3d827c3d2d1136936266088d8892fb037c4be80329eff40747bf906f022a401a7bfd01d1d993de61478e0e85530c641548f449eeb46b42834ad39bba2b4a7b0c66109993ac624b91d49d5317142e48eb0966b233454145d18ba2282a4bbcd1b166917464bb85d114263cd47898f030cba1bcc4da880d1eb606b450a854117c900260048ea89d4b00247524ded801237b26e8c0091ba10996004826488c7002423140678012019a7adc009221922160048884919f00244674bcb80122f2a560c00915813d56004916e9ea700248304f5180124a627a3c009255106f600481bc9e8b00249074a9380122a4a7a0c0091efd3cf600491209673002459c4c9d8012327254ac0091529233600488cc8f3300243cc479b80121e6a79cc00923b502d600480b4806700240194c3980124602584c53b0a7a35c450a4977942625dc24d8b09187125de50680151432178479a8f0312ee26d2278c77520490ba626a81ad09e20ba43b84f358ada285a789c49b142134563788d1492af05bc4ab4b09a5a22c226a2c1ad09aa0a347328d449e23363c68d87c295d349145744f0f84224a4c134857a9e1b14ec6b84f0988a2217a781c61f142d2d6e4da81af14251d1624e8b5a890b1d142424eff86fe34aa448c1cf21f119c64488102889b0d641bc411f889a047a2d0c5990b4219c277ad0c91eae077c87f4ef385c60d4a745cfc51d16077c7dc4ee586320b625b1c49d16c53b8e8188fe29dbb077c8104ed589aa1aba051c0a300ed3b4623490869d97494c81c4ec9883a03aa65ac5f3095922961fa88a4988b07a47804c3f987e32d42a68c44987f151c2a08c3e8987171c2de85c30b9214d480184c29c8309a47204ec7a156183c85747e5870a12843f24ec58aea2fca1dec4d50a9a0ef23a4c74905653b06270818f0a052f0e5e1912294e34af45384ebf947628bc592c4af149d2c6e2b1911696332c6458d8b249d7b176400a8e529d7708547b54eb58fb20e325c5c5e117153aa68c084248e0310b4215912a8627051c18982ed0e024994096437d881601141be4ea58c4e172c6f6c403080200ca1dec6a50d621acc27983bd03be146a6d6c051037508060c58253040132e68a48f5c828b32e40a2813f0296413a65cccb9027a051c8054cb9a0023ffa504c15b01b5235646a8a0913e92cd626a81ad1d492c6e59a84af1635329e7a38ca690fb21f430047658bb21d922f4d183231217a2616d32905b123c62a0854b14b520ce0d4903e8473457411c90e8905f46f407b47459ef630e4223895a8e832ad46d69258890b3dec4b88c2d08ba31ca0c2c0dd030a121421046c58b7a171c2984659a0f22b3c2b78cb88b5706b46c785411f910bce50c82f314aa1d145148a37138a27cc2d5898f1d521d022d5c74525a90bce4e282f9140e28643a28a2913e628dc31c8a4d25aa20bc52d85471d7217ac2e98623051e3ab4521843d07ea1b1425183950b56196447886df1aa215d45318eb505e520be21e83f5105e20cc6f69061168a298a75cc4db14bd3ad62dd85609d63222429c4ea58a8213ca74ed0b10b8a2d2a3a2cea52152296c52689f3138a28dc50c8e9d14860fe425287449d4b27144f9828f14aa06b47528a5b14be150472542f3894612a42468a6302460bcc92482fd194a2772756c44307f212943624ea98dae363a752d0a914aa29344e289f3051e0be45038a37035a0a6c41986eb0dca1a948c38cc514c635c429d87eb14bd3a761c292da91c7281c526816f12291d1614786230ba6110c362920b09a613543a28a55241a238c31f47af85fe1ebc91b49298b9e24a2748c15d245937b6906873d0c7e37b40d18e2514a92f1e3ea8bc69d1f15142a78b0c9d1b177c2a2860286130c0418444cd8ebe1c2c0b784cd23fd3a260d68a3c983b151450a44cd983a13324b0c3df12c139fe74781151f39044e0898e7e86670234120430986660c243354d2f83aa33d4130824095ab0be46978ad49d0319bc5154e7b804e039a731c54b0a9e2fda19ac8ef04da0cd21b5c05909fe0daa46ac8d5141339ec5048307139524ae731892a9cfb4aec48a4ad595aa090273dc30105fe277a73ad18719b539c67da8e8303de) (q (ReplayFast.packedGroup 6 0xbe4143922f0b120f7c121818312750e2e2a78e590a760b3471292211f2601640da818f1ffa15d42a781a306ea000c7a9806915ba0e2c6da8b0508e62c421c5cbed0b9a276c4ca856f139226540fc8bb10b4a2a3a166c317101201a45c5853b0716152c2a78c4118522db42a18bf723e61eb437082cc8a8714ec9178575154630da1c5c0690a96153c5b68aa716162d6c6da431780063c32166c5e90aea309484f42b788c211544b141a1816612f2034c38b00d217e431281a10bae17fc001853b0c0a0b348f381b323ea073c79e80331872172c1a784fd11a203345b182b6839f1374001853b23ea473c7ef81cf07050b36302806903420e2c2fc853b1266305c2a182b7800601a40d08f53056e0e2c29d91f524e217e42ff846d1ef60c5c1738181059a254a18bc0031ea617e418c8d5323860c5a59cc3850a01150e24e8f1309fa150a302c38b03420e143024b338702473a595c5f9185a354a584c0b30ce1118e26e8d8506ca3f7a1c5c463000601a40d08f53063e17e431285d7071613f402c83811e7a172c560831f0bf214ec2838b09080a00b41a78f8a9613000c580c4b901690e2e18f800307162b0619080b487170c7c0018f530bf2141c29d8e0502c20e2a4b0c16105b1118e001806903423d4c74785ff08ca0684034896100063d4c29d84631666140c6538ac1019a0adc1738ff4958317fc001806903423d4c29d84e1069e171c2e285d711a1258629d80031ea6140c270834f0b8e0c7c2fc83191aa60b6461680ff0169256658089b691a317e43128ee51cbd0e2e00180b4863f0c7c2c5868887070e0c1c548a9870a473a302c53b0a01151619c863a871713741c58c268a8714ec8fa85d70006473c2e285bf0b722fca16ac0ff05a914c68f389610a01118e599854f087e22a21a7c1d522523eba168cb2b081907462fd858903a214c2166c2cd019a039c02a82d0862f000c29d8317239e016479e8e4905b10c5e2e38d7c85a3000c29d85010a060e2c56042858b8e322a034cf7b112201a42ff828505ce14ec0d08bd919e50b367958fe9022e421a160d271243e140215bc5450a9e2562142c069161214ec0d0889117b23dec2eb8d67050a331c15e82b7243e0c9c49d83dd0f62165c2c680b3020624cc21a42b797b23dec28091cf24e2171427085b11e862b7415b81b523562a0a15bcaf10f460b0415e82b70c3a173400c81b3185a2fa433086050ade285a142c53b034201a44488bd91ace311c18b828509fa3dec90f832700060e041c48f3d108a175c0748e491266057c08185bb059a05841a791570c7212347f492790a861fb2142c003034214ec623831707020e2479e8bd90a062ce423185b901fe0a1418a80b4850b0b4414281d4862f14048e784e11766234418b893302052f661c28bd92161359e0348b091ef622440d085d7000614ec6b38cc701d238141c08389243e3cf41938e071c920b642dd893b12660c9c1ea83dd24fe18ec3d884bb068e459c8c54e499d8244a491781b49c0f175c001853b0a06118c2e285b905b20afc142d129050a165a702c501239e171c2dc8d7d89c22ecc16c4d67988e000c29d8d6707020e2479e89530b72140c0da8ec115d20b3a6b3c501239e305c2dc895299e703a47f485450fd9331e0018ae9862a2ba2653c0030a76323e28083811671322e60b850298af12946564c4786aa000c29d8bffa45e233c475495385aa254c1694be9893e21142464bb3a25233cc2cb4b098a9e311a4a9cec1232901a62ff81a112a63e4c712805909ba17ec2eb80030a760e141c08465002a3f7c79e81cf24e23a9419384bb16ee01a40c08bff212a153c72449539f26389402c84dd0bf614ec1c2838108ca00547ef81cf24e20c9c0da893b85f20f74458492d95e21eb437087a30df60c0466390a51a4d22ce1808e068a93152445941a1834207b21a7c34d069e0b3c142807091a731dc650871318ad21b63118b088d5323bc44c4533994e322a0f6c54b0a9e3e720d0c1a101d21aa45f483170342234c0db8d95257221b42ff846d1ef6385c3c884bb0a66490c0f648d3862e0be43b288fb191d1e461fd849d254506863548be911a606844048d9510da2bc43d1920d0cb617fc237879102ae05847d1892d12764bdc31f8d63035e1c723c8c6a917d20c5c46981b7034220246ca886d15e21e8c90685ff08de196c193853b03da15d42c987910a66254c6b3849f02a6054447a848d068e2eca6b3c3510c723e8c4228d7d1ae612324a9c953125a24ec25492bd0c7d2fa6001853b1e724adc05a48d3834220243548d9510da14ec143922f05f215d432282fd1f5616d414a8e0517d106862ff81a109cb11b487e41a18d5217fc001853b09420e1c1bf83df1e7a359c0db81a11872234a0d0c4e50341359e17c8d66912317fc23641a1839e224403c81a09f572a0c7d5817b02a6073c9574fab850e48bc8f18be89e27176431383fb0b95398e470820e9b5b2fec0194c278bb230e45e54c2584ea165a601c31f01692ffe8d78fa312f1255e260815d09211aa62ff82e708da3dec4ab453390da153c35444e38a66138c2984be9847e36b412149578302421c731854b0a9e255c61b486d8a9e2fa20f6c86d03da430a5fdd295084120262ff854f0a962022496c92d0a9224c249fc5dd092e129c5ff493b9276152449f4bf39ba2) (ReplayFast.packedGroup 6 0x34cc69b4cf39b724ca41674cef834e2ff2132c3190bf2099260cc66b1ce630623aec4db0eb9337e85d8f2b03d2446266cc1a71661331e8cc87f0993317e464c4caf815602b46b09199086932b62c783ac994f127c9084c9f8b0e18944448d8698070c846014c99864203fc16c4c938046371477e4c8b85264ab2228c45110bd287e3128cef1e1d11462288b8687ef0fdc50e83f9143d32260d48c3e89e3150426b923509e11d163ab92cd02a62a0a1fbc3f707ea28b2004c7450011321e838901f02223bc262ec3951a7d31465d68350927b1884311893c92b70e544ad4b7b98a231741ca8c208edf38cc3b791ea85a717e416993290a0d076e0ed8cdf16f5320e311861f17d501e603c92330af531ce23780151f4531be93e850698d348b40ad815d0a0d318e56c8fea988f005c622c02b071a47f228cc4d50a310e2e1c58a2a88a3177c2f184508933267424c89a0982f05bc52647e98fd2305c74c4c4194620e5452841318262037a613c44b22992f9e5f38bee96f333645bc46438c3a190a404c809184d241e24d8906987f173c70d4c37995e12a46424c2f87a2127c35c8032985b499c6494c2989821232404c809193212946414c27901232b25eecc6917ba327c2528c888fc71f8c6a449818ade27824a9cff912a63d623f4ce6f022e04447d243ad9e861fa41d68980984b07244884c239d0a07747434c1fa08e04347fb4c1d8422090a60dc54d159d305e9208eb697e7138425a4bbd977a0d52242cbf309092ffe695873518712fde5d6835297e73dec4b84bf189420f925e5c4bb17950456872811520451cee6fb873a97d33bf41d38efa8a1f2fa4287851122a52fa6870850d21d503f607e8efd0a1a3c1a5e5d27922ad21665e588591dde078c8574bcba1b23114850405780ae0e325e1cbc303c63b8a5e1cfcf021a409a5decd0717fd2c6e1e288e081fb143c07e47e39636078c3f14b1ba2062c6c88f4bb197623c025d9d11522260eac78a4887910e078c5d8d0f1075643da5d6c0b302f52eae5e187ea93031fa46f04971930211742218970930326042258c728e772eac8a1469d8d3a1cea5d5cf2b07564532230c6cb03e9014676f8d4f1db500263ee8735070a12848838feb00a20024963924c88931184224896c974326ec24c89b680cf321c0338bca971717847344b7b84de15ea5bccf1916f11696513849b149510462d2841096cf1f741c292c703660022576c6f71ded272e2b7885e934b136c2bb9024907f16f49498e410af51f8e7948f310ac63c2a065c4db01950cde1ba8b6285cb1acc28d40139ef6004a12ac1b10969004e00989db0026060c2f186010f4648344e18e2f1a32068c0d680e11a5a1f74529411f835a38ba009c0130bfe0b940c089a51f29004e08f81830025066e3ee871c81970e5428d40138bfe0b940c0819b04aa032c0c085e30c021eb437087a3241a17fc1728e2f03463894009833703ba07a483a8ed306bf20fc0eb42b39c5e272c68c42558bc618043d1920d13663f6c4cc419b830217fc172819b0346095459880ca84ab066c0d185e30c021e8c9068e2f1365066e2ff82e51c4a2bb4074846f1fd21fb40e490e503ae0e943b6819b048206ae1ef84b4819722847ca40138bc618043d1920d1c5e06940d5828d0f421bc43d486b30c3e280c5b384db0392095428d82b301960d7c21787e300252d9e1468a0325f2345a576c5ff11db11b474e44eb83c6444208fc5ff05ca047c2ff8181144a3e5208fc18316ce047c2ff82e50306178c30087a30ed61fac0d6818111423b4208fc5e30c021e8c3b58d5506ea15b4906861f09d617fc1728181114223b447f88a1137203cc08f900901c249f45b1908915d612945764b679402060c2f186010f461dac3f581ad13652d960d681a914cd2d6e1d58f2e966738dc4da4ad387ea370a275ccd9092a13aa4e5c1a301c21f724d2c9a5139513ae6da837509d62b4a582c36f083d2c0e2e9923e83db07b461f455d84ae1572553c4451d610f4624f83d09547137c5994a8587fa2a12550c5d324792a3e30f8a8e8e471884391439980c60e62369c5710da5051e24d8bac8193051c0644a7f85f245ea113c543044d09861308da29147187c451474b84ea1d2a12ac5d31cc9063612a818c94f7396c2b68a259402243c0b78a46934b27540b78900914322844de49678b763aa24b1c3c50071254e0869048929b273c24c89d291ef39dc51248d18bc2178c5c14867931224dc182894c8d8b17242de800d0d8914ce6318532909b178c2ef8b9e8b6b213443344c38b6a130a166c5df0599202647b84a718dd11465cd845116f5190673c89ce8c0b0fc432045e98bd229ec2b68a7e8bd315bc2b88ba08b13306c7578c0a8a8726947e144558c3a187c5d542d18c3e15bc32e42cd8bc2178c5c241838a9e307429d81830d2e153c2a58a1283070b3403480031ea638940d1818305a2153c5f88c2316ca2c0c2c4828d0a863d8a168c2cd0a76060c71281a31f26000c7a9806905a2115421f8d9d12ce2d9c6178ec51609150e0f286e50de24732168c2cd1c4a068c7c9837500063d4c034854f15ba45a42ee8af105a21e8c2d4920d053626d21c5c49b149d060e1668e250346000c7a980690a9e060c1c58c2316ca307c55085430b132d947178b028a871b9496482f11779060e1668f930a76)))) (q (q (ReplayFast.packedGroup 6 0xa9c674857d03162b7c9108213041e09c43cc88cf0f6e0d8494192c107d20a02107c213054e0d8c2cb836909fe1b6417581bf80fa23020bbc27300c218cc31385bf0b6e189400e802f00620f0c8e48f41079a0bac1d483d902da07342ca858f010a0aac10783630a724b140bb85150b6a18141a8919b06c104d631386252612075c64d864703a60a9c284817700720aac059826f01120f0c9628363079a018c25f860506c1002e00e919901e206fc29d801d233200c4177827300160b045a3400b803a466401881bf0a760bbc13986270b7e16dc312847d07420f4c470800b02ee0a9c8e483cd0ba20bb429a8511050e04d40fc8aa888fb06fc00e919903ca0aaa177c647260a074a160c53b0b7e16dc0e081e50a6a2c6c15541bf8d1e00748cc86270c3618940178031058223940b6855503ae09cc5a38b0d16da2dc45ba8b6f0ada15dc2f283630b224c0c94982ab24320a9c0ee81bf05de2f6c5d5847d16d12c3600e91990062075c13981c9187a310c81a8b0c968f2d1c0e48bc0858328642ab82c102d91a3e4da89e30d1e060c31289cd143633f45fe8e2b1429352e3178f21170d2f460b78bd08e930a340e487491fb51e1626e85530be63f7c3c2826f236e352a229c49b01c6114c266829da41a1cf414e46a18ade1a82207c4a101d10a7614e85a9081d342e13d8164989701a47e646978bf613745518697239e0e247ef8d0b1d692fe60c188b4844b127c3c14165834e08940b291649617173c2e98b0a978b312c5fc830117892bd68f78af49baf0b742fa82e6992f12a43e541939e4643740f3913a826303fc09840d78326035a5b2cb65192e3d3c0f28efc992f07bc0f190fa96cb44b478d81e721ad14a6876852903de079c86a45299e2e079477c4523a4e2487c25a42bf84de0afc2948523056a130a57cc06301160f9c94e4a9794e205bc5b28af9034e2a5a3fbc16f0fed324e02c805323a12e567948f2d08f63b0a44acc9703922e52299c8950a6631f2633c1830bba2e1a1d6c04d075925de73b83a9076e3b6238fc9771b1d19c60b086708a4314841d1400fa4c21c7c21883ed001e0532616cc67032922562998c2c8e0344bc3809033085240ba011ce69004622540ee8c93085a3a8a44aceed085a3a82011c02303d2078c44a47fb82aa055c44d41139f461fec0898dd702323a7a089c7fb02263a0a73fd0c9225e077487f4e699cd210b480b8edd1d4d39e60f581ef1dd139de84683b11dad39d62c98f50984b30944804e739cfe046c0878eaa9cdf11d47378e73021e046c75381e51d4539ce5e18f0103ca3c72737c953021e046c75b4e6d832e1db41204e69992642b2477cdc724ba47aa038c0b500e205544774c1780ba018c7934b2b92ba26341ca897292b712142368181210e281c51b8c1712b62caa69bcd37216936160278d8482bf16ec0af4e65a1c20fb4873458180d2160272fc0610ccd396617e88ea95b7190c56d46678316094c3334e55a32a44a48f54e498c7208f41f24be5894e2f92647d1e7006606cc647425589c20952462c5c5118a30e2723c627093e37ca65fce5513c132f62bb856f0c852b6e65f8adb197a390626d8a8e9c6f17ec7c985511c4a118c02c8d0a9c370fec31385d91ed23f72703c219220938162d8919d239d37ee0ea8c6711310e061c083891e79334e2fd8cd29bef46348f44bdf8ae22f7a6acc1ad1c39099617c8264934735644d14919835a270a354c5f50baa1aa416741a9835206b448c4de191f630c2273c67109ce040a6eec8fb1509371625e8d5282bf17142e4815e9b6b15c46da4db98c3a3a4a6dac1af187d36761e292df07c936169268bf0986f30dc65f4bdf8c3a2f7a5edc5cf17b52f7e0d78bde9ab3126c4ce4bdf8b9e2f7a669ce47019a1fba657c15d098132263a68cca920f241c486433381220cca5efc65d1ab230fa5afc5b716bd2f366578e38951718fc5454adf80622f7a53fc571191110fe21f801284034ccc10049d58b3e271a396c5ff0ab110fe0c1872d087e176425089d5238236144ea843f094217648e0872d179a29fc26b861f19a60dd430187a3241a12842e78ddd26320a344ef4a7f93aa10fc25085d9238229fa4eacadf13a936264d881f9132536162f189de93ab2f344d78f3f132510fe5e6843f206a2f342b6861f0c82275478489ce95bf2f3481a89951ef2272221fcbcd0c3e135c56f89b1135e26dc4dc8293087d2f364e189db035a2cc253fc9c70e5b19ac3d1876b1b3a1fac0d1856d1b120be43bf85ff0b9e13a40938dd503ee25041e183e10d1e1cb453f87650072327486d4a7f8cd61e848c387a30c3a36d46c282f90bba189c31d85b3091649fc251802d23f629fc183816725b22f345df8dfa9b6b190445a4da385c623aa6cec9db138619ac3d1920d023d362633587a30ed613a401087eb1386167c4d44d8793aa125c4e94d8598a619825ffc02116612f962548a2c907f2f9473a87688c570e145ff419d833a20fa2d0c62b0b41326614b8c989afb0ff477f4d6780d639b24beca8512f935863108eac8c0b09743024b2b865a280a18cc319165535162e98d449a9f175475e47c98bce1f2269fc49d1b122e5a657c3ab1c592de600b8cae914b2de442f443f8b9a10fc4524d379dce0eac85b448f811e024c2474d198c46187c5e74d1787ea2c0a683c0e90c3e) (ReplayFast.packedGroup 6 0x43746de81811b82196c77b8153204604347e38cf10f76434c127919f21ce04ec08b8f77016e017404286810dde07bc1f890e90237163c87540e7a5be4382069c0e901ce034c20f4117806a41d40bd86f71dee01741ef90df006a41d46e0813b02a2055c0aa815320ae439c86e9023010e04347e387bf21a60f6405f824f21c60d6c1f48d8d18c903360668ec8822b439408a811b263e3f1a04ec6ad024100d601a804f8cb63bda01ac16700da045c6708fc7019a00d4027810519a60e8a027c06d02ce047487281171f8e338406680bd21c203a4203841d21be35341ac80e7009e1a2c7bb403580da059c08e90e505d2439c08b8fc719c2033405e8dbd1b8216f42e3812d1eee00d418982a3058a0a5476490df062e0d8c8708e6516120c448738143017a048c86e803521ce0174116836921a2096404e4369810a082c949821321d6025c12e92a486c7211482b8369078a438a18bc0cd1d9201b46a688fb236d0c4e0368167022e3f1c5528ce0845b0c5c82b90dd006a0214873805d06d21e5c871929b111e4a74868824f04ba434c11690ea825b01b40b381171f8e1ee4670409d85da021c04e82ed010e04b4189926d09650ba683a82e91ded0c5e76490de8623211482b405b876a0ee41d790df21d2016c87042e999c2045c9958fc6855731ac39b42a7827a04fc82b884520450a467608c5484e717c4719879d0af5099e91089330809091638687c28467069c7c2422980d2167a101c0691bc905fe3fd817e83eb0584260404992b201240fa891f15ba19042a690350b4907d6101849504524b5496c8c530c4e25646f989a303ea0e2c02486410b4a0bc437e91dd1fb508a6101849518a6189c45882f91346256496c81f50716060c67742038092080c00992d4840707d41c580490c8227fc1828959051a155c43a89a325b2080c13a85970aea283c2984203809219043c487af0346099c47b41f58eaa07d448f8f5311ee1254629862711622b742a380490c8207244ac85a509b617b496c8233072a146c3ba877b241a19cc7ed923713460be44ff41f592b21d54024843f25aa3d6c47b862d0b564b62024cc5303ea247c313849500921e0c96a92d112b107d66298627092a22c4024c959009214ec0348e3f25a901263aa820311ee08cc2f592d9048a247c56e85a5072a136c024863f0dd61b5c35987ad0a2e2d0c746857507163d1c96a4049840623dc122891f0b4a136c0fa89a304662b741ca82290bd6068c0ee80490a364b5435987a91d19091610188f725b218b41744233943a126c517422983ea268c96c828f0466080c47b8229034606b448f827325ee091437083311a4e0bf41c586890aea012456e85a525aa2e2c6e184091439091611481ad123e068c0fa89a30406091447b4273845206b448f81a303ea268c10188f70dae09163d68e8d25aa01262ab804884534b641198c530c7e2ebc906838b0e1617e419882fd0af6141c25c8755152507d6119820311ee09ec0d381f5123e13542a087c30da61dc436b8fe105420a4412241f5840623dc11981a704f62b742a382290d9607d403a89068453080c47b823315ba151c0d3827b0c5a1b6c90682291fc20a8414882450f5a3a3472192d4848b09ec37086cf162a34a40fa811702821e3c24d81748467080c4ff82f912b24b6414789a311ee3f8437586d70d4a1eb43e18e8d123e36a496a4203840627fc17c8959046636541c54233a5b2268c119891f189a4b540348cee84674b6414789a318964b5445c853b1c1e1692101c5a50466125462982031346256496c828f048a1ae4139891f035a392c2a68adc84e717ec31b84dd180a099c1c088db03623a92122c23312b24b641478245123e13746804245835a0c5c725423392b24b6414792d525a201a448f80151c5635aa101c233123e080c24d82450a9a2842122c49b12b2069c13d8cc90d9607d44868075142108ce1098e368407084c71b89590c5a247c9228e61145108062f9850483fb2ccc50540498082175c280820300920a1c59c81fd0a0616e410042039672140c2dc81fd05f20806233887f0a0a0b9c73e818322b107f659c80e90a0616e428087d91546010449d804d08ce21fc2828ff91fde0b9c0c1895a839b3f0474c81df1fa506ae47980bb9aea37b2024c63b07c6091a020c5bf11b6010428191cf07be46641ea80391cc62c7c07840418c62189c1098049261206ac0d8822b09fe08cc7d3929307ca1c0c1e191c924e20f3494b82eb250a0aac0e6836307de01041cd80ba8357012498486330b7e12d490f83df048e0f5447040498b7e18cc02481ab0489012631985d109fe189c31282130dce080c1ec9271233600e41759285054e0c441b080490cda0d6c63281fd04e61cdc2b182008407084c37383d924e200e494282a70556080c188858f027a03041b1866d0ac60fac72f82728ba3165412145b5893e22c2208c6c3082115f62e98d048a7302f43bc45359ac610fc73e40238046216223ec035007a3a621e9c44b24150e862548e011b9d0da61ad8c65209a0262177c62520290b0600d87b4850311c425d427188de22da107d0c1223e08747c64177836e04d46d7400b835a002a09ac00b251e06b4539400ba51e2b3a000c01d005e00ac01886250c4e00048cc800b026a09cc030817700720c4447083251f4e403c04582ab065a)) (q (ReplayFast.packedGroup 6 0x3bdc02d90e90076415c05e805d0276438c00383e90286022c01a92df21c2017c1ca804b0a724bfc25486910b1e160c875405fa43e00ec82b804b0276438c1ae8011243e3bdc02d90e9017a017400383e90286022c57c930f0cd24a6c6bb8695073a0f3c25b85770235012e0ac808f0095016e1d880e680773bdc05e80a11f8e00dc02e813b21c6001c1f48143011600d423d925524da02a434386a70d7a09240b9832d04f2434c2ca8289022a084c04b8f768023004482b808f00760564096813b21c6001c0508fc7006a017401b80bd00ee19dc295804b849202d201dc00701423f1c01a902300763bdc01b80bd00ee19dc00780e68077004409d90e305ae0482008c0070276438c0508fc708f604ac09640078276438c00383e721c2004496f90de8023017c09d90e3000e0f9c87083eb21d6004487280a11f8e00ec77b8037112619e4341840b06b60de201dd0e700be04ec871800707ce43841f590eb002243940508fc725be437c205803b02c20e8c8db85210c2200bc6b690e9184201a4084403b81423f1c872840b006a408c06281b88023439496f90df07660042003c03b21d6017c872800700b63bdc0a9803b21d6017c8728007074e0ecc87080118a4243a2003c03b21d6026486e805f21ca02847e380071dee00dc449867d0d1a04e2003c03b21d6026486e805f21ca439c09d90e301423f1c06080070192093c12c90d3054a012c0ae909d20ae031c2ca921f21d2437c276835b0eee0df4349869e800f017c87280a11f8e001c03190e125be437c20580108183030408640c9807643ac04c90dd028204ec871808b0dde1af406441398282032601a81ef021900ee04c90dd0282017c872813b21c6022c0508fc704ba00ec86f81bf1eee00f405c80c9025a017411640c98076437c02f90e5019204e477b40c9837e3ddc0508fc7017200ec86f809921ba09740a0813b21c6022c96f90e100c64c3c959927101921d6a116d227112506fe01d83df21bd00ee04c90dd04ba050402f90e50276438c04580a11f8e00d4205803b1dee06fc00381b98f1e06e2008c13b21c60d6c0508fc7008a00d41bc871b002203920dfc13b21c6022c02f90e5013243740a0825d00763bdc0508fc70dee3ddc05c8c7b261d00ee02e83b5017a489c01d409980be439409d90e301423f1c04c90df008a102c1ad81bf1dee0ed46d0803a837f02847e3805f21ca026486f840b21ce00d40df90eb046a1e647bb808f0f1e031c82b41bf81423f1c04c90df008a439c0b1839f21a2095c0df879b011e023482b8f770f9e14da0dfc13b21c643442b190df21a649c484e8c33037e1b6204cc12d00be439404c8139875e039a04cc3df01323dda02fc05f21ce04ec87182e921c20f9c031808b01423f1c09c90df1a9a0ea415390e90b2a163c86990eb0182094498792b30fc206e637b8f768273439c02f813b21c60ba4870835d07ce02847e383dd07be3ddc3f086810dc60f2c90f813b1b7a370477b83b121d216542c7863b17ea352402c84ff046206e202fd0e701423f1c01a805f02723bdc01b80bd00ee19e495983df045904e690f805f80be03d605c80bd15da3dda02fc13b21c60ba487083e706ba437c1ab86bf0d4602847e38063011600d4153930f049204e481180c501ea017c0468bc721ba0c0c0b9405f806a02847e390df008a04ec87182e921c20f9c1ae83570cf201dc77b806301160a9c98782490272408c7bb82d7101a017a09cc16102710d5e3418d7701423f1c022813b21c60f241bd847109d20b8425d42e981420ba218bc95709750ba68db83a305d2127c618904b08c904ee1e283d91eee02847e383d521be011401a865b1dee353409d431388e246d2188c14d08621aac39487968193026484e821d21a6084c2ca90e9243e3bdc1d890e1233a38940104099862204b202fc05f01423f1c01e8035013214dc0648249178e4372188c0a11f8e00f401a813a85d32e8c1d142d781423f1c01e80352046031409f82d705d21a6c07287e102ea1a0421d86e3165e2ad494890e085d302847e386850fc10b5e0508fc7058b488c63d86a2845b1f847bb41ef81821b1a01dc03b1125054e90f90de82a343ac12890d282770c3c05b873882430f7c7bb41158dce1fc2050c0e90142045487092df1b7a370469585bb0b92222208ecbdd087e14ca08ac0a11afa439408e90df17ae045208ec11d20ea02848728407006a0f541c290e306ba048490f8ef7075e0b841cb81f521cd04861ea90e3070a047483a80a121ca101c8118121075e04b690f8ef6824310b41ae803505c20e5c92c874121ce1c9423884bf0a4a057407b9056823b028408e838521ca00d490f8ef7075e05ec170815102ae25740ff895121cd0476872803521be2f5c8d68c13263e439c82b9023085620bc16b40a1880e00d46e092b9083a3bdc86f803b0142045c8708d4d089a1a4c33f830f00ee3ddc05f87bf21a5045e6ee91b68143437c95c8ef720ea02841db8d4d21d211b42aa83a2822b46dc87083a7141a10b421490232386439a050c0bd007600d403b86790d0611341bc90e106ae46da01ac03520ea196c77b80a1022904362c990d28143196c77b803520ea05ec0a99023021a3f1c0aa8181175a045c7bb8dbd1b8223ac67887bb21a6047405780a1042e427466b90d0823b00d483a817b02aa) (q (ReplayFast.packedGroup 6 0x243a181c4a7121617740c18d570952128c0c1877f06060c3c2ee861f170e012447e8903122201940fc83c32152250448743038952128c0c18303061f15bc49043038bba187c7148b87078601940244245848a2c52174c1ad05421abc20886ec8077155c45c803a85af15b463342cb8ed606b46d542c7870a13920bac97702e90aae2dc88a8854b36a42ab82a4854f155c6d48467054b2ce43f2803b052324cc93442898ec218fa12cc5b304b109e665882908263100c098426b891239b20dfc735037d09962fb8c9e839f17ec0e742598b82259a10fc3a3229904a622385d3092e1294266900d0252483410f863e84af14041c28e42849f17346a5424b80d219aa11dc949173900ee9178bbd050e0be42eb804100760b8c6f991cf07c217142dc824304d60b1a11cc2db04c908d6024865c80c715540318e248463270c30f8e20845b175c8e042019ec234e48d841ef9546323a0dfc4a116cd06e60d6827b199211820c4c3770779061e1d58e3082eb424c84783ab1dbd05ce7ea8e1e82c302ac6e288c882bb332447f4159a34a0d0444d40d397b23a741c284fb084e35a40694157952612e47aa4153846e165a0a8c55304010536083875706a1052e0fe87ed072a242209dd1a90a0504e62b78bf8825b49ec8e34115913a0452095c499174233644a6412189b61a8208dc5e110f90456026919d06e212d2086cfb3217904262bb820e81f302b42c640f78b1e01ea07ac4eb1e45039e2f28cbc81cb143c11c40dd87aa23ca064ce4305cd03064198ad1034e2cf2017c1a9005d02fe00b859d188902f66be8dac816f0b2c44c40a98eae31ba053c183154d029618f8ac10d11028e7a291ea814307240034099946e0e5450c40979f7e3f440ef8e9680ff171427e842480fb3cc40f1911e80f748e47984077a54e428a036c3a50eda08fa031caa30f09017e2a6903480b717cc2aa907e809f16e483f404b9af60a3c65580a7175e0c042bb857f0dd204f413f866680870c042c0403b808224ea01bc5d311d100d606a927d20221232017c923034e24c2008ca5b1042004200eca5b0fda11647f44011976a44ea007c92b0541001e0039075001e0074008400f801e46dc1b783a3005e437c32d8ef701420edc1da90e921ca0204025401d801e46dc00e80a11f8e196c77b80351b7a370401b8d93061e02fc7bb90d307c208ec9264037941a04ec87183e9005e437c1ad80a11f8e196c77b8037006a19dc33c86e30d060dec1e484e9095e0b844ae402fa5be003e00390752356438400390752046003c2188011a33e439a007c00f0276438c87080110d4635dc55a8471005e439c23d9057000e00ec83a402fa1c204ec871835d07ce408c017839d00221a8c6bb8ab508e21424003907502ae010c15290d1008a43740278e9120ad013e0508fc7006a0bb435a40458c9a464a021d0e10276438c1ae83e7204600bc1ce80110d4635dc1e584db156a003c0508fc7018a018c0458dbb1b7e43ac289855b24e2427402186510312011403d9056808b04ec871800720ea35dc55a847100771e9c8ec40118276438c870902306ba0f9c00780a11f8e0314031800720ea022c01a80f9029a03dc62d82a321ce415c86e9271213a010c00883cb0e66194c0c38c9d21a100460478799027636f4008402f81423f1c062813b21c60d741f380351b7a1c843928d770a4a0f2c07c814d01ee316c15190e720ae437404787990023352406e89390c96287a007d02321c204ec87180a11f8e00d477b8037005e00440079258802300bc0088ef7204604ec87190e107ce0ec487480a11f8e031400390750276438c04580351b7a37041ef83dd00763ddc05b8c9519ca052c82b90dd249e21ba017c0111dee408c09d90e321c20f9c00390750862439c0ab802f072a0ec48d684c121d211c431e858f00762ad415590ea805f438400390750276438c01a91ad08e20f7c55a8f770e6619ec187401181423f1c77b80372046031409d90e321c20d741f3800720ea00d486f8d4d0622439c0ab91ad098211c455a87330e320dec27482e0801f1c9439485250cfe028c8d14007800e050c0508fc7006a016c036800f1eee1f840ba868525661294946805f2446438481181590f25003e008802f21c2003c37b8d4c805f00bc02d400f801e02847e3801121be011400381430276438c01a80f515f219ec027406d80b604ec871801121be0d6c0508fc7000e0fa40368f77005e438495a805e809f01dc027402f827600ba036c35b0fc241341e4402fa36e0dbc01783e11921017e007813b21c6001c1f481430116018c07a930e80b704ec871801121be0d6c00380a11f8e415c23d92550d7601f4632404b8aaa1192007c04f0022437c00783b70095003e008806d00be028486f8007001e43848db8a8508cd003e01a80a11f8e011405280770cee04ec87183e9071e01fc007902300b6434c2c9850f0095017e77b90df000e00d487284c9076a255202dc24f0496094486e90d121d602443ca404ba1d200ee2ca858f02a10046003814301423f1c01a80112046031401d92230d464a3434c86c1009602943be817321ca487c77b803701ca09e420390d308de16547fd404b800e0044811803b01423f1c062813b21c60fa40a1808b006a325405e812c807710c40734011a43e00ec82b801108e219d2008c011243e) (ReplayFast.packedGroup 6 0x391c05e805f004612ec8cf82871e8a0d42011c2f9003e481c04b81511776182c43f802300da06260838ef512f2202493c839500ea02a61d18f4a8047041c00f92070152226c1d188ef067e008a04bd20703d617cc04b8d6303f615043f640978be617c417c9207043e06240d6876d0a66025a0f5c01f240e141429d823f113638cc19f8cb103f607aa11fc53b240e07ec10f81ad0a6621fc7fb421f820e3efc7de89790882111c51041fb9ac6046481a8d32817b03a402fc21f0582017c31580551d39017e10f82c1020e481c55284a1041e35f438a823f00be2b946f98f7f034e2994689899a80bf087c38a8107240e241405e81ad005e24dc17c805f03f508fe083801f240e0d2c5d681d3236e008a05ec01f0582041c9038aa50942083c6be82b1017a16ec28291b7078e16540eb8022817b007c250820f040a041c9038aa50baa34ac05e80d1047e1ec401183c703ad08fe2ea919d0be6147c282421f8942109c2108fe50a7617046f9838506ea481c00f901107e62e5c107821f068e044c481893d005e18fc37586a5047e243c6a2882d078e249211fc937105a246a10fc4a10faa108202fc44b088625ec02f897e83f71d9495c832680a70e340298246820f0f1c083418983d60e9411f41199202273c07189ae821f0a1c0db410792122834519920700ea06244e881c90cb60384903810703ae07640168105043d041e7808119021e3b3c0838ea28313283403a8a330a8e007c903865b03f623ec02682c103ae06240e489d083130b040748a0d03123c147808d3508ba3b844de8e9d248d07ee03a85470baa3a540fd8e9908ba182c5c081c91d0e076493b821f975a044a107d21f2572109a086c6f724e2091a01bc1ad219d007e65a9207021a007c01b9207014226ba086cdc703b21db45fb401f841e12b42dd8cb50c32481c2ab801f10fe108c20f810d0e2a18e41a681098b2a2fd200fc1090c32155c107801f196a46940d6821f17963fa485d8bd71911087e7f492b907461cea084c6190aae284c01b8cb5240e04245c18937072a112c10f4109841e00dc25685bb196a481c0e48109000e21fc1a68639083d083e30c8557041e284c65a919d243e00dc1b788eb0fbe0d521b7c1b706de25b44b48ab686df06dc1ca8c27005e42da107c03709aa0dd400f86190a761aba0c4cbb117d20ed41d790ee821b4ae421140378c32155c25685bb041e0dbc0c4801f196a18648d29207021a084c0db8037174e32dc060828d0ae2367c7f640378c3a14ec5ef8b9f006e15bc659436f892a107c024429f97ae0122086c1890c3214ec65a91a5240e04345c28ba7173e2e6c53e81ad174a1fac3b491871cb21852086c189003e186429d8cb506de06b46ed86eb0d4a1fac654818906de186429d81ad003e376c37586a50fd632d48d2837106f2111c4c6818906de06b430c853b003e379c3e28ddb0dda1b0c37586a50fd60de4389820f196a12b430a8dcf05fa23ac0db8aaf053e04321bcccb518fd0dc685d874d003e49a47f4436f8312083c00f84ad196a46946508c77196e12a41b7915723662f5c49a88d286df31dc650844314250a7e5eb91b2841f062400f86190a7632d49038375041e155c14f81b706de2b2c55c8aa9035a110c85d436f8312083c30c8557036e481c65a853b003e0dd414f81a709ee284c85d844318ed0a7e5cd8ca1158e0a340d7829e841f0be425685b707ba1e0a0c4ccb51381007e0c4801f196a1fb20c4c4ad01c20dc200fc4ad01c216ec3c5801f031232d48d29207041e072400383a50912075c3b6834d00360be44fa924d156622ec0fc8c60841f007c0c48cb50c32481c0508cb11b8e12240eb876d069a006c17c924d06de15dc89e820f060e2a1a1b7c12513520c1c7c4434d9b8e1db41a64109996a481c0e480070912075c3b6801b2332337a00fc01f234a19ba00fc189095a0dbc00f88ff088203cc0508dc92071007e2038189095a18642db8cb5240e175407181c9000e32c46e3848903ae1db400d801f237e493448981090e390dbe4dc80e3121106261b780e1095a16ec3c5818886e316ec3c54189a40e273c30c855706e2187425685db196a481c2e989d913a2275c4e683f509aa0e5421e81890cae0a3c4e44371a34a481c4ef436fa40e26ba1b4c489009a0a1c4438eb31eae10c47a543639bc246da1adc2e717e90d6622482e086af4bdc4f543419bba318a188c4a5148907ae7458c2303d2078c7db41e58ebe2b0a0f0c1e503c241cc0f5907c83c307840ee908083cb419c83281e520e10c3e31f89ea8607110c6dc42f19386060c3f542c795462b7a0cdc4d51b6905762828dd70c31047e0348602803b135408f81ad0a82347a007c3030ada243c00782c71205003e0c182f1241a0574181856d033617fc18782e7001e068c712846f002a196c00e400f801e23fa187c04111fe060c2ff82f90eca0c3c0d1800f97fa003a187c2f900821d9414381270cb611bc00a930910b1066e47f8923123a18fc6cb81a301c2066a00ec5ff01d2060c57e801d03823062181c183061e19ac3d082f10ed6135c27783750bba23fc1818902861f0bc447f89030afa012448782c791fe060c2ff8fcb058d0c0e2be8aa100910bc62ee81831aad057637d890305e2240430f85cd0ade198402482130306092c3d0918706063d2448890a902ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3a1b4c08324490d7e041866886af020c987435181061bba1a5c89712290cfe8a38b5b22a10c9e1c38c38816302c40ea4315a38e10d2188c1a713210c3e2f7869d131d0bde5ae8d5e85eb1fec18e8a82858f206c7ad89bb147e29042b685ab13d10ac62f885870aaa138a14ec8c9016909ee00f8cd0849b3d2c3078f4e849701d42a683c105961caa123c58b048d067e8f3819f2526091e14185968477180c3d1920d0c7e27a211cc0e30539087610b821d214d08ae66585d91ba108a645d874b043242aa111cf051e9e14547af410d937a2d34086421f89723ce2050ca5b112a08ec25280a11711047e8ad8511229d041e2a08e2281170b9c044c0e90302238c083408797b203a2042cbad1199020e0418085030620ac08f8b908107022c0438089010623e410f8085065a004c12587a30df60bd4445408b810a060c045811f8f021e940b9408b810a087c19680130106088c41380870112022c2cd85a7023e1e8c90686fb045238940d182f70536212a114c21f0112239c4ba88828117021410f832d0026020c1118827011602242b585750452239c11587a3049508ae10f808701121bec17a88828453021410f832d002615447c992df0499088e045808914c220d2041c085043e0cb4009808304461e8c37d877f0472209c114822b047f15d4052422b81160224115423984461e8c37d80831ea608e210fc21f010a08fc1258247115e461446f423f810a09ec2f185dd047d09ee10f80850306180a123c08500d2087c4038d951ef63574413423f843e0214041843f10f221c47a98e8d104d08e643187d11105087e10f88008457136c2b5421f8f461bec10f422993861f44445422781d2176481e4223810a07f60c181739ef6181a042c1fd010a02243fa8229101e1fe40b981a704461b748ee8227054105ce0b9880703fa09ec3fa42298ff208a440c817303fa0bec94f4229903e174c0fe87f5010e022c24b8229106a120c3648665105508a6418808301163d6c413880b102612948be83f90bd60e542218fd6843f1f443fc41fd90021fe410f81fd101e089e07187d283fb1fe410f80e10fa21bf48ee81bf1b1e208a0b9c81f03fa20c440c81730116089c8be8812844f1d4c36f87d1100105ce043808b11fe216c42883f9094a185c0b9874f10921be416d83d32096209a10fcb490fa107f60fe821f106108962c88352843f207c4008627043e089411484951be6089c3fc4229811602241148569138508a6043808910c90896153801e843f087c47c856f1c8e211a10fce470c5a007c21c821f0ade270c3e886fb168a230a10fc62d003e10e441b87d10df62d1441d41fd90621fe40fe88010fa20a3c37e91dd1fc107f604187f505f208e494f87fd101e1f4c4008dd923ee1f420f5c7a1230e331451941e7887e01a40f581e713a907ae21f824b0f461dac625821309d207aa0fdc4c7098a372a0f5c02105e1079e0f3854b0b3d079e2a581e703d615c40fd885f0c3e270a0fdc213092a01242ec82fb2421079e49781e683d710fc034859f0f9a15d44e18f7b0c0e1e8c3bf8f611361079e21f8229137906ee18a8bf68313005c73d4159893e47020a8c357137905361158fa718a20842087d27102d901867b381ba809701845318a0713e627142f2804a821b0a6c4de410b914226ca083ce7d1f59034e00c802d1ab5025e18789bc80db13542a08a7e80bf45cc87b81e71e95008e75f84a90621007e32d9207003e49f401188ff00be467c089405f881e008c47f9207003e017c03681b724fa467c04b406d81a603a200fc06d093e481c01a8627004626f469f80e90f06041c00f88ff088e0ce41a3889b021612a44e3406d820e007c01188ff137a111c02f920700da2a9407482c10e0e3a7495c809706962eb40e98858812f00847bf406d820e008c47f89bd088e481c036926b012e042c25289ba82173fdc823810b2129025e083801f11fe26f4223920706962eb40ac927123322c646bc8e7e80db041c00f802311fe26f4223805f240e01b404b81131afa43f41a58159236e0e1458c8701036e3d5c05ec1e9219101b69698105259a226c016893301662c640e98ef480bf008c9038e4700be1284036865b0e8a025e074810711fe26f422392070226056458c8c1f021d01b600f805f094203a472382f9004623fc903927d0976467c089810d067e01b202fc107004623fc4de84471c8e17548e08df3163212ec7284023804602f402f8107240e21fc04b814d078e05447de87ed03fa0e541d190c482a3069c38e8fe303d2077474a835f1f9d05361e380bd0046017c43f8097029a481c00f876d0cb60c9c19f83450f06164424f91eb097606220a6c01f0cb60c9c1a58345240e141466785b90be61db48e9814d022649f41128188829b24142a685471522261204bc01f10fe481c2ea9221036e24cc9388151020a0c9c04b834b0f62044c482855707ba0eb204bd221036e05440269207091249c449981050aae07aa011c0bd00be481c17c802324e2025c28282c70be601342448287029a07ae5b284751cde052a04bc5570046017c05e927115be46dc1e38096821f12ec7ab8e951d6625e40798118812f041c903874d020a2b7c7a68d0910fe391c0878489012e12ec1b4890503fa2f0c74a409785c232b4051402380461bdc6ea406d9156333a011c2f91a1e) (ReplayFast.packedGroup 6 0x3c2eb80a1064a208400884dd001e053416f85230325004619288211c1200442fe87bd008902860a682df000e0534009803b1abe0e32022c325009a004201dc03b0192175c43984ba80771c5c01d84bd0192175c653403b801e479c1a7819f01923c7c022814d015612e40d8801301ae0684121803b0b72164c0f5403b801e479c1a78625029a175c8e7919d0142172c462803a83430f8478f40d7a3ce14041f191d08193003c31c819f0192140c28085c50b7203441ef82410b26035c05581ea81af4ac413140d187aa0c5a064c00f046e165c06884dd22360324007824701ae2c046bf40d781a213f472440d1801e08dc2cb86390c6601142eb91cf07aa03442e58649062d0346007823725be03240a68597036618cc02291e70bae16ec4628ded110a12ec0d084bd0b0e075464c8013007700ec12a40c9801e08dc2cb8759029a494411e8639008a479c109808f004e02ac0568003119612f42c386490b3a45fc0ea8ccb0b8a473c90f80c91a1a05143f487d708ea1f9c2948803007a070c17f87fe819302ac0138d64808b17240228639019202ac95840c9808a003c2e385030b9218e48e783d5062e487c0a691e70702035c068404585160e2c7a9800f0b7a07ac02291e70b8e091c0ea813b0a0605342eb838324e2034479e8cf323ea0322068c01305ba0a6401d891501a211b447a438b8516175c0558ca709790e0e2e385bd0b8619c2145c4bb0b8616d212ac2df08ca00549258a5a83d7165c2bd879b0ac102f62bb8042809733144dc400f8736010405e84ff09f615442eb804b001e09540f5849f23fa04c212ac39b0e6a04c20f5c1730f4648340d1853b03d60a2c14d89c313820fdc6e141eb8bf2172c3668130836317e41c141318b1e0292007c04b0aae053405e81a3073605cc3d1920d012e13fc0d881b303d6127c1e892db0d7230bc9388f3d1bda003c17380e904e1003e24f80e1026230a442280e1030234cc7408c73001d07ae02585511f2e05342ab80bd03460e6c0b987a3241a025c3d091870dea14ec1d2804904aa0de40f5863f05360a8411d85a9024a129c6e9855b08fd07ae0b987a1230e270c58c838b1e922bec0f58aee874b06c439a838f918a0e3a025c557138a155c4f98557149a155c05e81a30aa2296c29d804b0c7e1bac3598a5f146e026426d85eb0a35012e14785d300950e7621c862b0029012e2a8855714b6053405e81a30bae084c1798a1914be012c26d8ca71486358451b439b817a15442448557029a084616f801304210d6e0e48ae684230e3400340bd84222fcc05e839b0aae15442ca921f048211b400a8cf510b1084605e810f0aae15440a68d2f073a12d48eb85c509be18e47f58595048208440598c29026600648cc835a873b165427c80bd0a46155c1cd801508da154469788588737155c47640bd8aae15441ef84b50b8a16c405e838f88da42c205ec3df021e0f841ec84b50b8a1bdc2ab814d0b2a11b418b848b017a0b9c39d40bd802a49e47ab80bd225d043e1c78557021e3a740a6801301150e5e25c8ca4871f16542c7833301490e3652d81c913b90e2e03488bf137a129c57b804315d509560b987a3241a271c31f89f4829b0e2c1c68255050e0be42eb80410ea237540a68242871748bc8f3828705f20e2c0a68530871b13fc1ef8dd487170be414382430bae01043a841598bae056406c85d723820a1c17c83dd07c2095460e41f38cb61f5a04dc09b03e50df659a8160849f01a4127437b8c421e7a18cc2dd1ff50c562a08d5882c7155c02f403b8aae236402f803b05b9017e02a904300aa22f418c816306f6047c0b08e05141a0054232805f062a0b8c8ac43159e06060c52d8b0f15562dcc288850b0a1a069c18a4319823e058402a9043002a119417191590306151c52d4263816a2a4c2cb82630af50c562f5828d1c5e1bac37286b30de214720b1d21f239e16e431285d70a02473c2e2928a82c3058402a8e4282c30c540b18161063e015400a8e3706fa02d401480271a22075418c91c710b10df654f816306f905862e385230c4a175c71b85f9063e172444c816300aa00541be808f01263444479885902c2471a0b1c1630642163c34441638bf20dec142816307070c844b08ca482c7058c1bec31f0169058e1bd8017004e34448cc81630a050dee760811f069d0c5602a846482c7171c18c8314823f1c9c7a940e58b2615ec2b0816304c612045e340a18bee17c452d85f905be122407280070c92028408f4055870a0dec5eb8055021f155c23640558bae0dec5b183fb115214042dc8055021d0dee1b980091b0a2fc2087c6251fb90366059831b0b1634ea043ce2b1c6e38940d884dd11b6036404381730f46483431f8bbf0bae17ec39e80690bfe0a6c2d4828b10063a949658f530aa23e4c4fa846509760dd48bc840d1791036671b808702e61e8c90684dd1696068c39a85d70bf606c446280d90c623f9c2e540d989ba2d2c0d881a3010e05cc3d1920d00d2231406c8551021d036626e85d70bf60e0c2e585c9051620542124087a1521c5c2a881730f5626f41bd85ff08ca005426e85d700d21a5c8ac8e5703de021c06c865b12a623fa1bdc85d10ae21ac6a8885286f305cc3d180690b9a198445a8621148905ce0348172849f093c2cc85a3257d020e041860486e3020c331436f8106)) (q (ReplayFast.packedGroup 6 0x113c6fe40eb81d6021c06540eb819603ac41280d881d7032c0b987a30092173411880eb030601246ac8a2681d7032c0b987a30e7a1dac1708049131e38d451a40dd887e26fa06dc6290c3e093c4e140d98b0e029206bc43f13ad02862fc80a1019700d400940a1809217c445e85f901422c5c06580d700222cea06bc5f10bf217dc52d8b2115ce0c3c58740cb8be229cc2fc85f714b60d6c59085db01ae1bcc37f87c31676017c4e1853b01962c3a06bc5f114e60b444e140a18142035c2f885f714b617e45bf81c90bb6004462f8ab100be136c7ed853b0dd62dec17240d7814217c42fb8a5b117a17e42ed801100be14ec06b81c901b22f545068abb190a069c3a481650622048404d827704fa15e403a8ce481b30a3464183f501b22a345f5875d1fb503661fa81c901b22aac56b839509b633343ba851a81b30fd48b286e51d722c0a06bcb8916aa2ea400884db150201043729164814317c452a80a10be217dc52d80d70a8203641fa903518bd03662f885f714b6150481a8c8481af3514314801c814317c42fc89dc80ff22ec1148ebb1f0100d603f814d006902262b78fe1138500d67bd80350daa01fc0c180a101920584095811f0112217a064c4a10fba0e141a040a180fe24cc05092690011028603f80a10bae00d406b80c909f6017a06bc37d00fd03264998625185a099c69e40a1830601fc02a80490bf217dc01a86d50112114204bca71012d014e7a6805280ff035c0508b35087e03240c182f90bfe18943b28d6f08da01fc29a8ff881af00d417080c901ae10fc05080db15c62cdc06c81d90746317458e40db8192035c21f8359109a0b8406d91f30f4a153c5ff8035087e17345c785e906f5036e21f884d137a15245628b990c021e8c9068fda81af02842ff8069112212140db80212195032605080c90b0e48ba064cd95014208846b840b988ca353a050c72d0bee02842c388c9016102866ca872c80ff10fc42680e105c2112430087a3241a38544df4035814212e403f859d15263dec050807f0b3a087c55680350f9a10fc468807f0b3a18043d486b113ae28c405889bf0bee215452880e105c20cdc1dd407f8092028425c8035093e060c7bd807f017203243e6843f11a2150c4f040c98142127c01a84b9188e2a4a05cc2f91a4a2d7c54980b19e8a15ea050c0a1093e470424785ad1ea9028624f80a1016215d415485ae8143354c21f803510da060c2468543014102c66af8d53087e00d4091849f0a86060c7bd884d0c021e8c3bf86fb10da028424589d714a627b41e18c8b20521592050c3fb00922292044cf7b059a18043d1920d01120214049c9f10ade265a044c9c30ade264a042c28f1fc226a44cf899d15a6269a03fc6230c3e346409285a0806b01fc2ff846900fe03a401a81a30bae17fc24f91c1002a064468380831fb202146c489c2810b060c66a40838306012438e89cb1a6500d603f80490bae17fc0c1849f23820054074846f006a1f647fc87ed1a661c742ef856f197d00d631285d723e2127c8e080830b7605842498035067a0214283403580fe127c31285d723e217fc00a80e9011211bc04185bb0b92100c04984f9238211c401a80a1063a151409992df04e204640588d47210e40e43b9905e81631c74885914d041209940a54093868a0cec16985070926087a041c08909f201fc2ff846f071203a424f80150c4a175c8f892df012617dc2fc803501060d141a49199105209c40a5914c810717fc2eb807f0c4a47c424f8015011211bc27c8093010617e41c480e9238202841a3924d175a08347b7871d04e102862ff8ef28107127c0414093893e45fc03f85ff011211bc1c485d707a2189400a91c10b963cf40ce8093250e282447983db1ede264c4ca871d10a9024e04485070972036c06e40898bae127c03f85ff002a12d42dc84690106141c044837d24f90226044837d25f9022625a85b909ba138407485ff2396076c765811904e1020e8e082a880ff12741168054807b01fc152803c80ff00f4027c467003d011607e8222807b013c022803d0aae01fc71b826080ff155c02785f5007a0a1402291a700fe24cc0818cc305b101fe2ab8257009f155c03f804f239d01fe2ab83850631008e0118ebf17ca28e2022c557008a007c0ae4045808a128423340458aae00f455181630b2e01143068083011203e43b38501239e24cc2e285bf045601fc2334089807a155c34b4083808a0a9c16e40458aae12c41558ffa807b00f4022800f0b7238ea022c00f029a05744548466808317ac68b403d8076003c8fa80410e6a2d441c281bf0a0212840f7823d18223faa015c0450076003c8f3814d002e009c0158c4f016201348cc80830112000c049808d004e005c048808f0e6a0e74075803c810700ac00785010346020c1d680898e6a1192041c00310f628344568853114e111408d403da20245cc7c7910f20c645e484b91771ff202e401e8253031605240638398808b053400791e70076004417384dd027617ec0e880871abe38947c985090bae118c938804522b62f74041913b05860ca40558ea481073cbc02e915b17ba2f14039808322ba14b48a883d5075e01948e2404581e2073c04440118076003c8f3814d00260b7c008930903ae09e464d8f931abe20841ea9139221244f489a8563186d00460a682df0026) (q (ReplayFast.packedGroup 6 0x3742a885ff00c60e140048ad917e2165408a8373257203e45f982e303ae001c69b81dd176503e62fe8e1a81bb001401a91f501ae2ce4688893301ba17142df85b91ba2002206ec8a90069035e01a85ff002100d621f803480a700147b38762806b00d402989d6806b018c06e80d7087e0adc01a80f90f4648346b18e1481af10fc031844901ae10fc01a8a5681af043421f8af101ae1e843a180231462384c487410d887e037401a8d6f01f21e8c906810d25ee21545a7410d87f612740708891084103e6578881081e7083c7a580c1809a467458240af88ba018a04ac37700c5008e51d80af121605bc04a803d147a008c0c0806308ba153403a865b00a1025604a80af804627f204aca3b13d226ec04a81a3148618fc36b87ad004605cc0094095851e02bc31f86d70f5a290c0b980c10306025407c40af815e290a05cc055021e2ce2057ce8909d202547128183009203ac0318947148a116c25587ad06020c24263892d0c8a1b8440b8a3f066205ac0b8857704a215cc1af409583063a7470687dc804728ec0118a43006a291404a80b9015e008c52181730f561b4401a8a4504060bf4541816708be133a05cc023148600d4057810d01720de402480f31f3d04360118a43006a2914086811b157e362c544411b815e008c5218035148a312c51e410d94de079c59340f38046290c01a8a450bba02bc034823b0346032205cc62d0046290c01a8a450c3a290416b856f147a05344d04023937602bc16d803d0a7a12ec0318023121628f403a81ad1e5a49c485e40af815e290c05c80c1887e28f205cc0af148600d452285dd0c3a02e40a68063030603040c18d87171a29e45c9845b1301030659881a7134102e60578b2d087e2c9c0a68a6f15c202e458989bd006a291430e85e30306051c2b789c2817300d452290a915d633f459440af945a02bc52282c7007a28f2057ca3b1216274c6c889e8812b18f401140538546004a002c65b258600141a18cf8800b014c002834325be38b2002c05300c60edc1a18e530b1e00141a185d90bae18d462385ad0b660f1404a831680a702bc031834300a502be2ea85d9018217642eb8635188e018c1d881cb000a18d42d98e5307aa0c5c2c785ad012b02c40988840800b18d42eb85ad0baa17642d9811d00c6047c1a1800500a60dd41ea83df0916005471c8e451a3a0fb41d8835d1a9e163c2b0811b0a662f740f38173015e1e8c340876b0dc635541e54053979a0ed41d78e26800b00141a18063023a4b7c02992c30a4e078c6e64053821a03ca002c34300c6047400285d70c6e17646ff83af077202e46fc8e0306ca0dac6cc80530129047e2ea85d906860054727411d8baa1764961846919f102e60028ce7076a37d204ac0630bb2257c3f940058172025403185d70baa00140c18c1a812b175c10981b7012904361dc83b51c6103ce71683b71ca503062358e38812b025410980630bae17542ca811f0182164c0c18e9b026a4b7c948810c8183084c08e85950bae17646f58daf01e6086c07580c1009222d208fc59500c6175c2ea83a303da38f469086f707be061c67f411d8bae175408e40958426175c2ea8095023b165408e85931d3607b405c411d84be46dc018820a812b02540318635023a367408f81490762487c671821919b902e62ea85d90b2a02e208ec09500c618d408e8d9d023e0ea40a4c149043208ba0a4c5951b5d047e6d382191bc504766d282191bbd046e2eb85d50239043666e83b71b4903ce2eb85d502ed018e4da811f142a03cc031811b021a22e44fb410d8aaa046a079c9e31422046c01e82e11426363c482920d02de1c2c8c88a1a80c7046c0a480f300c6284a079c9b5035a2414506815d01e630ec5b5810d13d61b941838d1481e727340798a1b1a06278a0a4ca15023f046c781814902ca084c08f85e503160cb417c8a1709b615dc0c88e47160e058c5098b0b0ada228c2c287b30c862d6423b8655029e0a1c278818c8323285c0a48163062a284a0c5c11f0bca052408d803d14262c2c2a081910326270c2b6818a8327046c01e8a131ab2285a0c8c11f0aee285a0c5caf516b1047e08d811f02ba2c442e98c4902923c0c2b6865f0d4a041a0b2c1631426059453481491e0601b20b2c11b007a05247818a130a82066c4cd4163807a046a0aec11b007a0b820a4c1491369052e3168cdb107e1f6c3e381dd0dfe14620a4c9e3023600f4509813b851e04ae3168107035a213a08fc03d1425046e08d8a13023e012409581338e6a4b1c1c7412b8236284c08f8049143204ac0b987a3241a26d44cd800901c2069c150412b8236284c08f8a19030627342f186030f46483402482b31369047e50c811f0b9a3c0c09581730f46198450b856f133504ae50c81831e0627342f18b870c061e8c906899b0ade3f6c4e1411f8236284c0088a17001e053408f812588da2f6208fc9b5143203ac0b987a3241a286c4f1863f034638944fb80bd1429046e50c85cd1e0610fc0b987a502363cd432e411b9f0e286208cca27138602845258a0508a6244a075c0eb0196012408c861f1232036a08cc0eb019605cc3d1920d00921734330856d1386363c4f840eb81d600ae06585ff02c20c7c01d802b01fb2b0465240eb819605cc3d080eb1446294c52889bf09b627b40208a3081f317fc14d8b310dae) (ReplayFast.packedGroup 6 0x245f7408780122a32042c00916a9020e004888c809700244f940438012298a020c00914e500fe00489c48073002451b402b8a7e018a009c00914bd00461fd8022801300e40088087007e032c009802b008200440b987a3241a00fc01c8009019203840d182a1138d004e0098039029a008c00881730f46483401f80390056002406480e103460a8404489c30aee2702020c013029a00e201fc011002600e40b987a3241a012401f8041034e036c150814d00c6257c0414041807e00e4009814d02e61e8c9068049030626a430f80410c7e068c7128084808317340498660807f004c01c814d02e61e8c3d58049005617344e1803f027229ac4de80631aa229b201fc9c3107a3d9453a4013805600fc4e389b1002605cc01f89bd0f42461c02589b2807f00ac01c80d90bfe02f40078125005600e400981730f42461c01f89eb13ea27c404380dd0952279a01fc0390056036405e800f002605cc3d1920d0c7e068c28184d31c4a1e8401f8a5d1456010451c403f805600e406c801302e61e8c906863f0346018c4af80bd001e14041ba850309a60694109862d0f42060c2ee8b03007e27e423989fa807f05cc3d1920d25ee350c3e08943008636c423c9255007e157205ec01302e61e8c906809322ca18fc4d481a31c4a26644d680bd134d0366015801302e61e8c2e680d917da198206cc039002605cc3d1920d0f4a1734024800901c205441bd8023019700e41fd8891216100e601581830072032c52b803913da26fc0108bfc819700ac01c8a570072291c0c18039019627b433587a1230e00e406c8a01198a28c206cc62d0cd61eac36887a30df600e44df8bfd0346049c0fb878d05fa2a0c0b38b531461032e01c81830cd61e848c389ed116a00e49678f9903f630ac500402b8056032c06c80ea823b300c1cb80b481b300e42fc85ff104a28c403180d914a215645c5857503d503ae01c8a5280d32d8c0114039807210fc0b987a3241a363c01c81ad087e01a40b987a30ed61fac4f84039887e05cc3d1877f0ed601a40a089c305e235540d183750292057c07581271baa07dc4a083c307c203e4574803881d7057c08e8f9b01d504764de843f02e61e8c3b582f1138615b40348d5506ea13a40a1818d023a10e414f4143828605ca0afc43f00d205cc3d1876b138635541ba82f10ada050427482f91ef6057c0bd89bd031b26cc06a84c7136105ee2ff92db01d5057e21f8173138615b40a1c7a50286008a0a4c14109d2349431c91fc828717341bd89bc8283079c4d4843f00d205cc3d1876b0fd613a4010413f8b82057a09ec48b0045047e0ff8022823b173433088b51039035e0d689c481ab33dc4e340cd8c1e4104066889b243a0c7414e40cd8c1e4104477803d090e39d432781b718560bd425e40c38be218942aa904b0562184c2c3826d057204740a4811f0f0d023e01e8ca080e70bec06b406f8c420fe419185eb23c1015e0bd80630a9a0dd416586cb00ca487c0d6806f00ae063406a406f827e023c80c4057835a13a4031854d06ea487c77392df216e0ebc85d80c307be3dac039806f182e05ec03280cd20320b1427b8fbb0e62107402b83e706ce42e2066c1ad243e3b9c96f90b7075e42ec0398c17019a3eec3f0868106a20fbc06ac58f2181030e0d68063243e3b9c96f90b7075e42ec039806f00ea305c0bd854d07260e440619019019a3eec0c7808f8286050409e90bd2166414c04780d505921e6c5fa418f86ae4acc3f083df1ed5030e90f92df182e06b485b8d9f06ea04fc219842f031e030c0628ec91f75063e2e7836906e20a3426c8d9a831b094412d81f082f7018c2a6837505961e8c0fe921f035a05ec125807508723b340c6897082f74b7c031854d06ea0b2c3d181fd00ca487c0d6891502f63b34834906d0c1e0ebc837417b80ca06b490f820502f6018c2a6837505961e8c0fe8915031b007c0c0417ba43e11b4233841502f6062e304860f0166165482580c782c62fd2032c1ad243e0814031854d217e3bc403a818b2196031c838846d08ce0f543b2855f068e433c032817f12f1031e0d680630a9a062c865921f1de201d427483df1ee632342338fc1080e1e3c06280c7203e211482a418ba43e018c2a681ad25be4a220c3d145228211ec82d4177807a06da002c005194d02de00280b682e30014177416b800a0afa0afc00502bd059600284e682c7001444c415d800a37ea0a7c005143d019e0028066829300143624147800a359a097c00519d5047e0028888823b0014950411b800a433208ac005186903ee00280fa821f00143d8410d800a484a006c0050019040e002819481f3001431d40dd93ea3d244f740d7800a4842053c2b5025d02260b987a30f4248348c38151014e374c1508b2280b300147d440358e7e040c1ff8424804b018c1b1833e802300d42ff80110306035c031895f011238942a88f93126601641ba81b5031e0374012860681bb127c6b983d524fd022601a85ff0022060c06b80eb00c6257c7f986010f521acc04489c31382271c4d289ae8113257c0c180eb1fe618043d486b30112257c0c180eb1fe618043d1920d00923f6c22a84510ade276a044c9a9135a269c4d28994804b1e8c39e920d0f4a257c2e68023004a28841bd80dd0ade02244e1828d16f90376075893f1565035e01a80d700aa)))) (q (q (ReplayFast.packedGroup 6 0x270c310803b1232005c24b805f0082249c036898a80bf162454d8c0f176e041c68d91648083270c2e985050872188424b87f7099a15c49068a8a8077270c3108be3159a261c6518c0b025231e2014c00b004e22e401e8009063e022c014803b19da060451281f28077002c0138009063e022c5bc803b0052196c00585f9004e12c428288b9007a002418f808b0c4a28940f081631caa066416081711ce2358c20a805480771fec05a402b80160c7c0489309033a06c405a40298ada002c004831f0052196c015803b2612496c21a403b937a002c01388b913d60a3c004817f0cb600740118621063e022c01d804104820f7c1d1805582ea018a020cced0fad00ee501854102562182015c56d0b9e002c2fc80270a0a10e445c801d00461884045849706f613443798a03020e042a014c4d70ada173c00585f9004e22e401e8009003a008c04581b716f200a4015804103f226f424b8054805718840158497137a04ec563402b8b9e18bc32e86d70de6025c01587f714ce041c54c402b91fe041c49240298b9e15b400e802313d6125c0058027120622e431080630e4639744fd4027803a008c310808b034200ec0e18029004e017c4f58087092e00ac0cd405f802600ec0e180270ada022c2d581a0804f007401189bd092e00a40cf800b0bf200ec0138013038615b46f7808b0342136c02ac23f151d00a601f800b00520bf465284a30012165c2ba8b35002600ec0e1856d1bde022c0d0801d004617e4634816724a2018c29f805513d61c8c09c405589b60a3c02a82ed1c81015682c806f20a20cbc4fd40298076070c04581a10052018c1d1853f0132457a014c00b001200a4601403b8012002c0b080290016058401d8c03194900a60c18d2280130074011800b011609d4004803d02c200ec0ac81a10026329426d82fd18060504041815f02860cc41fc85eb16061c2200bc9eb19523c445644009803a022c0048e75003a00a400585f9063e1894045815d1a12005a014c00b0bf20392004c1c30026059c47880091c390076005801d0b3a0152013c013038602f4041804102bd0076005801d02c200ec652849f091e300a00ec08b003a017c014808d1a1234bc00bca9f002e009c0768003086e0732042c0030106004c0e18e6b02bd01e604680911a12090200ec05f036e007403c8a9f086901e62c9812c80bf002c02ac31f0239007600585f9063e022c3128163069e00a407e800b0bf200a40f5840308020c7c326801c8017017c00580550b1e1dba02fc00b0be2017c25840778c4a018202fc2dd001617c4045801f00be01dc06684b080ef002c2f8805500ee0c7425e8e1880ef007c30785f123d63dd4112405f809e002a02ac00b007a127c05f800b00aa17c40ab80a280ab015417d800480ab002c24f86251be60154141859304e50156005849f0c4a37cc2f8808b00aa00f4477805f0b1e38cc13984b9015a01dc120809f07b202ec0a381aa80ef17c4312807707f60186081806080ef0b7423391a480bf127c3128df32081015600585f1029e0fec03c8f0f040e391c139858f1c7501060d7863f0dd61b9435b92c9051e080200ec0a10a0e02d425c84048017022c005925d1b8e1224953857b014202e45dc400b8116002c0c682108017022c0d08013032a136c005815f037e036c06e8041033e17b4149856f000e0b7c00e80a1117a036405885750ace1e0438283f5024d0076020808b034206fc02a81ed02e606dc2ac80768017022c0d0801309b6007402a81ed0386002c0c88d1f01a5007605081250116068426d856f003a05340428d0b0242032c2ba80b0803b022c0d085ed1fb6007437586e503861acc378805f23da14ec17e8d312049034e81a863f0109030e8538f6d042e42b2052c9bd110227aa045c0a505ee357c31280c301a6063408087650115040631c82371c4a2a5405f84bc81a7184c154861319860296052861305ee161c31285970a7615542a8839f0386004c30f856d09ae034c3b28243009204d461f40d38b0e165c2aa855103860bdc00984d70c3e14ec31c80d3016a05246238d090b3a0ccc01180bd092e29fa069c5870b2e155417b8613073e004c2a881c30a76029418d831f05be034c938807f04820104735808681a7161c2cb8555063e184c18d82df04da02b417b839f0aa202942fb862502fa0554120825915be034c115810082fb06dc5fa40a58c260bdc2c3808d1eb61bdc0be80a5016a0f6418d826d04d20b7c3f1801282fb0234309879b1abd040608081b282ab05540be818d8326005603181a508de005432d818d01d201d474a41939856072459a84bb03260be43b2865b06c1072614382f91856368c7dc8023242e1d94035925f07b21bdc38840d78606018a004c00901ad070e0048a54837f00241ad408b8012022a0dac00917c106ce004834a834b002448a41a380122b6a04cc0090131002e004800a8343002452d4135801204d20cfc009168106560048c82832700245ee4191801219620c7c00917cd06360048e7c83070024179417b801220820b9c009251d059e0048fa082bf0024434414d801221da0a4c00911b9050e00488c68283002444f413980122f52093c0091641049600489aa81d7002457f40dd80122bca06dc00915cd03660048b16819700245b040c980122a7205ec0091085024e0048c148113) (ReplayFast.packedGroup 6 0x487c001816d0c1a1054006803d016900be000802f004f0f7c013403d80160004055801f0036487c307860d08321054001816d0f0600f41a28434807b24cc08181bc805f002c00d82db003e000490f860f0c1a106420a8385036e000c0b6810f023610d200dc00107be006c013c00b00020be401e8287008236ca00dc01b0043412c005401b8016000400f921f01e2000c20a803d036e006c304859500420d4c0158bf48043002c00f8001243e10545d680c6803706dc01090be8003196c005801b003e000430780f10aaa009c5d6803d0b2a12846f98081036e47f403881d917e9009e005801f0002183c1aa806b0016009c00f80010c1e0d5400d8069000a0a0401e8595061a33ec01a8897005e00e485e40278016007c000860f0aaa16541a98dc7004d01ae0bb800a8037002c00f801b175a000420d841703120b0430780f11be602d4383818a8037002c00085550582006c0eb80278016007c307803d0b2a0d540be401b8016007c000860f031216540dd830d0169000632d800b003e22e400085b90be618345de801b0c72473c1a681b70fe1006e05880248003002c00f84b1011a0d1c31c88b900d60d8c02a8339068a0be4000832d000a00f42cb81b70042016c327819704de00340e983ff0022105c00d806f050200e492681451f7e3dc48678027038d016e02d8c86811b002c45c80010ec901ae55290110849016e02d808b011a3bb2000c625008601ac000828106261c4205fc08d061502c6058800a807f00fc0c3409d81c608e404e40398072449c4c14039895e00e205dcf23226e028404b9133233a44c204fc5550015024e03a8f2680b33c8c85981e9222100fe5ca80a3017500e6253896a80530f1c005401d807a002a009c00b007a002c1e3800b0b761414009800b003600442e285c10b76007c0c08005050212b4113827b02260aec250842706ea16540148085003a002c310801f0302125c25290951c9a29ec3a3402980160a0400f89fb145e02bc8b084a7147100764f589bd002b291c38f8a48802730e42508327013e385c1f2400f8512132a005c00b001e04cc00a400b801e02fc005801501d6174c06489fb000a42a401480930342007425780e70025002e0058029802a012c02180bf00b1002e00581250ade004a005c00b017e003c31e801d007204e406e85e7095e174c397802902f500e601c88b30ba600fa062c9631c1502fe05f8015032642a400e8013038604d40478e1c817f063405f8291018902fe05f88ed0029031600a80bf018a1f72065c0830389031600a80bf018a13fc27240c5817e1f9400a40bd802202f205fc015032606dc09a81a50ab207b403a865b1de102ee8a7905d08f6452a05bca33095e315a04cc08f10c1019e65d8acd17c608cc605405ba0d63bac088901a80a701dc5974003817600f400140278656026401340038006014c20a8419000a0342029c0bb078e02da001d2df243e02fc08f800307aa1c42001c0bf0176016c00f841d082a128405d83870a7602dc2f980031a8222e46f9810f0986014c07d80df00ce4b3205fc0bb070e14ec05b85f3000601ac02d801f1a8222e420a8419098603ec3a683d5021e20e4033c0b3001a193a02dc53b017602dc2f980050a0a3f9420c83d500b601b465780bc80b702ec29d80b725be412c7f280050006019c03588450186056c02d922b02d6165c13a808f017d016e05b805b0175019e05d80b70a7617cc00282810a0a487c1ea92df209610747f283870e22031416e80030a76029c08a806701fe25f2062c0bb016e4b7c00180c39f6202d205fca3113da291c52b8c97140102f6025813c81770e1404781c2817301dc1d040b781620e140f640b18122023c01e8a50815b0044025842080c70efc03140a38756018a050c3af00c502661d88062812f0ed4031407580ea018a048c54700c5023e2a68062811b0ea4031408b876e018a044c45700c5021e1d38062810b112c0314083872a018a03bc44300c501ce238921480df11c409b4023891a008a036c4910045012e24e80228087189c01140418036324a01dc08f034100ae6e3826d016d00a600280890ba638dc0da818f055a068a013c0c3004e3df410a8f82804f0874703401d801e059c024801307f62d5c070800b0c5a42a4025879103420f0c714878123ba4bdc01f400f8386012c01f80630a9a39ac009400b800a010a004cec7216e3eec80c9069217a0fb4062843106dd001600580090b1e001400787cd00e5001631c85f9003a1a242b08321000a12f2007c00f001500762c78008801f0074004800f010a04c4004401d804e2cd40c0800900c6003c29d808b074600a448188ff051e39ac01d897b130a00744b64029811600241d18b350302018c007802908ba00ac085801713820e544dc402b8012018c045800f166a0e8c014802b0012200c098402b88ba060429d828f0076005c1478e67188100a60c0853b137a27ac1478029007600ac7338c6c8077399c51240299cd6023a013cb350012022c00980630746060472d8027005232a4638802b88960e5400b40298026117452c8017072a28d2013c01312fe262c4b7801d872a110c00bd0850c1e4242004c00b004e22e401481190116002c2fc801d0046009c01e88b90052005c004802b0a0a196c0c08e5b0746018c0ba83df0832105403b8240802f)) (q (ReplayFast.packedGroup 6 0x196c2bb89c3004a14ec2bf807500323cdc0168e7311ae3ba40d680e5008a2f8a011c65b0aee270c03a803500460704041801d00ea00ac29d8577008e0c0404d81ad01c9011e2bb8bd2806b00ac0128577004614540418f01015e31c2011c02b004a14240548577015e0214638401980ea009400c865b006a289a00cc509094201ac1078f330a2a3be2000c02b004a15dc2848001004612844818bd300ea021400c40238a76008a019c075004a3164566808901c6069c7de92b91ddd008e00e89c30046261c4b280951a663b52011c01d13862f8c5e784d5012a038c35740018c7a15dc015802305fa270c0128509003a196c0238001001600cc1228926808f00ac00e85771386009429d857f0bca011c06980e500ea13540d6809b0c7e145437586e50d4a1ac458184f307e60dd469580ff00c5011e00e89c3008a261c0d6897f022247e2022c213003a01d46608baf195647e404d827f02d2397a019c9c3036e246480e91f88057007c07380ed003a15dc28485751386024432d816d005601d44c381ad074625bc04190c7007e18e43b28466805715d42bb8033003e142432d809107463d3c022808300563cec1808bd2807f00740db815301f100ce2bb80d3011a020c048850900ea02141d1865b006500d603a806e800f029c0034033824a001a018c16b000d00b615e800680570ae4003402781d6001a012cc01000d008e15d8006804305b405f82ea803f02d40034019810603ca006c01d01b9001e0028021000d00260818a2e800f0024073802b08ce196c0788019001a105400380ab0166058c1bf838700663cf416a4007800e0024006802b08ce1054073865b01e213a420c80610046323406c801f112d008e02b88fe803f00240738164801b00ac1d1865b08ce003442281f5023e00fc00f83d70069007e004865b00560e8c00681f5108a119c08f803f003e03c408d800709d2039c1eb806102510036004865b01e20034892920902310036004865b01e2039c00f802b0236119c00384e9001a012c034802300c204a4077400d803e0064004811b0b2a163c01583a30cb603c4233800701ce00340b1903b009e02da006c00901e2039c097829709d200ac0598bad00e6005c3b284a1007e01841ec800d004a34bc56a82ce804b13a409381a8803f0064004802b0746196c23383fd002204fc14081d5003e0cd200cc00900560e8c32d80f108ce039c0168031052a1fbc086841500220a0400c8df70011007e4228019862600fa003c01d003e00644b6898912f6020c2548025000e0e8c8a740078056119c00480e7050244941d18011009601040b180611e4e360c00340259c2248240624019804e31f40618a4f02de00ac23380750032009402f803c8033011c00c40278056119c00f804d011a036c03a80830952009c14083a300823c9a026c02b08ce0024073804d05024494021801102c64824679404d8056119c00f8439004a013463680c1012201d40b7804101020142026c08300be02f4020836d0125009e32d8f2c804b196c03a8f2c803f28cc65080c9196e26140b784a900ea006432d80471e59006632d8ed2801300249358021003a0414937874d0212007400481050e9a0064010926f198d002632d80210056019c040801d00120b0447d841d08361c540eb804d002e007c00380b10242077c07b8024801300840408897004e00ac040889711fe007400280210872021c6e3876d03b2497424480590492449408e9163035a0022033c467005704ac015404f800e01f403d85151b0100ae32d809700520e8c03380c70b7604041ee83d5062e04f4015805f1e5a02848a7402b805203ec04b83a300ce031c2dd810107be039c0158489009d00ae04680f102022fd467a802b04d601fc05d8a77060a2af204bc029012e04ae2ca80fa812f031c073865b1902122466f40878a5e075a033c0671e4e025c89f4067810e0284792405f894a2c92000c00100cd002e000805e8013002400541298316002a093c001152d0146028800a824b0934005410b8002042a090c0011405047600088668237201400541198d52002a08ac0011cb5044e0008a24822300046db410f8002498a083c001055d040e00089168203469400540ff8002251207ecfe5001503ee30c800a81eb000417d40ed8a0a002a075c60b0015039e2fa800a81cb000460540df800227e206ec0011401036e0008c0681b300040bc40d58002252a069c001129d03360008a048193000460440c7895a002a061c0011819030663e84a718d902d600082dc811b00044fd408180020602038c0011365013e0058001064a182c00388d501e900f6000800b0096004400e8081083e02b496f80410e2a0604157804f00e200f2040c00103020abc020808100d223ec8db8017801610e402a853b0c1e005c02880a321050206005800100820abc0c084390022012c02192df007a17cc03080718aaa000c06a9070807b00f40018edf00e2424a01ec03d001501c603a8b2a807b005c29d803d165501be0448f3680d71284060404f809e25cc03b8982809f02140578c748083487c95c8068807b01d4028402f84f6002a013cc25000d007e1d1800c80370254174400da16e42d40518ee68003002c027800d004e0002006c00b005e006c16d800125be088400680b301850036005801b003e000416d860f0442) (q (ReplayFast.packedGroup 5 0x400640098006002400e8005001600045238a2314ae2f445184009803a243c000c0030022037c00480010bca002c0d68d7b00062792004c011000a0022008c003001600440d685410092387469640118016150426a80950d5d003e209873d03c9002e005801d137d002e007800b1382000c0478011136e025449489c2802300042f28071011e26c4180814a801f00144e3400b8006119c0144009800628aa003c08f0035000e0028007003e039c0078281001626f432d8011010212843f28363000605b400480fd00c2004c838909900be491a009c0650225002614080550012017c8ba916d01463d72001c65b0006015404781128023002c00f80e7001e27ac4de828f149e03b400380e1083a105c0a886e50e86004c04080108027007c073800f01da106c1b140118cb6015401080e701da10e4004801700be179c0658120801f002c01284a1001e107c1ba89eb137a007404f8014801f170401284a10cb6002c00e859501f203d448680790025001e0258011000e009400c800f030a01b2007c04b002200946f440078022010c00f865b0016293c013802b023e2114007808d000e035403a8cb8800f023c01180db000e2dda007c11f024627ac18080a501c2003a015c01f01ce009c0058a4f137a27ac04080110096010c32d84a301a207d49048055003a0184015805b035a044a015c9bd051e25ac06a897b12fe0c043e58e791ccd009e008804b078a009c05e4019809600440128bfb003202b2011c08f012200ea00bc00716ee044c08a808f1ccd002e040800b004600ac21c865b005a045c00b402d892e0024085810707f2174c05c80d7167e156c08a402b8102002c0118281092e009421c841d243e10641b183df000600ac0048107094a1f2405c8f911eba45d4029825d07de11f402e853680570a04028909900ea00e2013c3c5062d008e00f80410022012c021800b004a0204073802301a20c5c0fa801d078a018400b810b0226044404781ad1cd6016c48140238082012c021800b004a020405e83c50046164c00e803f07aa005c01e810f0216044c0478036804702f41e2811f0022010c0058025001e033c934864f0062165a007c0bd07aa01a2005c081003e039c25080ed041e1654005800f002202b420f8bfb01a200666f8811e801f0a0400780751db63d5c0b7805f0119003e1408497120623fc01c8f57225e07a4007400b815e01dc4844001800200ac0138025005d000600e80190aee270c000802b0a7614240168023001500b603a81b7138600945668033034e12841078c79010a3bba011c075138606e44d440198aee244a000c57712260074011802b0002) (ReplayFast.packedGroup 2 0x3a000c0028a4700920004528809f010200240058a23000e358c48780e9022602747da808b001d001e21c808900522612002c003000a002c0248007144e43cc2b68098800f002c0018049011e001c6ac8d2c8013000c00585d301be03740d68005012a2fb4066856d09ea1bcc11a40018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35188 : (runProg 6 (evenMask 217) (s35188,get4 s35188 0) p35188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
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
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s35188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4067 u14 14) u78 78) u93 93),Z7179,(R u1 Z4 1)⟩,⟨Z1046,(R (R Z4985 u14 14) u78 78),Z1046,Z1046⟩,⟨(R u121 Z2126 121),(R (R Z5621 u107 107) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),Z6524,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4392 u93 93),Z7442,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R Z1206 u56 56),Z5220,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2318,(R Z5809 u107 107),Z2318,Z2318⟩,⟨Z3372,Z6732,Z3372,Z3372⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4736 u14 14) u76 76) u78 78),Z7628,(R Z540 u76 76)⟩,⟨Z1557,(R Z5351 u90 90),Z1557,Z1557⟩,⟨(R Z2607 u118 118),Z6024,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3608,Z6814,Z3608,Z3608⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R Z4887 u76 76) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u102 Z1744 102),(R (R Z5474 u107 107) u112 112),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2848 u56 56),Z6316,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3805,(R Z6982 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4096 u14 14) u78 78) u112 112),Z7216,(R u65 Z25 65)⟩,⟨Z1095,(R (R (R Z5014 u14 14) u78 78) u112 112),Z1095,Z1095⟩,⟨Z2185,(R Z5670 u100 100),Z2185,Z2185⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6592,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4465,Z7497,(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5248 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5838 u112 112),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3422,Z6750,Z3422,Z3422⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4775 u76 76) u107 107),Z7703,(R Z572 u28 28)⟩,⟨Z1598,(R (R Z5388 u90 90) u107 107),Z1598,Z1598⟩,⟨Z2645,Z6094,Z2645,Z2645⟩,⟨Z3644,Z6837,Z3644,Z3644⟩⟩,⟨⟨Z859,(R (R Z4929 u14 14) u78 78),Z859,Z859⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5495 u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2943 57),(R Z6364 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3858,Z7046,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4246,Z7265,(R u1 Z42 1)⟩,⟨(R Z1125 u118 118),(R (R (R Z5032 u14 14) u78 78) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2246,(R Z5697 u100 100),Z2246,Z2246⟩,⟨Z3231,Z6650,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z342 7),(R Z4604 u107 107),(R Z7530 u28 28),(R u7 Z342 7)⟩,⟨Z1377,Z5287,Z1377,Z1377⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z5886,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,⟨Z3471,Z6768,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z7742 u28 28),(R u7 Z713 7)⟩,⟨Z1638,(R (R Z5413 u90 90) u117 117),Z1638,Z1638⟩,⟨(R u20 Z2670 20),Z6184,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3715,Z6857,Z3715,Z3715⟩⟩,⟨⟨Z917,(R (R (R Z4947 u14 14) u78 78) u90 90),Z917,Z917⟩,⟨(R Z1844 u40 40),(R (R Z5527 u93 93) u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2959 121),(R Z6412 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3880,Z7093,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4286 u90 90) u112 112),Z7367,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2262,(R Z5785 u117 117),Z2262,Z2262⟩,⟨Z3323,Z6712,Z3323,Z3323⟩⟩,⟨⟨Z440,Z4674,(R Z7590 u28 28),Z440⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5319 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2542 121),Z5980,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z6793,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4861 u76 76) u112 112),Z7791,(R u71 Z749 71)⟩,⟨(R u1 Z1677 1),Z5441,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2732,Z6248,Z2732,Z2732⟩,⟨Z3760,Z6888,Z3760,Z3760⟩⟩,⟨⟨(R u20 Z974 20),(R (R (R Z4966 u14 14) u78 78) u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5570 u93 93) u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u57 Z3021 57),Z6464,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7122,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4074 u14 14) u78 78) u100 100),(R Z7192 u28 28),(R u1 Z11 1)⟩,⟨(R Z1070 u93 93),(R (R Z4990 u14 14) u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2143,Z5638,Z2143,Z2143⟩,⟨Z3105,(R Z6536 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4404 u93 93),(R Z7450 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5227 u93 93),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2336,(R Z5816 u107 107),Z2336,Z2336⟩,⟨Z3378,Z6736,Z3378,Z3378⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),(R Z7643 u28 28),(R Z545 u107 107)⟩,⟨Z1568,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1568,Z1568⟩,⟨Z2613,Z6044,Z2613,Z2613⟩,⟨Z3614,Z6818,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z819 1),(R Z4893 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1757 102),(R Z5479 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2858 120),Z6336,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3820,(R Z6992 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4104 u14 14) u78 78),Z7224,(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),(R (R Z5019 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2194,(R (R Z5674 u100 100) u107 107),Z2194,Z2194⟩,⟨(R u62 Z3181 62),Z6604,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4494 u100 100),Z7508,(R u7 Z317 7)⟩,⟨Z1358,(R Z5253 u100 100),Z1358,Z1358⟩,⟨Z2407,(R (R Z5843 u112 112) u117 117),Z2407,Z2407⟩,⟨Z3428,(R Z6754 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z620 u14 14),(R Z4782 u76 76),Z7714,(R Z620 u14 14)⟩,⟨(R Z1603 u93 93),(R Z5392 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2652,Z6108,Z2652,Z2652⟩,⟨Z3651,(R Z6842 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1821,(R Z5504 u117 117),Z1821,Z1821⟩,⟨(R u57 Z2947 57),Z6378,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3862,Z7069,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4255 u90 90),Z7288,(R u65 Z63 65)⟩,⟨Z1129,(R (R (R Z5037 u14 14) u78 78) u112 112),Z1129,Z1129⟩,⟨Z2250,(R (R Z5704 u100 100) u117 117),Z2250,Z2250⟩,⟨Z3254,Z6668,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z398 1),(R Z4620 u107 107),Z7561,(R u1 Z398 1)⟩,⟨Z1384,(R (R Z5294 u112 112) u117 117),Z1384,Z1384⟩,⟨Z2461,Z5918,Z2461,Z2461⟩,⟨Z3505,Z6773,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4829 u76 76) u107 107),(R Z7747 u28 28),(R u7 Z720 7)⟩,⟨Z1646,(R (R Z5422 u93 93) u107 107),Z1646,Z1646⟩,⟨Z2680,Z6200,Z2680,Z2680⟩,⟨Z3722,Z6863,Z3722,Z3722⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4952 u14 14) u78 78) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1893 u38 38),(R (R Z5542 u93 93) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),Z6424,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3885,Z7099,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4308 u90 90),(R Z7401 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5196 u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z5794 u107 107),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3328,Z6716,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4692,(R Z7595 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1458,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1458,Z1458⟩,⟨Z2560,Z5988,Z2560,Z2560⟩,⟨Z3566,Z6797,Z3566,Z3566⟩⟩,⟨⟨Z764,(R (R Z4868 u76 76) u107 107),Z7813,Z764⟩,⟨(R u65 Z1694 65),(R Z5446 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2744,Z6264,Z2744,Z2744⟩,⟨Z3775,Z6909,Z3775,Z3775⟩⟩,⟨⟨(R u20 Z982 20),(R (R (R Z4971 u14 14) u78 78) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1992 7),(R Z5580 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z6484,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4026 u76 76),(R Z7133 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4084 u14 14) u78 78),Z7199,(R u1 Z17 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R (R Z4995 u14 14) u78 78) u100 100) u112 112),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2161,Z5646,Z2161,Z2161⟩,⟨(R Z3118 u128 128),(R Z6560 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4420 u93 93),Z7470,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5235 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2346,(R Z5824 u117 117),Z2346,Z2346⟩,⟨Z3385,Z6741,Z3385,Z3385⟩⟩,⟨⟨Z551,(R (R (R Z4746 u14 14) u76 76) u78 78),(R Z7688 u28 28),Z551⟩,⟨Z1578,(R (R Z5362 u90 90) u100 100),Z1578,Z1578⟩,⟨Z2623,Z6060,Z2623,Z2623⟩,⟨Z3619,Z6823,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4900 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,Z5483,Z1767,Z1767⟩,⟨(R u120 Z2911 120),Z6350,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3830,Z7034,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4115 u14 14) u78 78),Z7244,(R u65 Z33 65)⟩,⟨Z1107,(R (R (R Z5023 u14 14) u78 78) u107 107),Z1107,Z1107⟩,⟨Z2207,(R (R Z5680 u100 100) u112 112),Z2207,Z2207⟩,⟨(R u126 Z3198 126),Z6622,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4556 u107 107),Z7520,(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),Z5275,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2415,(R Z5852 u112 112),Z2415,Z2415⟩,⟨Z3441,Z6758,Z3441,Z3441⟩⟩,⟨⟨Z638,(R (R Z4793 u76 76) u90 90),(R Z7733 u28 28),Z638⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5397 u90 90) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z6132 u28 28),Z2661,Z2661⟩,⟨Z3663,(R Z6847 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z897,(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),Z897,Z897⟩,⟨Z1828,(R (R Z5512 u93 93) u107 107),Z1828,Z1828⟩,⟨(R u121 Z2951 121),Z6396,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3868,Z7075,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4267 u90 90) u100 100),Z7305,(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R (R Z5042 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,(R Z5759 u107 107),Z2254,Z2254⟩,⟨(R Z3259 u128 128),Z6692,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4644,(R Z7568 u28 28),(R u65 Z421 65)⟩,⟨Z1389,Z5302,Z1389,Z1389⟩,⟨(R (R Z2480 u40 40) u64 64),Z5956,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3519,Z6782,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4839 u76 76) u100 100),(R Z7752 u28 28),(R u71 Z733 71)⟩,⟨(R Z1656 u128 128),(R Z5426 u93 93),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 Z2693 120),Z6212,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3739,Z6868,Z3739,Z3739⟩⟩,⟨⟨Z961,(R (R (R Z4957 u14 14) u78 78) u107 107),Z961,Z961⟩,⟨(R u102 Z1902 102),(R (R Z5551 u93 93) u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6442,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R (R Z3974 u14 14) u76 76) u78 78),Z7104,(R (R (R Z3974 u14 14) u76 76) u78 78),(R (R (R Z3974 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4347,Z7409,(R u20 Z158 20)⟩,⟨(R u71 Z1175 71),(R (R Z5201 u90 90) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R (R (R Z5798 u107 107) u112 112) u117 117),Z2295,Z2295⟩,⟨Z3337,Z6720,Z3337,Z3337⟩⟩,⟨⟨Z493,Z4706,Z7608,Z493⟩,⟨(R Z1469 u30 30),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2582,Z5998,Z2582,Z2582⟩,⟨Z3572,Z6804,Z3572,Z3572⟩⟩,⟨⟨Z778,(R (R Z4874 u76 76) u107 107),Z7827,Z778⟩,⟨(R u65 Z1701 65),(R (R Z5450 u100 100) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2790 62),Z6284,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,Z6956,Z3783,Z3783⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R (R (R Z4975 u14 14) u78 78) u93 93) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1997 7),(R Z5588 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),(R Z6496 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4042 u76 76),Z7156,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4091 u14 14) u78 78),(R Z7205 u28 28),(R u65 Z21 65)⟩,⟨Z1082,(R (R (R Z5000 u14 14) u78 78) u100 100),Z1082,Z1082⟩,⟨Z2173,(R (R Z5665 u100 100) u112 112),Z2173,Z2173⟩,⟨(R Z3123 u128 128),Z6572,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4448,Z7486,(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5242,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2354 62),Z5831,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,Z6746,Z3413,Z3413⟩⟩,⟨⟨Z559,(R (R Z4768 u76 76) u90 90),(R Z7693 u28 28),Z559⟩,⟨Z1586,(R (R Z5382 u90 90) u107 107),Z1586,Z1586⟩,⟨Z2635,Z6076,Z2635,Z2635⟩,⟨Z3635,Z6831,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4924 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5488 u112 112),Z1788,Z1788⟩,⟨(R u57 Z2938 57),Z6358,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3839,Z7041,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4197 u93 93),(R Z7253 u28 28),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z5028 u14 14) u78 78) u107 107),Z1114,Z1114⟩,⟨Z2242,(R (R Z5691 u100 100) u112 112),Z2242,Z2242⟩,⟨(R u126 Z3209 126),Z6638,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4594 u107 107) u112 112),(R Z7525 u28 28),(R u7 Z336 7)⟩,⟨Z1372,(R Z5280 u107 107),Z1372,Z1372⟩,⟨Z2443,(R Z5858 u117 117),Z2443,Z2443⟩,⟨Z3447,Z6763,Z3447,Z3447⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4809 u76 76) u117 117),(R Z7738 u28 28),(R Z651 u93 93)⟩,⟨Z1633,(R (R Z5404 u90 90) u117 117),Z1633,Z1633⟩,⟨Z2665,Z6168,Z2665,Z2665⟩,⟨Z3670,Z6853,Z3670,Z3670⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1838,(R Z5519 u93 93),Z1838,Z1838⟩,⟨(R u121 Z2955 121),Z6408,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3876,Z7084,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4278 u90 90) u107 107),Z7351,(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,(R Z5775 u117 117),Z2258,Z2258⟩,⟨Z3319,Z6700,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R Z4650 u112 112),Z7584,(R u65 Z428 65)⟩,⟨Z1393,(R Z5309 u117 117),Z1393,Z1393⟩,⟨(R u57 Z2516 57),Z5968,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3525,Z6786,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4844 u76 76) u100 100),(R Z7764 u28 28),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5431 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6232,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3756,Z6879,Z3756,Z3756⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4961 u14 14) u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5559 u93 93) u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6452,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z3990 u76 76),Z7114,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4367,Z7419,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1187 20),Z5214,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2308,(R (R Z5803 u107 107) u117 117),Z2308,Z2308⟩,⟨Z3352,Z6727,Z3352,Z3352⟩⟩,⟨⟨Z517,(R Z4719 u117 117),Z7615,Z517⟩,⟨(R u126 Z1541 126),(R Z5346 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2589,Z6014,Z2589,Z2589⟩,⟨Z3589,Z6809,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R Z4882 u76 76),Z7849,(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨(R Z1734 u38 38),Z5467,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2837,Z6300,Z2837,Z2837⟩,⟨Z3789,Z6969,Z3789,Z3789⟩⟩,⟨⟨Z1032,(R (R Z4981 u14 14) u78 78),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R Z5596 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),Z6506,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R (R Z4059 u14 14) u78 78) u90 90),Z7168,(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4068 u14 14) u78 78) u93 93),Z7180,(R u1 Z5 1)⟩,⟨Z1047,(R (R Z4986 u14 14) u78 78),Z1047,Z1047⟩,⟨(R u121 Z2128 121),(R Z5628 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6526,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z194,(R Z4399 u93 93),(R Z7445 u28 28),Z194⟩,⟨(R u120 Z1212 120),(R Z5222 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2319,(R Z5810 u107 107),Z2319,Z2319⟩,⟨Z3373,Z6733,Z3373,Z3373⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R (R Z4737 u14 14) u76 76) u78 78) u93 93),(R Z7633 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1558,(R (R Z5353 u90 90) u100 100),Z1558,Z1558⟩,⟨(R Z2608 u118 118),Z6028,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3609,Z6815,Z3609,Z3609⟩⟩,⟨⟨Z811,(R (R Z4888 u76 76) u112 112),Z811,Z811⟩,⟨Z1746,(R Z5475 u107 107),Z1746,Z1746⟩,⟨(R Z2850 u56 56),Z6320,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3806,Z6985,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4099 u14 14) u78 78),(R Z7217 u28 28),(R u65 Z26 65)⟩,⟨(R Z1097 u30 30),(R (R Z5015 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2186,(R Z5671 u100 100),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6596,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4478 u100 100) u107 107),Z7499,(R u7 Z304 7)⟩,⟨Z1341,(R Z5250 u100 100),Z1341,Z1341⟩,⟨Z2401,(R (R Z5839 u112 112) u117 117),Z2401,Z2401⟩,⟨Z3424,Z6751,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4778 u76 76),Z7705,Z599⟩,⟨(R Z1600 u93 93),(R (R Z5389 u90 90) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2646,Z6096,Z2646,Z2646⟩,⟨Z3645,(R Z6839 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z864,(R (R (R Z4930 u14 14) u78 78) u112 112),Z864,Z864⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5498,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2944 57),Z6368,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3859,Z7049,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,Z7266,(R u1 Z43 1)⟩,⟨(R Z1126 u118 118),(R (R Z5034 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2247,(R (R Z5698 u100 100) u117 117),Z2247,Z2247⟩,⟨(R Z3232 u64 64),Z6652,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4607 u107 107) u117 117),Z7535,Z387⟩,⟨Z1378,(R Z5288 u117 117),Z1378,Z1378⟩,⟨(R (R Z2453 u103 103) u107 107),Z5890,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3472,(R Z6769 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4825 u76 76) u93 93),(R Z7744 u28 28),(R u7 Z714 7)⟩,⟨Z1640,(R (R Z5414 u90 90) u117 117),Z1640,Z1640⟩,⟨Z2674,Z6188,Z2674,Z2674⟩,⟨Z3716,Z6859,Z3716,Z3716⟩⟩,⟨⟨(R u20 Z918 20),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1871,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6416,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3881,Z7095,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4291 u90 90),Z7393,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5056 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2264,(R Z5790 u107 107),Z2264,Z2264⟩,⟨Z3324,Z6713,Z3324,Z3324⟩⟩,⟨⟨Z456,Z4676,(R Z7591 u28 28),Z456⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5321 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),Z5982,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z6794,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R Z4862 u76 76),Z7792,(R u71 Z751 71)⟩,⟨(R u1 Z1678 1),Z5442,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2735,Z6252,Z2735,Z2735⟩,⟨Z3762,Z6890,Z3762,Z3762⟩⟩,⟨⟨(R u20 Z976 20),(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u102 Z1968 102),(R (R Z5573 u93 93) u117 117),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3022 57),Z6466,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4015 u76 76) u107 107),Z7124,(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4075 u14 14) u78 78) u100 100),Z7193,(R u1 Z12 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z4992 u14 14) u78 78) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2151,(R Z5639 u117 117),Z2151,Z2151⟩,⟨Z3106,(R Z6544 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4407 u93 93) u117 117),(R Z7451 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R (R Z5231 u93 93) u117 117),Z1235,Z1235⟩,⟨Z2342,(R Z5817 u112 112),Z2342,Z2342⟩,⟨Z3380,Z6737,Z3380,Z3380⟩⟩,⟨⟨Z547,(R (R (R Z4743 u14 14) u76 76) u78 78),(R Z7648 u28 28),Z547⟩,⟨Z1569,(R (R Z5357 u90 90) u100 100),Z1569,Z1569⟩,⟨Z2616,Z6048,Z2616,Z2616⟩,⟨Z3615,(R Z6819 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4894 u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5480 u107 107),Z1758,Z1758⟩,⟨(R u120 Z2860 120),Z6340,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3823,(R Z6999 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4107 u14 14) u78 78) u117 117),Z7225,(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5020 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2196,(R (R Z5675 u100 100) u107 107),Z2196,Z2196⟩,⟨(R u62 Z3182 62),Z6608,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4498 u100 100) u117 117),(R Z7512 u28 28),(R u71 Z324 71)⟩,⟨Z1359,(R Z5256 u100 100),Z1359,Z1359⟩,⟨Z2409,(R Z5845 u112 112),Z2409,Z2409⟩,⟨Z3430,Z6755,Z3430,Z3430⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4785 u76 76) u90 90) u93 93),Z7715,(R Z621 u14 14)⟩,⟨(R Z1605 u93 93),(R (R Z5393 u90 90) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2657,Z6112,Z2657,Z2657⟩,⟨Z3653,(R Z6844 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z4935 u14 14) u78 78),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1822,(R Z5505 u117 117),Z1822,Z1822⟩,⟨(R u57 Z2948 57),Z6380,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3863,Z7071,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4259 u90 90) u93 93),Z7290,(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5038 u14 14) u78 78) u112 112) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2251,(R Z5707 u100 100),Z2251,Z2251⟩,⟨Z3256,Z6672,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z402 1),Z4630,Z7562,(R u1 Z402 1)⟩,⟨Z1385,Z5298,Z1385,Z1385⟩,⟨(R (R Z2475 u40 40) u64 64),Z5930,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3509,Z6776,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4831 u76 76) u112 112),(R Z7748 u28 28),(R u7 Z722 7)⟩,⟨Z1649,(R Z5423 u93 93),Z1649,Z1649⟩,⟨(R u20 Z2681 20),Z6202,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3725,Z6865,Z3725,Z3725⟩⟩,⟨⟨Z928,(R (R Z4953 u14 14) u78 78),Z928,Z928⟩,⟨(R Z1894 u38 38),(R Z5543 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2964 121),Z6428,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3886,Z7100,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4312 u90 90),Z7403,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5198 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5795 u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3331,Z6717,Z3331,Z3331⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4696 u117 117),(R Z7596 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1459,(R (R Z5332 u90 90) u93 93),Z1459,Z1459⟩,⟨Z2570,(R Z5990 u28 28),Z2570,Z2570⟩,⟨Z3568,Z6798,Z3568,Z3568⟩⟩,⟨⟨Z768,(R (R (R Z4869 u76 76) u107 107) u112 112),Z7814,Z768⟩,⟨(R u65 Z1695 65),(R (R Z5447 u100 100) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2745,Z6268,Z2745,Z2745⟩,⟨Z3776,(R Z6949 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z983 20),(R (R (R (R Z4972 u14 14) u78 78) u93 93) u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1993 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6486,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4030 u76 76),Z7145,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4087 u14 14) u78 78) u107 107),Z7200,(R u1 Z18 1)⟩,⟨Z1076,(R (R (R Z4996 u14 14) u78 78) u100 100),Z1076,Z1076⟩,⟨Z2162,(R Z5649 u117 117),Z2162,Z2162⟩,⟨(R Z3119 u128 128),(R Z6562 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4422 u100 100),Z7472,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5238 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z5827,Z2347,Z2347⟩,⟨Z3386,Z6742,Z3386,Z3386⟩⟩,⟨⟨Z553,(R (R (R (R Z4747 u14 14) u76 76) u78 78) u117 117),(R Z7689 u28 28),Z553⟩,⟨Z1579,(R Z5374 u90 90),Z1579,Z1579⟩,⟨Z2630,(R Z6064 u28 28),Z2630,Z2630⟩,⟨Z3620,Z6826,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R Z5484 u117 117),Z1770,Z1770⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6352,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3833,Z7037,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4116 u14 14) u78 78),Z7245,(R u65 Z34 65)⟩,⟨Z1108,(R (R (R Z5024 u14 14) u78 78) u107 107),Z1108,Z1108⟩,⟨Z2209,(R (R Z5683 u100 100) u117 117),Z2209,Z2209⟩,⟨(R u126 Z3199 126),Z6624,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4570,(R Z7522 u28 28),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),Z5276,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2418,(R Z5853 u117 117),Z2418,Z2418⟩,⟨Z3443,Z6760,Z3443,Z3443⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7734 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5401 u90 90) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z6136,Z2662,Z2662⟩,⟨Z3665,Z6849,Z3665,Z3665⟩⟩,⟨⟨Z909,(R (R (R Z4939 u14 14) u78 78) u90 90),Z909,Z909⟩,⟨Z1832,(R Z5513 u93 93),Z1832,Z1832⟩,⟨(R u121 Z2952 121),Z6398,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3873,Z7078,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4268 u90 90) u100 100),(R Z7310 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,(R Z5769 u112 112),Z2255,Z2255⟩,⟨(R Z3260 u128 128),Z6694,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4645,(R Z7578 u28 28),(R u65 Z422 65)⟩,⟨Z1390,Z5305,Z1390,Z1390⟩,⟨Z2507,Z5960,Z2507,Z2507⟩,⟨Z3521,(R Z6783 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z7753 u28 28),(R u71 Z736 71)⟩,⟨(R Z1657 u128 128),(R (R Z5427 u93 93) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2694,Z6220,Z2694,Z2694⟩,⟨Z3741,Z6870,Z3741,Z3741⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4958 u14 14) u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6444,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R (R Z3975 u14 14) u76 76) u78 78),Z7105,(R (R (R Z3975 u14 14) u76 76) u78 78),(R (R (R Z3975 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4350,Z7412,(R u20 Z160 20)⟩,⟨Z1177,(R Z5206 u90 90),Z1177,Z1177⟩,⟨Z2299,(R (R Z5800 u107 107) u112 112),Z2299,Z2299⟩,⟨Z3339,(R Z6721 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z503,Z4707,Z7610,Z503⟩,⟨(R Z1470 u30 30),(R (R Z5338 u90 90) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2584,Z6000,Z2584,Z2584⟩,⟨Z3574,Z6806,Z3574,Z3574⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4875 u76 76) u107 107),Z7828,(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5452 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6288,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3784,Z6957,Z3784,Z3784⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R (R Z4977 u14 14) u78 78) u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2083,(R (R Z5589 u100 100) u107 107),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6500,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4046 u76 76),Z7161,(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4092 u14 14) u78 78),Z7207,(R u65 Z22 65)⟩,⟨Z1083,(R (R (R Z5001 u14 14) u78 78) u100 100),Z1083,Z1083⟩,⟨Z2175,(R Z5666 u100 100),Z2175,Z2175⟩,⟨Z3124,Z6576,Z3124,Z3124⟩⟩,⟨⟨(R Z270 u38 38),Z4450,Z7490,(R Z270 u38 38)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5243 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),(R Z5833 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,Z6747,Z3415,Z3415⟩⟩,⟨⟨Z561,(R Z4769 u76 76),(R Z7694 u28 28),Z561⟩,⟨Z1588,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1588,Z1588⟩,⟨Z2637,Z6080,Z2637,Z2637⟩,⟨Z3637,Z6832,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4925 u14 14) u78 78) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z5489 u112 112),Z1790,Z1790⟩,⟨(R u57 Z2939 57),Z6360,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3840,(R Z7043 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4219 u107 107),(R Z7254 u28 28),(R u1 Z39 1)⟩,⟨Z1116,(R (R (R Z5029 u14 14) u78 78) u112 112),Z1116,Z1116⟩,⟨Z2243,(R (R Z5692 u100 100) u112 112),Z2243,Z2243⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6644,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4596 u107 107) u112 112),(R Z7527 u28 28),(R u7 Z337 7)⟩,⟨Z1373,(R Z5283 u107 107),Z1373,Z1373⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z5859 u117 117),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3449,Z6765,Z3449,Z3449⟩⟩,⟨⟨Z705,(R (R (R Z4814 u76 76) u93 93) u100 100),(R Z7739 u28 28),Z705⟩,⟨Z1634,(R Z5406 u90 90),Z1634,Z1634⟩,⟨Z2666,Z6172,Z2666,Z2666⟩,⟨Z3707,Z6854,Z3707,Z3707⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4944 u14 14) u78 78) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1839 u40 40),(R Z5520 u93 93),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2956 121),(R Z6409 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3877,(R Z7085 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4279 u90 90) u107 107),(R Z7354 u28 28),Z88⟩,⟨(R u7 Z1148 7),(R (R Z5049 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,Z5777,Z2259,Z2259⟩,⟨Z3320,Z6704,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),(R Z4654 u112 112),Z7586,(R u65 Z430 65)⟩,⟨Z1427,Z5312,Z1427,Z1427⟩,⟨(R u57 Z2518 57),Z5972,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z6789,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4847 u76 76) u100 100),(R Z7766 u28 28),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5435,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2722,Z6236,Z2722,Z2722⟩,⟨Z3757,Z6880,Z3757,Z3757⟩⟩,⟨⟨Z969,(R (R (R Z4962 u14 14) u78 78) u117 117),Z969,Z969⟩,⟨(R u102 Z1957 102),(R Z5561 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3018,(R Z6456 u28 28),Z3018,Z3018⟩,⟨(R Z3998 u76 76),Z7116,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4376 u93 93) u100 100),Z7420,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u20 Z1193 20),Z5216,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2310,(R Z5805 u107 107),Z2310,Z2310⟩,⟨Z3353,Z6728,Z3353,Z3353⟩⟩,⟨⟨Z518,Z4732,Z7616,Z518⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5347 u90 90),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2590,Z6016,Z2590,Z2590⟩,⟨Z3591,Z6810,Z3591,Z3591⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R Z4883 u76 76) u112 112),Z7851,(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R Z1735 u38 38),Z5468,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2839,Z6304,Z2839,Z2839⟩,⟨Z3792,(R Z6972 u28 28),Z3792,Z3792⟩⟩,⟨⟨Z1034,(R (R (R Z4982 u14 14) u78 78) u107 107),Z1034,Z1034⟩,⟨(R u121 Z2115 121),(R Z5597 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z6508,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4060 u14 14) u78 78) u90 90),Z7170,(R (R (R Z4060 u14 14) u78 78) u90 90),(R (R (R Z4060 u14 14) u78 78) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4070 u14 14) u78 78),Z7185,(R u1 Z6 1)⟩,⟨Z1049,(R (R (R Z4987 u14 14) u78 78) u117 117),Z1049,Z1049⟩,⟨(R Z2131 u107 107),Z5631,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6528,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4400 u93 93),(R Z7446 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1217 120),(R (R Z5223 u93 93) u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2325,(R (R Z5812 u107 107) u117 117),Z2325,Z2325⟩,⟨Z3375,Z6734,Z3375,Z3375⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100),Z7636,(R (R Z543 u76 76) u107 107)⟩,⟨Z1560,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1560,Z1560⟩,⟨(R Z2611 u118 118),Z6036,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3610,Z6816,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R Z4889 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1755 102),(R Z5476 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2851,Z6324,Z2851,Z2851⟩,⟨Z3809,Z6988,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4100 u14 14) u78 78),Z7219,(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),(R (R Z5016 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2187,(R (R Z5672 u100 100) u107 107),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6600,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4486 u100 100) u112 112),(R Z7502 u28 28),(R u7 Z305 7)⟩,⟨Z1352,(R (R Z5251 u100 100) u112 112),Z1352,Z1352⟩,⟨Z2402,(R Z5841 u112 112),Z2402,Z2402⟩,⟨Z3425,Z6752,Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z4779 u76 76),Z7708,Z615⟩,⟨(R Z1601 u93 93),(R (R Z5390 u90 90) u112 112),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2647,Z6100,Z2647,Z2647⟩,⟨Z3647,(R Z6840 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z4931 u14 14) u78 78),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5499 u117 117),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z6370,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3860,Z7051,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4250,Z7270,(R u1 Z44 1)⟩,⟨(R Z1127 u118 118),(R (R Z5035 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2248,(R Z5700 u100 100),Z2248,Z2248⟩,⟨(R Z3233 u64 64),Z6658,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4614 u107 107),Z7548,(R u1 Z389 1)⟩,⟨Z1379,(R Z5292 u112 112),Z1379,Z1379⟩,⟨Z2455,Z5902,Z2455,Z2455⟩,⟨Z3501,Z6770,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4826 u76 76) u100 100),(R Z7745 u28 28),(R u7 Z716 7)⟩,⟨Z1643,(R Z5418 u93 93),Z1643,Z1643⟩,⟨(R u20 Z2675 20),Z6192,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3718,Z6860,Z3718,Z3718⟩⟩,⟨⟨(R u20 Z919 20),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1885,(R (R Z5530 u93 93) u100 100),Z1885,Z1885⟩,⟨(R u121 Z2961 121),Z6420,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3882,Z7096,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4294 u90 90),Z7398,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5193 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z5791 u107 107),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3325,Z6714,Z3325,Z3325⟩⟩,⟨⟨(R Z462 u14 14),Z4688,(R Z7593 u28 28),(R Z462 u14 14)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5323 u90 90) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2548 121),Z5984,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z6795,Z3563,Z3563⟩⟩,⟨⟨Z754,(R (R Z4864 u76 76) u117 117),Z7799,Z754⟩,⟨(R u65 Z1689 65),(R Z5444 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2740,(R Z6256 u28 28),Z2740,Z2740⟩,⟨Z3763,Z6895,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z977 20),(R (R (R Z4969 u14 14) u78 78) u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5577 u93 93) u117 117),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3029 57),Z6468,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4018 u76 76),Z7126,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4076 u14 14) u78 78) u100 100),Z7194,(R u1 Z15 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2157,Z5642,Z2157,Z2157⟩,⟨Z3107,(R Z6548 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),Z7461,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5233 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2344,(R Z5818 u112 112),Z2344,Z2344⟩,⟨Z3382,(R Z6738 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z548,(R (R (R (R Z4744 u14 14) u76 76) u78 78) u112 112),(R Z7650 u28 28),Z548⟩,⟨Z1574,(R (R Z5358 u90 90) u100 100),Z1574,Z1574⟩,⟨Z2619,Z6052,Z2619,Z2619⟩,⟨Z3616,Z6820,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R Z4897 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1762 u100 100),(R Z5481 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2877 u103 103) u117 117),Z6344,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3824,(R Z7000 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4108 u14 14) u78 78) u117 117),Z7240,(R u65 Z31 65)⟩,⟨Z1104,(R (R (R Z5021 u14 14) u78 78) u107 107),Z1104,Z1104⟩,⟨Z2198,(R (R Z5678 u100 100) u107 107),Z2198,Z2198⟩,⟨(R u62 Z3191 62),Z6614,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4508 u100 100),Z7515,(R u71 Z325 71)⟩,⟨Z1360,(R Z5257 u100 100),Z1360,Z1360⟩,⟨Z2412,(R Z5846 u112 112),Z2412,Z2412⟩,⟨Z3433,Z6756,Z3433,Z3433⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4787 u76 76) u90 90) u100 100),Z7716,(R Z623 u14 14)⟩,⟨Z1606,(R Z5395 u90 90),Z1606,Z1606⟩,⟨Z2658,Z6116,Z2658,Z2658⟩,⟨Z3656,(R Z6845 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4936 u14 14) u78 78),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1826,Z5508,Z1826,Z1826⟩,⟨(R u121 Z2949 121),Z6392,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3864,(R Z7072 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4264 u90 90),Z7294,(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5040 u14 14) u78 78) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2252,(R (R Z5754 u107 107) u112 112),Z2252,Z2252⟩,⟨Z3257,Z6689,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z415 65),Z4632,Z7563,(R u65 Z415 65)⟩,⟨Z1386,(R Z5299 u117 117),Z1386,Z1386⟩,⟨(R Z2477 u64 64),Z5942,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3512,Z6779,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R Z4832 u76 76),(R Z7750 u28 28),(R u7 Z723 7)⟩,⟨(R Z1654 u128 128),(R (R Z5424 u93 93) u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u20 Z2682 20),Z6204,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3735,Z6866,Z3735,Z3735⟩⟩,⟨⟨Z943,(R (R (R Z4954 u14 14) u78 78) u100 100),Z943,Z943⟩,⟨(R Z1895 u38 38),(R (R Z5544 u93 93) u112 112),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6434,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z3895 u76 76),Z7101,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4322 u100 100),Z7404,Z141⟩,⟨(R u71 Z1172 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R Z5796 u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3333,Z6718,Z3333,Z3333⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4702,Z7603,(R (R Z491 u78 78) u90 90)⟩,⟨Z1461,(R (R (R Z5333 u90 90) u93 93) u112 112),Z1461,Z1461⟩,⟨Z2576,(R Z5992 u28 28),Z2576,Z2576⟩,⟨Z3569,Z6799,Z3569,Z3569⟩⟩,⟨⟨Z775,(R (R Z4870 u76 76) u107 107),Z7815,Z775⟩,⟨(R u65 Z1698 65),(R Z5448 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2777 62),Z6272,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,Z6952,Z3778,Z3778⟩⟩,⟨⟨(R u20 Z986 20),(R (R (R Z4973 u14 14) u78 78) u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1995 7),(R (R Z5583 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z6488,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4032 u76 76),Z7150,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4088 u14 14) u78 78) u107 107),Z7202,(R u65 Z19 65)⟩,⟨Z1077,(R (R (R Z4997 u14 14) u78 78) u100 100),Z1077,Z1077⟩,⟨Z2164,Z5652,Z2164,Z2164⟩,⟨(R Z3120 u128 128),(R Z6564 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z247,(R Z4434 u107 107),Z7483,Z247⟩,⟨(R u121 Z1276 121),Z5239,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,(R Z5828 u117 117),Z2348,Z2348⟩,⟨Z3388,Z6744,Z3388,Z3388⟩⟩,⟨⟨Z555,(R (R (R Z4749 u14 14) u76 76) u78 78),(R Z7690 u28 28),Z555⟩,⟨Z1584,(R (R Z5375 u90 90) u112 112),Z1584,Z1584⟩,⟨Z2632,Z6068,Z2632,Z2632⟩,⟨Z3632,(R Z6829 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4922 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z5486,Z1773,Z1773⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6354,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3835,Z7038,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4119 u14 14) u78 78),Z7246,(R u1 Z36 1)⟩,⟨Z1110,(R (R (R (R Z5025 u14 14) u78 78) u107 107) u117 117),Z1110,Z1110⟩,⟨Z2210,(R Z5686 u100 100),Z2210,Z2210⟩,⟨(R u126 Z3205 126),Z6628,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4590 u107 107),(R Z7523 u28 28),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1369,(R Z5277 u107 107),Z1369,Z1369⟩,⟨Z2425,Z5855,Z2425,Z2425⟩,⟨Z3445,Z6761,Z3445,Z3445⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4797 u76 76) u90 90),(R Z7735 u28 28),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5402 u90 90) u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2663,Z6138,Z2663,Z2663⟩,⟨Z3666,Z6850,Z3666,Z3666⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,(R Z5516 u93 93),Z1833,Z1833⟩,⟨(R u121 Z2953 121),Z6400,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3874,Z7080,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4274 u90 90),Z7318,(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R (R Z5045 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,(R Z5772 u112 112),Z2256,Z2256⟩,⟨(R Z3261 u128 128),Z6695,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4646,Z7579,(R u65 Z424 65)⟩,⟨Z1391,Z5306,Z1391,Z1391⟩,⟨(R u57 Z2509 57),Z5962,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z6784,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R Z7757 u28 28),(R u71 Z739 71)⟩,⟨(R Z1658 u128 128),(R Z5429 u93 93),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2697 120),Z6224,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3752,Z6871,Z3752,Z3752⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4959 u14 14) u78 78) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5557 u93 93) u107 107),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6446,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z3976 u14 14) u76 76) u78 78),Z7106,(R (R (R Z3976 u14 14) u76 76) u78 78),(R (R (R Z3976 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4352,(R Z7413 u28 28),(R u20 Z161 20)⟩,⟨Z1182,(R Z5207 u90 90),Z1182,Z1182⟩,⟨Z2304,(R (R Z5801 u107 107) u112 112),Z2304,Z2304⟩,⟨Z3341,Z6722,Z3341,Z3341⟩⟩,⟨⟨Z514,Z4708,Z7612,Z514⟩,⟨(R Z1471 u30 30),(R (R Z5340 u90 90) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2585,Z6004,Z2585,Z2585⟩,⟨Z3575,Z6807,Z3575,Z3575⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4876 u76 76) u112 112),Z7830,(R Z780 u14 14)⟩,⟨Z1712,(R Z5453 u100 100),Z1712,Z1712⟩,⟨Z2825,Z6292,Z2825,Z2825⟩,⟨Z3786,Z6960,Z3786,Z3786⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R (R Z4978 u14 14) u78 78) u93 93),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2086 57),(R (R Z5591 u100 100) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z6502,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4055 u14 14) u78 78),Z7162,(R (R Z4055 u14 14) u78 78),(R (R Z4055 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4094 u14 14) u78 78) u112 112),Z7211,(R u65 Z23 65)⟩,⟨Z1088,(R (R (R Z5012 u14 14) u78 78) u107 107),Z1088,Z1088⟩,⟨Z2177,(R Z5667 u100 100),Z2177,Z2177⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6580,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4452,(R Z7491 u28 28),(R (R Z271 u14 14) u38 38)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5245,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),(R Z5834 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3417,Z6748,Z3417,Z3417⟩⟩,⟨⟨Z564,(R (R Z4770 u76 76) u93 93),(R Z7695 u28 28),Z564⟩,⟨Z1589,(R (R Z5384 u90 90) u107 107),Z1589,Z1589⟩,⟨Z2639,Z6086,Z2639,Z2639⟩,⟨Z3641,Z6835,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4927 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5492 u112 112),Z1791,Z1791⟩,⟨(R u57 Z2940 57),(R Z6362 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3841,Z7044,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4238 u117 117),(R Z7255 u28 28),(R u1 Z40 1)⟩,⟨Z1119,(R (R Z5030 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2244,(R Z5693 u100 100),Z2244,Z2244⟩,⟨Z3211,Z6646,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z339 7),(R Z4598 u107 107),(R Z7528 u28 28),(R u7 Z339 7)⟩,⟨Z1375,(R Z5284 u107 107),Z1375,Z1375⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z5868,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3469,Z6766,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4818 u76 76) u93 93),(R Z7740 u28 28),(R u7 Z707 7)⟩,⟨Z1635,(R Z5407 u90 90),Z1635,Z1635⟩,⟨Z2668,Z6176,Z2668,Z2668⟩,⟨Z3708,Z6855,Z3708,Z3708⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R (R Z4945 u14 14) u78 78) u90 90) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1842,(R (R Z5522 u93 93) u100 100),Z1842,Z1842⟩,⟨(R u121 Z2957 121),(R Z6410 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3878,Z7091,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4280 u90 90) u107 107),(R Z7355 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5050 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2260,Z5781,Z2260,Z2260⟩,⟨Z3321,Z6708,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R Z4668 u112 112),(R Z7588 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5315 u90 90) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2535 121),Z5974,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z6790,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4848 u76 76) u100 100),(R Z7768 u28 28),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5438,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2723,Z6240,Z2723,Z2723⟩,⟨Z3758,Z6881,Z3758,Z3758⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z4964 u14 14) u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5562 u93 93) u117 117),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u57 Z3019 57),Z6460,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7120,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4384 u93 93),Z7421,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u20 Z1194 20),Z5217,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2313,(R Z5806 u107 107),Z2313,Z2313⟩,⟨Z3355,Z6729,Z3355,Z3355⟩⟩,⟨⟨Z519,(R (R (R Z4734 u14 14) u76 76) u78 78),Z7622,Z519⟩,⟨Z1553,(R (R Z5348 u90 90) u117 117),Z1553,Z1553⟩,⟨Z2596,Z6020,Z2596,Z2596⟩,⟨Z3593,Z6811,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R (R Z4884 u76 76) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨Z1736,(R Z5469 u117 117),Z1736,Z1736⟩,⟨Z2840,Z6308,Z2840,Z2840⟩,⟨Z3801,Z6975,Z3801,Z3801⟩⟩,⟨⟨Z1038,(R (R Z4983 u14 14) u78 78),Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R Z5608 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u107 107),Z6512,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4063 u14 14) u78 78),Z7172,(R (R Z4063 u14 14) u78 78),(R (R Z4063 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4071 u14 14) u78 78),Z7188,(R u1 Z9 1)⟩,⟨Z1050,(R (R Z4989 u14 14) u78 78),Z1050,Z1050⟩,⟨Z2136,(R Z5632 u112 112),Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),Z6532,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4402 u93 93),(R Z7449 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5225 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2334,(R (R Z5813 u107 107) u117 117),Z2334,Z2334⟩,⟨Z3376,Z6735,Z3376,Z3376⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4741 u14 14) u76 76) u78 78),Z7639,(R (R Z544 u76 76) u107 107)⟩,⟨Z1566,(R (R Z5355 u90 90) u100 100),Z1566,Z1566⟩,⟨(R Z2612 u118 118),Z6040,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3613,Z6817,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4890 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1756 102),(R (R Z5477 u107 107) u117 117),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 Z2856 120),Z6328,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3817,Z6990,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4103 u14 14) u78 78),Z7223,(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5017 u14 14) u78 78) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2188,(R (R (R Z5673 u100 100) u107 107) u112 112),Z2188,Z2188⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6602,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4488 u100 100) u112 112),Z7505,(R u7 Z308 7)⟩,⟨Z1353,(R Z5252 u100 100),Z1353,Z1353⟩,⟨Z2404,(R Z5842 u112 112),Z2404,Z2404⟩,⟨Z3427,Z6753,Z3427,Z3427⟩⟩,⟨⟨Z618,(R (R Z4780 u76 76) u117 117),Z7710,Z618⟩,⟨(R Z1602 u93 93),(R Z5391 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2649,Z6104,Z2649,Z2649⟩,⟨Z3649,(R Z6841 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4932 u14 14) u78 78),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1820,Z5502,Z1820,Z1820⟩,⟨(R u57 Z2946 57),Z6374,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3861,Z7057,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4251,Z7287,(R u65 Z62 65)⟩,⟨(R Z1128 u118 118),(R (R (R Z5036 u14 14) u78 78) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2249,(R Z5701 u100 100),Z2249,Z2249⟩,⟨(R Z3234 u64 64),Z6664,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4616 u107 107),Z7550,(R u1 Z392 1)⟩,⟨Z1381,(R Z5293 u112 112),Z1381,Z1381⟩,⟨Z2458,Z5906,Z2458,Z2458⟩,⟨Z3503,Z6772,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4828 u76 76),(R Z7746 u28 28),(R u7 Z719 7)⟩,⟨Z1644,(R (R Z5419 u93 93) u100 100),Z1644,Z1644⟩,⟨(R u20 Z2676 20),(R Z6196 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3719,Z6861,Z3719,Z3719⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1888,(R (R Z5531 u93 93) u100 100),Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z6422,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3883,(R Z7097 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4296 u90 90),Z7400,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5195 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R Z5792 u107 107) u117 117),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3326,Z6715,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4691,(R Z7594 u28 28),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5325 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2556 u117 117),Z5986,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3564,(R Z6796 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z758,(R Z4866 u76 76),Z7801,Z758⟩,⟨(R u65 Z1692 65),(R (R Z5445 u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2741,Z6260,Z2741,Z2741⟩,⟨Z3764,Z6899,Z3764,Z3764⟩⟩,⟨⟨(R u20 Z980 20),(R (R (R (R Z4970 u14 14) u78 78) u93 93) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1990 7),(R Z5579 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),Z6472,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4022 u76 76) u112 112),Z7127,(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4083 u14 14) u78 78),Z7198,(R u1 Z16 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z4994 u14 14) u78 78) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2159,(R Z5643 u117 117),Z2159,Z2159⟩,⟨Z3117,(R Z6554 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4418 u93 93),Z7466,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5234 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2345,(R Z5821 u112 112),Z2345,Z2345⟩,⟨Z3384,Z6739,Z3384,Z3384⟩⟩,⟨⟨Z550,(R (R (R Z4745 u14 14) u76 76) u78 78),Z7683,Z550⟩,⟨Z1577,(R (R Z5361 u90 90) u100 100),Z1577,Z1577⟩,⟨Z2620,Z6056,Z2620,Z2620⟩,⟨Z3618,Z6822,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4899 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5482,Z1765,Z1765⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6348,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3825,Z7032,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4114 u14 14) u78 78),Z7241,(R u65 Z32 65)⟩,⟨Z1105,(R (R (R (R Z5022 u14 14) u78 78) u107 107) u112 112),Z1105,Z1105⟩,⟨Z2204,(R (R Z5679 u100 100) u107 107),Z2204,Z2204⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6620,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4511 u100 100),Z7518,(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),Z5272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2413,(R (R Z5848 u112 112) u117 117),Z2413,Z2413⟩,⟨Z3437,Z6757,Z3437,Z3437⟩⟩,⟨⟨Z625,(R (R (R Z4790 u76 76) u90 90) u107 107),Z7727,Z625⟩,⟨Z1614,(R Z5396 u90 90),Z1614,Z1614⟩,⟨Z2660,Z6120,Z2660,Z2660⟩,⟨Z3661,(R Z6846 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z882,(R (R (R Z4937 u14 14) u78 78) u90 90),Z882,Z882⟩,⟨Z1827,(R (R Z5509 u93 93) u100 100),Z1827,Z1827⟩,⟨(R u121 Z2950 121),Z6394,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3866,Z7073,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4266 u90 90) u100 100),Z7298,(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5041 u14 14) u78 78) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,(R Z5756 u107 107),Z2253,Z2253⟩,⟨(R Z3258 u128 128),Z6690,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4636 u117 117),Z7564,(R u65 Z418 65)⟩,⟨Z1388,Z5301,Z1388,Z1388⟩,⟨(R (R Z2479 u40 40) u64 64),Z5950,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3515,Z6780,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4834 u76 76) u117 117),(R Z7751 u28 28),(R u7 Z725 7)⟩,⟨(R Z1655 u128 128),(R Z5425 u93 93),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u20 Z2686 20),Z6208,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3737,Z6867,Z3737,Z3737⟩⟩,⟨⟨Z958,(R (R Z4956 u14 14) u78 78),Z958,Z958⟩,⟨Z1897,(R (R Z5547 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6440,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z3898 u14 14) u78 78),Z7103,(R (R Z3898 u14 14) u78 78),(R (R Z3898 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4334 u107 107),Z7407,(R u20 Z157 20)⟩,⟨(R u71 Z1174 71),(R Z5200 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z5797 u107 107) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3335,Z6719,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4704,Z7605,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1464,(R (R Z5335 u90 90) u93 93),Z1464,Z1464⟩,⟨Z2581,Z5996,Z2581,Z2581⟩,⟨Z3570,Z6802,Z3570,Z3570⟩⟩,⟨⟨Z777,(R (R (R Z4872 u76 76) u107 107) u117 117),Z7822,Z777⟩,⟨(R u65 Z1700 65),(R Z5449 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2781 62),Z6280,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3780,Z6955,Z3780,Z3780⟩⟩,⟨⟨(R u20 Z989 20),(R (R (R Z4974 u14 14) u78 78) u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1996 7),(R Z5586 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6492,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4035 u76 76) u117 117),Z7154,(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4089 u14 14) u78 78),Z7204,(R u65 Z20 65)⟩,⟨Z1079,(R (R (R (R Z4998 u14 14) u78 78) u100 100) u117 117),Z1079,Z1079⟩,⟨Z2166,(R (R Z5663 u100 100) u107 107),Z2166,Z2166⟩,⟨Z3121,(R Z6568 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R Z268 u14 14),Z4446,Z7484,(R Z268 u14 14)⟩,⟨(R u121 Z1277 121),Z5241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z5830,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,Z6745,Z3390,Z3390⟩⟩,⟨⟨Z557,(R (R (R Z4750 u14 14) u76 76) u78 78),(R Z7691 u28 28),Z557⟩,⟨Z1585,(R Z5380 u90 90),Z1585,Z1585⟩,⟨Z2634,Z6072,Z2634,Z2634⟩,⟨Z3633,Z6830,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4923 u14 14) u78 78) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5487,Z1787,Z1787⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6356,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3837,Z7040,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4191 u90 90),(R Z7249 u28 28),(R u1 Z37 1)⟩,⟨Z1113,(R (R (R Z5027 u14 14) u78 78) u107 107),Z1113,Z1113⟩,⟨Z2212,(R (R Z5687 u100 100) u112 112),Z2212,Z2212⟩,⟨(R u126 Z3206 126),Z6632,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4592 u107 107),(R Z7524 u28 28),(R u7 Z335 7)⟩,⟨Z1370,(R Z5279 u107 107),Z1370,Z1370⟩,⟨Z2427,Z5856,Z2427,Z2427⟩,⟨Z3446,Z6762,Z3446,Z3446⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4807 u76 76),(R Z7737 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5403 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z6155,Z2664,Z2664⟩,⟨Z3668,Z6852,Z3668,Z3668⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4942 u14 14) u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1834,(R (R Z5517 u93 93) u117 117),Z1834,Z1834⟩,⟨(R u121 Z2954 121),Z6404,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3875,Z7082,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4276 u90 90),(R Z7322 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R (R Z5046 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2257,Z5774,Z2257,Z2257⟩,⟨Z3318,Z6696,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),Z4648,Z7581,(R u65 Z427 65)⟩,⟨Z1392,(R Z5308 u117 117),Z1392,Z1392⟩,⟨(R u57 Z2512 57),Z5964,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z6785,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4843 u76 76) u100 100),(R Z7763 u28 28),(R u71 Z740 71)⟩,⟨Z1659,(R Z5430 u93 93),Z1659,Z1659⟩,⟨(R u120 Z2703 120),Z6228,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3754,Z6878,Z3754,Z3754⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4960 u14 14) u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5558 u93 93) u107 107),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6448,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7107,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z163,Z4364,Z7416,Z163⟩,⟨(R u20 Z1183 20),(R Z5213 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2306,(R Z5802 u107 107),Z2306,Z2306⟩,⟨Z3351,Z6724,Z3351,Z3351⟩⟩,⟨⟨Z515,(R Z4716 u117 117),Z7614,Z515⟩,⟨(R Z1472 u30 30),(R Z5344 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2586,Z6008,Z2586,Z2586⟩,⟨Z3579,(R Z6808 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z783,(R (R Z4879 u76 76) u117 117),Z7838,Z783⟩,⟨Z1726,(R Z5466 u112 112),Z1726,Z1726⟩,⟨Z2836,Z6296,Z2836,Z2836⟩,⟨Z3787,(R Z6961 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z1023,(R (R (R Z4979 u14 14) u78 78) u100 100),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5592 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z6504,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4056 u14 14) u78 78),Z7167,(R (R Z4056 u14 14) u78 78),(R (R Z4056 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4095 u14 14) u78 78) u112 112),Z7213,(R u65 Z24 65)⟩,⟨Z1089,(R (R Z5013 u14 14) u78 78),Z1089,Z1089⟩,⟨Z2183,(R (R Z5668 u100 100) u117 117),Z2183,Z2183⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6588,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u102 Z292 102),Z4464,Z7494,(R u102 Z292 102)⟩,⟨(R Z1312 u28 28),Z5246,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5837,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3420,Z6749,Z3420,Z3420⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4772 u76 76) u100 100),(R Z7696 u28 28),(R Z569 u28 28)⟩,⟨Z1597,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1597,Z1597⟩,⟨Z2642,Z6092,Z2642,Z2642⟩,⟨Z3642,Z6836,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4928 u14 14) u78 78) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5494,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2941 57),(R Z6363 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3854,Z7045,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4240 u117 117),Z7262,(R u1 Z41 1)⟩,⟨(R Z1124 u118 118),(R (R Z5031 u14 14) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2245,(R Z5696 u100 100),Z2245,Z2245⟩,⟨Z3229,Z6648,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z340 7),(R Z4602 u107 107),(R Z7529 u28 28),(R u7 Z340 7)⟩,⟨Z1376,Z5286,Z1376,Z1376⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z5871 u117 117),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3470,Z6767,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4820 u76 76) u93 93),(R Z7741 u28 28),(R u7 Z710 7)⟩,⟨Z1637,(R (R Z5408 u90 90) u117 117),Z1637,Z1637⟩,⟨Z2669,Z6180,Z2669,Z2669⟩,⟨Z3713,Z6856,Z3713,Z3713⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4946 u14 14) u78 78) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1843 u40 40),(R (R (R Z5525 u93 93) u100 100) u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2958 121),(R Z6411 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3879,Z7092,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4282 u90 90),(R Z7358 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2261,(R Z5784 u117 117),Z2261,Z2261⟩,⟨Z3322,Z6710,Z3322,Z3322⟩⟩,⟨⟨Z436,(R Z4671 u112 112),(R Z7589 u28 28),Z436⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z5976,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z6791,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4859 u76 76) u107 107),Z7780,(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),(R Z5439 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2731,Z6244,Z2731,Z2731⟩,⟨Z3759,Z6883,Z3759,Z3759⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z4965 u14 14) u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5565 u93 93),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u57 Z3020 57),Z6462,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4012 u76 76),Z7121,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4390 u93 93),Z7437,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1199 20),(R Z5218 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2316,(R (R Z5807 u107 107) u117 117),Z2316,Z2316⟩,⟨Z3359,Z6731,Z3359,Z3359⟩⟩,⟨⟨Z531,(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),Z7627,Z531⟩,⟨Z1554,(R Z5350 u90 90),Z1554,Z1554⟩,⟨Z2602,Z6022,Z2602,Z2602⟩,⟨Z3596,Z6812,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z4885 u76 76) u112 112) u117 117),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨(R u102 Z1743 102),Z5471,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2842,(R Z6312 u28 28),Z2842,Z2842⟩,⟨Z3803,Z6978,Z3803,Z3803⟩⟩,⟨⟨Z1044,(R (R (R Z4984 u14 14) u78 78) u112 112),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R Z5610 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6518,Z3071,Z3071⟩,⟨(R (R Z4064 u14 14) u78 78),Z7173,(R (R Z4064 u14 14) u78 78),(R (R Z4064 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35188 ok35188)
