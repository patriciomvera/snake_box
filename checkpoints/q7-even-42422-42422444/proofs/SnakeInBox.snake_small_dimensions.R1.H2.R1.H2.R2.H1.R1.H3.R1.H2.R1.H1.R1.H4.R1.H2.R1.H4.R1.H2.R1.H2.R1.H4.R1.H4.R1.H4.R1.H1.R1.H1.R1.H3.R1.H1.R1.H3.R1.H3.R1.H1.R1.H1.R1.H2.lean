import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s14084 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130494776941264932) (lf 155653) (lf 155653)) (lf 140750441873584) (lf 2056379) (lf 100067638165556)) (node (node (lf 18143619768329) (lf 1103496271069052996) (lf 18143619768329) (lf 18143619768329)) (lf 62128917192777) (lf 3424565) (lf 116560715481146)) (node (node (lf 1368201) (lf 855785094336987158) (lf 1368201) (lf 1368201)) (lf 7181475939) (lf 3539325) (lf 126458065109076)) (node (lf 99517816152213) (lf 131957436268774) (lf 136354743648356) (lf 16844537868))) (node (node (node (lf 581639) (lf 1103490771497566246) (lf 581639) (lf 581639)) (lf 1630279) (lf 3195139) (lf 123157382692916)) (node (node (lf 2214813717) (lf 1130534363252768862) (lf 2214813717) (lf 2214813717)) (lf 48933972254741) (lf 3522881) (lf 8412724209487914467392)) (node (node (lf 1417261) (lf 104458571202586) (lf 1417261) (lf 1417261)) (lf 65428391780391) (lf 1409068) (lf 8634112179761805312100)) (node (lf 9076653869361651925142) (lf 141303419117745) (lf 8265042148516679974936) (lf 134702523645972))) (node (node (node (lf 2214731789) (lf 138002668585002) (lf 2214731789) (lf 2214731789)) (lf 44535120437257) (lf 3162383) (lf 8486421108292781178934)) (node (node (lf 4362346521) (lf 81366679191564) (lf 4362346521) (lf 4362346521)) (lf 66526426865737) (lf 3490145) (lf 116561655005256)) (node (node (lf 7449468971) (lf 12348637226) (lf 7449468971) (lf 7449468971)) (lf 1974501) (lf 125356540198966) (lf 134699301306376)) (node (lf 16711688377) (lf 2023603) (lf 125354526933016) (lf 134700241453078))) (node (node (node (lf 5704687637) (lf 16443179082) (lf 5704687637) (lf 5704687637)) (lf 15839396045) (lf 3162407) (lf 8634112154473037873206)) (node (node (lf 12148121765) (lf 882809985133166604) (lf 12148121765) (lf 12148121765)) (lf 16779010258) (lf 3359091) (lf 9150593979034708475980)) (node (node (lf 1466419) (lf 891817185730150462) (lf 1466419) (lf 1466419)) (lf 137454793089250) (lf 1638472) (lf 138001058430984)) (node (lf 11732412989545260630046) (lf 8121147495) (lf 8265096202707324796972) (lf 134701180551200)))) (node (node (node (node (lf 548883) (lf 1103490771363348516) (lf 548883) (lf 548883)) (lf 1613893) (lf 2105589) (lf 8265042163909842763828)) (node (node (lf 48930482233353) (lf 1103496271203270726) (lf 48930482233353) (lf 48930482233353)) (lf 132506252353741) (lf 3359031) (lf 9150611983537613340730)) (node (node (lf 1515685) (lf 96760244731930) (lf 1515685) (lf 1515685)) (lf 15772459235) (lf 98966247473176) (lf 131955623329876)) (node (lf 1098979476296204436) (lf 1974385) (lf 136355146301546) (lf 16844668940))) (node (node (node (lf 9740205138888510980100) (lf 137999850078246) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12027736546106405347334) (lf 3318163) (lf 9150666023434607001652)) (node (node (lf 156132798840852) (lf 7674593206973476683784) (lf 156132798840852) (lf 156132798840852)) (lf 12544308436063486509076) (lf 3293511) (lf 126456722931776)) (node (node (lf 26941055082509) (lf 5906186266) (lf 26941055082509) (lf 26941055082509)) (lf 16040911047) (lf 116560312827956) (lf 128658162139236)) (node (lf 106115288719541) (lf 974931) (lf 109961363914776) (lf 137998775828502))) (node (node (node (lf 5435957257) (lf 134702523875376) (lf 5435957257) (lf 5435957257)) (lf 13490512069) (lf 3293455) (lf 8486457137089800208438)) (node (node (lf 87046201075363972919787536) (lf 90162369609740) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 53332287234073) (lf 3457381) (lf 9150611991234194735176)) (node (node (lf 1450033) (lf 1071961172301299754) (lf 1450033) (lf 1450033)) (lf 1974473) (lf 116560715481146) (lf 1130485978969063432)) (node (lf 34638576050203) (lf 1859763) (lf 131951596797976) (lf 16844587034))) (node (node (node (lf 116560313385109) (lf 16443179096) (lf 116560313385109) (lf 116560313385109)) (lf 5436465223) (lf 3309863) (lf 131953610063926)) (node (node (lf 125356406571173) (lf 792714901499101204) (lf 125356406571173) (lf 125356406571173)) (lf 1843297) (lf 3424633) (lf 126457528238156)) (node (node (lf 3959873587) (lf 8781587036667273412678) (lf 3959873587) (lf 3959873587)) (lf 15906726093) (lf 119860995244116) (lf 1130512367248523272)) (node (lf 12886466746) (lf 16712130743) (lf 8486484153190006341676) (lf 16844668960)))) (node (node (node (node (lf 1409359877) (lf 1103512761596231716) (lf 1409359877) (lf 1409359877)) (lf 55531042054213) (lf 17249018097) (lf 8855355988668131672116)) (node (node (lf 101165338640532) (lf 16442392650) (lf 101165338640532) (lf 101165338640532)) (lf 131956429430988) (lf 3440955) (lf 128655343566906)) (node (node (lf 1450121) (lf 90165859352602) (lf 1450121) (lf 1450121)) (lf 1603345245797105700) (lf 119856968712216) (lf 128657491050586)) (node (lf 34638307581975) (lf 17248952559) (lf 8633895965198249279512) (lf 16844931084))) (node (node (node (lf 13423018121) (lf 138000520839210) (lf 13423018121) (lf 13423018121)) (lf 1646665) (lf 3383707) (lf 102266795671606)) (node (node (lf 2214846487) (lf 7231979435594699227144) (lf 2214846487) (lf 2214846487)) (lf 134154714382484) (lf 3424597) (lf 8633995070778330677320)) (node (node (lf 15839109284) (lf 12348751904) (lf 15839109284) (lf 15839109284)) (lf 127008828350631) (lf 1474612) (lf 136354877866086)) (node (lf 106115288719513) (lf 679987) (lf 9150539907251877609496) (lf 1130494776001740822))) (node (node (node (lf 1812127763) (lf 1130512369932877872) (lf 1812127763) (lf 1812127763)) (lf 114912455598217) (lf 3293463) (lf 8412724203990356328502)) (node (node (lf 2886000675) (lf 5905793036) (lf 2886000675) (lf 2886000675)) (lf 52232909905995) (lf 3359083) (lf 9150666034429723279432)) (node (node (lf 62126769446929) (lf 936856486981271620) (lf 62126769446929) (lf 62126769446929)) (lf 61030076801067) (lf 136351925076026) (lf 137997836353544)) (node (lf 1414162721943142426) (lf 991349) (lf 7084387488397454164012) (lf 138000520839194))) (node (node (node (lf 84022336846697872777953286) (lf 1130512370872401982) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7449731147) (lf 3244331) (lf 8043645209526441345082)) (node (node (lf 15503646887) (lf 738671705165398036) (lf 15503646887) (lf 15503646887)) (lf 53332287299617) (lf 3187075) (lf 9150593983432754987092)) (node (lf 12550840499) (lf 15906676941) (lf 125358956118106) (lf 134699301928968)) (node (lf 35738356162593) (lf 2039929) (lf 125355869110316) (lf 138001460477984)))) (node (node (node (node (lf 2483134469) (lf 138001058676774) (lf 2483134469) (lf 2483134469)) (lf 125908377247941) (lf 17248952513) (lf 9150539922645040398388)) (node (node (lf 6107160603) (lf 134704133767248) (lf 6107160603) (lf 6107160603)) (lf 1745107) (lf 3350935) (lf 8412670166292385923136)) (node (node (lf 58827831877675) (lf 5905924122) (lf 58827831877675) (lf 58827831877675)) (lf 1892455) (lf 98967589650476) (lf 125359358771296)) (node (lf 105015777091735) (lf 16175177937) (lf 8855301930079440338968) (lf 137998641610772))) (node (node (node (lf 9887797121270329483268) (lf 138001460477994) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 48933703852103) (lf 3260681) (lf 8265042165009354391606)) (node (node (lf 4228112407) (lf 8781541966586139164680) (lf 4228112407) (lf 4228112407)) (lf 135254024700054) (lf 3277145) (lf 8412670170690432434248)) (node (node (lf 4228259887) (lf 8781505953182282924068) (lf 4228259887) (lf 4228259887)) (lf 1892581) (lf 112162400469046) (lf 137999850315814)) (node (lf 12953526453) (lf 2007251) (lf 8855446045267516456984) (lf 1130507970141470742))) (node (node (node (lf 3556974613) (lf 1103512762401538096) (lf 3556974613) (lf 3556974613)) (lf 58829979639883) (lf 3244321) (lf 8634103147273783115830)) (node (node (lf 10773132750418740527108) (lf 12348375052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1558297154224275530) (lf 3408241) (lf 8855392030659290234956)) (node (node (lf 12953460909) (lf 7305793463174249873470) (lf 12953460909) (lf 12953460909)) (lf 1630361895557480490) (lf 123158187999296) (lf 137997836435464)) (node (lf 1564735) (lf 2040053) (lf 7822320301741961707564) (lf 16844931098))) (node (node (node (lf 12282175639) (lf 1071961172771455038) (lf 12282175639) (lf 12282175639)) (lf 62128917192783) (lf 3244337) (lf 8043699252721969889338)) (node (node (lf 11879637129) (lf 7231979442191768993812) (lf 11879637129) (lf 11879637129)) (lf 140752589668560) (lf 3416479) (lf 9150611997831264501844)) (node (lf 1387172460461703188) (lf 62129856929895) (lf 1785946) (lf 1103512759717183496)) (node (lf 106115691389105) (lf 206716307144792) (lf 9150666019036560490540) (lf 16442392608))))) (node (node (node (node (node (lf 286725) (lf 137999715483684) (lf 286725) (lf 286725)) (lf 4765294659) (lf 3113076) (lf 9150449850652492824628)) (node (node (lf 48930482233367) (lf 134703328460868) (lf 48930482233367) (lf 48930482233367)) (lf 101553901350691461298487312) (lf 3473717) (lf 8265123232001670463546)) (node (node (lf 12416589989) (lf 101165136805910) (lf 12416589989) (lf 12416589989)) (lf 6778806339) (lf 3383707) (lf 9150639019429028773972)) (node (lf 1098979476296319140) (lf 16108085482) (lf 1053968763756265479) (lf 16844587020))) (node (node (node (lf 1122313) (lf 1130512369261789222) (lf 1122313) (lf 1122313)) (lf 12027628456416746422278) (lf 3219847) (lf 125356405981236)) (node (node (lf 2214813709) (lf 828744803935240200) (lf 2214813709) (lf 2214813709)) (lf 12544308436063486623812) (lf 3547567) (lf 9150611986836148224064)) (node (node (lf 26941055131685) (lf 104459510726682) (lf 26941055131685) (lf 26941055131685)) (lf 61029808136231) (lf 100067638165556) (lf 8855473108646722584676)) (node (lf 9076626847213796245654) (lf 9445818464107209818288) (lf 8412616101106624823320) (lf 1103490770289606676))) (node (node (node (lf 3288473613) (lf 16845045802) (lf 3288473613) (lf 3288473613)) (lf 48933166948361) (lf 3211535) (lf 9150503894947532996662)) (node (node (lf 6509830169) (lf 855765297221763084) (lf 6509830169) (lf 6509830169)) (lf 48933972287513) (lf 3514795) (lf 8412724213885960978504)) (node (node (lf 4228243495) (lf 114361557975082) (lf 4228243495) (lf 4228243495)) (lf 2040037) (lf 128655075131446) (lf 137997836189704)) (node (lf 136902151184537) (lf 2056419) (lf 126454038577176) (lf 137998776336406))) (node (node (node (lf 117110136316053) (lf 16845832266) (lf 117110136316053) (lf 117110136316053)) (lf 15839371460) (lf 3211559) (lf 126456051843126)) (node (node (lf 15369347237) (lf 936853181466918924) (lf 15369347237) (lf 15369347237)) (lf 1826911) (lf 3252619) (lf 8855464088253328293964)) (node (node (lf 3691421747) (lf 936853182003937342) (lf 3691421747) (lf 3691421747)) (lf 137454927306978) (lf 125358016593996) (lf 1130507969201946632)) (node (lf 106115691405495) (lf 8121147447) (lf 8412670155297269645356) (lf 137999715434528)))) (node (node (node (node (lf 548899) (lf 137999715745828) (lf 548899) (lf 548899)) (lf 55530505150531) (lf 2105581) (lf 8855337974269622157364)) (node (node (lf 84122774184073) (lf 1130517868967493702) (lf 84122774184073) (lf 84122774184073)) (lf 132506252353737) (lf 3424567) (lf 125356808634426)) (node (node (lf 1351817) (lf 12348293146) (lf 1351817) (lf 1351817)) (lf 15772475619) (lf 100065759117336) (lf 136353669906516)) (node (lf 1499191) (lf 62129856716849) (lf 1917034) (lf 138000520839180))) (node (node (node (lf 9740205143286557491204) (lf 1130525563401519142) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12027736546106338197510) (lf 3416479) (lf 131953475846196)) (node (node (lf 156132798840844) (lf 855785093397463048) (lf 156132798840844) (lf 156132798840844)) (lf 134154714497220) (lf 3342663) (lf 128655746220096)) (node (node (lf 11812577444) (lf 130849266401306) (lf 11812577444) (lf 11812577444)) (lf 16040911015) (lf 119858847760436) (lf 9150666049822886068324)) (node (lf 12416639157) (lf 974899) (lf 8265060162915189489688) (lf 137998775877654))) (node (node (node (lf 3288604689) (lf 1130507971886301232) (lf 3288604689) (lf 3288604689)) (lf 14027399367) (lf 3162391) (lf 8634031089679745056822)) (node (node (lf 2617548835) (lf 2818785292) (lf 2617548835) (lf 2617548835)) (lf 66526963769369) (lf 3506533) (lf 125357748158536)) (node (node (lf 62126769446959) (lf 936849889374634032) (lf 62126769446959) (lf 62126769446959)) (lf 2040009) (lf 119859250413626) (lf 134699301421064)) (node (lf 32439015923739) (lf 1728691) (lf 136349643374616) (lf 137999849668634))) (node (node (node (lf 14228553877) (lf 138003608961118) (lf 14228553877) (lf 14228553877)) (lf 7449747535) (lf 3326247) (lf 136351656640566)) (node (node (lf 10846928735012479320070) (lf 101165002080276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 53332690018385) (lf 3449251) (lf 9150666036628746534988)) (node (lf 3959840803) (lf 15906726061) (lf 125358553464916) (lf 134699301814280)) (node (lf 12886466742) (lf 2023655) (lf 8634058105779951190060) (lf 134701985955872)))) (node (node (node (node (lf 2483101701) (lf 137999849701414) (lf 2483101701) (lf 2483101701)) (lf 55531042086981) (lf 17249018081) (lf 112162266251316)) (node (node (lf 101165338640520) (lf 16845045834) (lf 101165338640520) (lf 101165338640520)) (lf 131956429430984) (lf 3473723) (lf 136351925076026)) (node (node (lf 1515657) (lf 101166210138138) (lf 1515657) (lf 1515657)) (lf 13134604253569890156580) (lf 125354526933016) (lf 136354072559706)) (node (lf 65425170161703) (lf 16175194321) (lf 100065759117336) (lf 134704133701644))) (node (node (node (lf 3020038157) (lf 16443179050) (lf 3020038157) (lf 3020038157)) (lf 44535120453701) (lf 3178761) (lf 7379562420672666271798)) (node (node (lf 2080595991) (lf 7305766411889671651336) (lf 2080595991) (lf 2080595991)) (lf 14966907031) (lf 3473749) (lf 8855355999663247949896)) (node (node (lf 129754184655012) (lf 936849888569327652) (lf 129754184655012) (lf 129754184655012)) (lf 131407143297191) (lf 102266795671606) (lf 136355146301546)) (node (lf 12416639129) (lf 13651122103079349665842) (lf 116558433779736) (lf 137998775959574))) (node (node (node (lf 1220629) (lf 138000521052208) (lf 1220629) (lf 1220629)) (lf 13490495625) (lf 3195163) (lf 8486511180285328752694)) (node (node (lf 6644097059) (lf 2818834444) (lf 6644097059) (lf 6644097059)) (lf 52232909905947) (lf 3457387) (lf 131954818023496)) (node (node (lf 11215908654132681342992) (lf 936857586492899398) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 61030076604459) (lf 1523770) (lf 1103472077786349576)) (node (lf 137451705688242) (lf 958565) (lf 8043618180232095678508) (lf 16845832218))) (node (node (node (lf 10256524826167014998022) (lf 138001460576318) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7449731143) (lf 3260715) (lf 8633941019886220738618)) (node (node (lf 15436529831) (lf 81366679289876) (lf 15436529831) (lf 15436529831)) (lf 1585320401457250336) (lf 3219847) (lf 123159530176596)) (node (lf 12550856883) (lf 15906676909) (lf 1053962166686400519) (lf 137997836812296)) (node (lf 175926223028272) (lf 1693419988264583256) (lf 126455380754476) (lf 134703328296992)))) (node (node (node (node (lf 73735) (lf 1103486373450989606) (lf 73735) (lf 73735)) (lf 1026937276964864197) (lf 17248821441) (lf 116560312827956)) (node (node (lf 6107389979) (lf 1130525566220091472) (lf 6107389979) (lf 6107389979)) (lf 14698586323) (lf 3375425) (lf 9150539929242110165056)) (node (node (lf 10994520702001000833058) (lf 96762929217562) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 61029808365639) (lf 100067101294636) (lf 126458870415456)) (node (lf 105015642742935) (lf 132507057660081) (lf 105563317338136) (lf 134700106776596))) (node (node (node (lf 647215) (lf 138001997414442) (lf 647215) (lf 647215)) (lf 44535120453641) (lf 3293449) (lf 8633977046484216512566)) (node (node (lf 6375596055) (lf 8781587002582412951560) (lf 6375596055) (lf 6375596055)) (lf 53332287332425) (lf 3359067) (lf 8634031099575349706824)) (node (node (lf 7449485359) (lf 7231979452087373643814) (lf 7449485359) (lf 7449485359)) (lf 1974503) (lf 116560447045686) (lf 138001997799494)) (node (lf 12416622745) (lf 2007219) (lf 9150593950447406153752) (lf 1103489670912180246))) (node (node (node (lf 5704458261) (lf 138001461477438) (lf 5704458261) (lf 5704458261)) (lf 58829979607107) (lf 3178789) (lf 8855464076158700388406)) (node (node (lf 10773348927599370608674) (lf 4966400012) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1558297154224275482) (lf 3457393) (lf 9150539935839179931724)) (node (node (lf 16174686381) (lf 7674728344649111994430) (lf 16174686381) (lf 16174686381)) (lf 131407546245347) (lf 1572928) (lf 1103478674856214536)) (node (lf 35738356244535) (lf 2007269) (lf 8265042159511796252716) (lf 16845045786))) (node (node (node (lf 12215058583) (lf 1130534361105285182) (lf 12215058583) (lf 12215058583)) (lf 53331750395977) (lf 3309873) (lf 112162668904506)) (node (node (lf 1450151) (lf 82466190868502) (lf 1450151) (lf 1450151)) (lf 17181712592) (lf 3441021) (lf 125358553464916)) (node (lf 11363716796102272647188) (lf 62129856929839) (lf 128657893703776) (lf 1130534357481406472)) (node (lf 1153027620231119024) (lf 1153058410315284664) (lf 136350985551916) (lf 16845045792))))) (node (node (node (node (node (lf 548869) (lf 134702523777060) (lf 548869) (lf 548869)) (lf 5033746499) (lf 2105595) (lf 7527172400960118521908)) (node (node (lf 48929945346057) (lf 1103512763743715396) (lf 48929945346057) (lf 48929945346057)) (lf 101553901350691461298454544) (lf 3506485) (lf 8634058113476532584506)) (node (node (lf 11879620745) (lf 90162369658906) (lf 11879620745) (lf 11879620745)) (lf 6778806307) (lf 12214255623) (lf 128657088397396)) (node (lf 1098979476296319124) (lf 16108085478) (lf 1080992560946429959) (lf 134701314785292))) (node (node (node (lf 9739988966106397196292) (lf 137999849963558) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 98531217785703672605851654) (lf 3252619) (lf 126455917625396)) (node (node (lf 1812111373) (lf 101164196823048) (lf 1812111373) (lf 1812111373)) (lf 12544308436063486623764) (lf 3162439) (lf 125357211287616)) (node (node (lf 26941055131661) (lf 999903577189629978) (lf 26941055131661) (lf 26941055131661)) (lf 13208400242012121219142) (lf 102266661453876) (lf 126459138850916)) (node (lf 9076653869361651826838) (lf 974965) (lf 8855337958876459368472) (lf 1103496267847827476))) (node (node (node (lf 2214731785) (lf 138003608223786) (lf 2214731785) (lf 2214731785)) (lf 48933703852041) (lf 3244303) (lf 8265096208204882935862)) (node (node (lf 6510092321) (lf 82465117093900) (lf 6510092321) (lf 6510092321)) (lf 66526426865689) (lf 3391845) (lf 9150593976835685220424)) (node (node (lf 7449468967) (lf 12348751914) (lf 7449468967) (lf 7449468967)) (lf 1876169) (lf 131953610063926) (lf 1103463281693196296)) (node (lf 16711622809) (lf 2056371) (lf 128653061865496) (lf 1130525562327777302))) (node (node (node (lf 12080840853) (lf 114361558278224) (lf 12080840853) (lf 12080840853)) (lf 129756332400836) (lf 3227943) (lf 128655075131446)) (node (node (lf 15369412773) (lf 738671705165348884) (lf 15369412773) (lf 15369412773)) (lf 15101321435) (lf 3375481) (lf 9150611993433217990732)) (node (node (lf 3959857203) (lf 1071961172301512766) (lf 3959857203) (lf 3959857203)) (lf 16175177963) (lf 128656551526476) (lf 1103489669972656136)) (node (lf 105565935583414) (lf 7986798647) (lf 9150539918246993887276) (lf 134701314785312)))) (node (node (node (node (lf 9518817198302440767492) (lf 1103496268921569316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 46734412161093) (lf 2007277) (lf 9150485879449511854132)) (node (node (lf 101715094462613) (lf 134703462678598) (lf 101715094462613) (lf 101715094462613)) (lf 1080987069898653896) (lf 3359035) (lf 8634112156672061128762)) (node (node (lf 12416589961) (lf 104457765650458) (lf 12416589961) (lf 12416589961)) (lf 128658297356515) (lf 102264782405656) (lf 8634112174264247173210)) (node (lf 34638307680295) (lf 202317723713584) (lf 2031736) (lf 16443179020))) (node (node (node (lf 9740205143287027277830) (lf 1103512761730449446) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 15503794375) (lf 3449251) (lf 136351522422836)) (node (node (lf 156132396138508) (lf 936849886690279432) (lf 156132396138508) (lf 156132396138508)) (lf 134154714497172) (lf 3178833) (lf 9150666030031676768320)) (node (node (lf 129754184655012) (lf 101166210138144) (lf 129754184655012) (lf 129754184655012)) (lf 16577781959) (lf 125356405981236) (lf 131956697071716)) (node (lf 101717107974297) (lf 811091) (lf 8855355973274968883224) (lf 1130493676490096662))) (node (node (node (lf 5436219409) (lf 1103489672657010736) (lf 5436219409) (lf 5436219409)) (lf 13490512009) (lf 3227927) (lf 9150539923744552026166)) (node (node (lf 2885984291) (lf 12348243980) (lf 2885984291) (lf 2885984291)) (lf 66526426767385) (lf 3539301) (lf 126457259802696)) (node (node (lf 62126769446957) (lf 8781505959779352690736) (lf 62126769446957) (lf 62126769446957)) (lf 1117024664420122824) (lf 123157785346106) (lf 137997836304392)) (node (lf 1414164371814629418) (lf 9224480056518695862450) (lf 9150395803058917769260) (lf 7852081178))) (node (node (node (lf 116560313385109) (lf 134706147819630) (lf 116560313385109) (lf 116560313385109)) (lf 5302214727) (lf 3162411) (lf 7379562422871689527354)) (node (node (lf 10847144907794593103878) (lf 855765297221812244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 53332690018337) (lf 3506553) (lf 136353133035596)) (node (lf 3959840787) (lf 16175177933) (lf 128657088397396) (lf 137997836697608)) (node (lf 12819316918) (lf 16577781943) (lf 9150593961442522431532) (lf 138000520839200)))) (node (node (node (node (lf 4630585349) (lf 1103478676869480486) (lf 4630585349) (lf 4630585349)) (lf 117111747322053) (lf 17249018049) (lf 8265096207105371308084)) (node (node (lf 101165338624136) (lf 138003608223818) (lf 101165338624136) (lf 101165338624136)) (lf 1728595) (lf 3522875) (lf 109964048269376)) (node (node (lf 828759099600830600) (lf 12348375066) (lf 828759099600830600) (lf 828759099600830600)) (lf 1603345245796859940) (lf 128653061865496) (lf 8855464099248444571744)) (node (lf 11437512784544503578646) (lf 16175194289) (lf 102264782405656) (lf 16442392588))) (node (node (node (lf 3020005381) (lf 16845832234) (lf 3020005381) (lf 3020005381)) (lf 48933166964805) (lf 3211529) (lf 9150449851752004452406)) (node (node (lf 4228112411) (lf 855758701897170952) (lf 4228112411) (lf 4228112411)) (lf 135254830104774) (lf 3490133) (lf 9150503904843137646664)) (node (node (lf 3288719403) (lf 7231979450987862016036) (lf 3288719403) (lf 3288719403)) (lf 135805189808295) (lf 105565330604086) (lf 136355548954736)) (node (lf 16711622839) (lf 2023669) (lf 8412724187497681911832) (lf 1103478675795738646))) (node (node (node (lf 3556941843) (lf 1103496269726875696) (lf 3556941843) (lf 3556941843)) (lf 50032947060803) (lf 3490077) (lf 9150593966940080570422)) (node (node (lf 1351717) (lf 104457765650444) (lf 1351717) (lf 1351717)) (lf 52232909840411) (lf 3244399) (lf 136352864600136)) (node (node (lf 11216124826914795126800) (lf 114361558040656) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 58830516477995) (lf 116561118134336) (lf 1103473177297993736)) (node (lf 16778772667) (lf 958549) (lf 8633913990591875072044) (lf 138001460477978))) (node (node (node (lf 10256632915856673923078) (lf 138001460691006) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 7449862223) (lf 3178801) (lf 105565599039546)) (node (node (lf 11208532105) (lf 101165002129428) (lf 11208532105) (lf 11208532105)) (lf 140752589668560) (lf 3375485) (lf 8634103163766457532500)) (node (lf 1482805) (lf 15906480301) (lf 128657491050586) (lf 1103503963624030216)) (node (lf 175926223028256) (lf 206716307161204) (lf 9150638997438796218412) (lf 138001997414432)))) (node (node (node (node (lf 188423) (lf 1130507971215212582) (lf 188423) (lf 188423)) (lf 125358017413317) (lf 1157561459784024256) (lf 8486511179185817124916)) (node (node (lf 50031738740763) (lf 134706147213400) (lf 50031738740763) (lf 50031738740763)) (lf 1794259) (lf 3408193) (lf 116561118134336)) (node (node (lf 10994736874783114616866) (lf 104465953177626) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 61029808365607) (lf 116559775957036) (lf 9150666047623862812768)) (node (lf 7010591510958326464662) (lf 17248952529) (lf 7527172385566955733016) (lf 137998641659924))) (node (node (node (lf 9961593105864873607174) (lf 16844931114) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 48933166964745) (lf 3326217) (lf 9150485880549023481910)) (node (node (lf 6375858207) (lf 81365605449740) (lf 6375858207) (lf 6375858207)) (lf 66526963769429) (lf 3490139) (lf 8855392028460266979400)) (node (node (lf 3154468903) (lf 8781505954281794551846) (lf 3154468903) (lf 3154468903)) (lf 2040039) (lf 119858981978166) (lf 16845283402)) (node (lf 16711622837) (lf 2056439) (lf 123155503644696) (lf 137998776221718))) (node (node (node (lf 46732801155093) (lf 134703329247300) (lf 46732801155093) (lf 46732801155093)) (lf 1679437) (lf 3195173) (lf 9150611981338590085174)) (node (node (lf 10773348923200854310916) (lf 104465953177612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1558295504352788506) (lf 3482023) (lf 116561923440716)) (node (node (lf 16174817457) (lf 882809986475393086) (lf 16174817457) (lf 16174817457)) (lf 1126030764565946594) (lf 125357748158536) (lf 1130500272620437512)) (node (lf 34638576148527) (lf 2007253) (lf 9150485875051465343020) (lf 138003608223770))) (node (node (node (lf 1253401) (lf 1103490773510832196) (lf 1253401) (lf 1253401)) (lf 62127843418185) (lf 3375413) (lf 8412670162993851039802)) (node (node (lf 12416508041) (lf 101165136347158) (lf 12416508041) (lf 12416508041)) (lf 1859683) (lf 3473789) (lf 8634112170965712289876)) (node (lf 1387172460461588500) (lf 110620845065368920025317422) (lf 1835104) (lf 137998641561612)) (node (lf 140750441922744) (lf 2056427) (lf 8412535051706494795828) (lf 138003608223776))))) (node (node (node (node (node (lf 286739) (lf 1103489671851704356) (lf 286739) (lf 286739)) (lf 5570617411) (lf 2056429) (lf 7822320306140008218676)) (node (node (lf 48929945329673) (lf 138001997447238) (lf 48929945329673) (lf 48929945329673)) (lf 123709085556937) (lf 3522869) (lf 119859250413626)) (node (node (lf 1450149) (lf 2818834458) (lf 1450149) (lf 1450149)) (lf 15504023779) (lf 94568200896536) (lf 9150666041026793046100)) (node (lf 1098977826827436180) (lf 16040935654) (lf 131957099724906) (lf 137999849668620))) (node (node (node (lf 79791760533807327459983364) (lf 1103496269055787046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12027736542807803314182) (lf 3260675) (lf 128654940913716)) (node (node (lf 2214764557) (lf 7305658325498614562824) (lf 2214764557) (lf 2214764557)) (lf 12544308434414017740820) (lf 3227975) (lf 8855473088855513284672)) (node (node (lf 24741897609229) (lf 1071961172301299738) (lf 24741897609229) (lf 24741897609229)) (lf 15504007367) (lf 105565196386356) (lf 9150639028225121796196)) (node (lf 9076653868811560468630) (lf 974947) (lf 9150485864056349065240) (lf 1103512760522489876))) (node (node (node (lf 3288473609) (lf 138004682096682) (lf 3288473609) (lf 3288473609)) (lf 114912455614661) (lf 3260687) (lf 8412670160794827784246)) (node (node (lf 53330676293657) (lf 2147696652) (lf 53330676293657) (lf 53330676293657)) (lf 66526963769417) (lf 3424613) (lf 123158724870216)) (node (node (lf 7449600047) (lf 882809985133166634) (lf 7449600047) (lf 7449600047)) (lf 2040049) (lf 1490998) (lf 1103464381204840456)) (node (lf 9150449853405433594008) (lf 1859795) (lf 9150666008041444212760) (lf 1130534358420930582))) (node (node (node (lf 14228324501) (lf 134704134553680) (lf 14228324501) (lf 14228324501)) (lf 5436465227) (lf 3260711) (lf 9150666024534118629430)) (node (node (lf 125906229502117) (lf 81366679240724) (lf 125906229502117) (lf 125906229502117)) (lf 15034212570) (lf 3408249) (lf 9150621000632472748108)) (node (node (lf 3557187603) (lf 936856480538820676) (lf 3557187603) (lf 3557187603)) (lf 15906726117) (lf 136353133035596) (lf 1103490769484300296)) (node (lf 105565935583414) (lf 2040055) (lf 116559775957036) (lf 137999849668640)))) (node (node (node (node (lf 872488965) (lf 134701180977188) (lf 872488965) (lf 872488965)) (lf 55530505183301) (lf 140754267570412) (lf 109963242962996)) (node (node (lf 84122707067016) (lf 1130534361642156102) (lf 84122707067016) (lf 84122707067016)) (lf 131955422757064) (lf 3391803) (lf 126456320278586)) (node (node (lf 1515697) (lf 5905842202) (lf 1515697) (lf 1515697)) (lf 1603345245797105732) (lf 116558433779736) (lf 8855491117547673960538)) (node (lf 30239992635415) (lf 202317723467824) (lf 98966247473176) (lf 138001997414412))) (node (node (node (lf 13490135177) (lf 1130534359494672422) (lf 13490135177) (lf 13490135177)) (lf 15436677319) (lf 3482023) (lf 8633913996089433210934)) (node (node (lf 2214846491) (lf 101164197281800) (lf 2214846491) (lf 2214846491)) (lf 1098995421161226388) (lf 3342673) (lf 136352327729216)) (node (node (lf 15839133869) (lf 104465953177632) (lf 15839133869) (lf 15839133869)) (lf 15503777959) (lf 128654940913716) (lf 136354743648356)) (node (lf 12953526455) (lf 811059) (lf 8265096191712208519192) (lf 1103473178237517846))) (node (node (node (lf 1543675923) (lf 1103490772168654896) (lf 1543675923) (lf 1543675923)) (lf 14027399365) (lf 3277079) (lf 116560447045686)) (node (node (lf 3422855203) (lf 104457765601292) (lf 3422855203) (lf 3422855203)) (lf 12691792317210304249880) (lf 3424615) (lf 128656283091016)) (node (node (lf 62125695672337) (lf 104465953390654) (lf 62125695672337) (lf 62125695672337)) (lf 1925227) (lf 128655343566906) (lf 134699301470216)) (node (lf 1414164371814629402) (lf 2007157) (lf 9150404810258172526636) (lf 16844668954))) (node (node (node (lf 1237015) (lf 138004682702958) (lf 1237015) (lf 1237015)) (lf 6375989323) (lf 3195179) (lf 7527136375461634375738)) (node (node (lf 10847144912193109417990) (lf 81369766248468) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 53332689952801) (lf 3539321) (lf 8412724220483030745172)) (node (lf 12282405043) (lf 16175177901) (lf 1736788) (lf 1103496267042521096)) (node (lf 1581121) (lf 2023607) (lf 9150611975841031946284) (lf 16443179040)))) (node (node (node (node (lf 1409392645) (lf 1130500274633703462) (lf 1409392645) (lf 1409392645)) (lf 125908377215173) (lf 17248952545) (lf 8486457135990288580660)) (node (node (lf 3959676955) (lf 138004682096714) (lf 3959676955) (lf 3959676955)) (lf 6107603027) (lf 3277119) (lf 8265060184905422045248)) (node (node (lf 32438613270563) (lf 104457765732378) (lf 32438613270563) (lf 32438613270563)) (lf 15369543845) (lf 1245208) (lf 9150612004428334268512)) (node (lf 105015777091751) (lf 132507191877809) (lf 8412580072309605793816) (lf 138003608223756))) (node (node (node (lf 5167751181) (lf 104461456883754) (lf 5167751181) (lf 5167751181)) (lf 40136939708425) (lf 3227913) (lf 7822320307239519846454)) (node (node (lf 6375596059) (lf 8781505937789120135176) (lf 6375596059) (lf 6375596059)) (lf 135254830104726) (lf 3539285) (lf 8265096218100487585864)) (node (node (lf 3288719399) (lf 7674701308757696561188) (lf 3288719399) (lf 3288719399)) (lf 9076870067985174806694) (lf 109963377180726) (lf 16845283354)) (node (lf 136901614297241) (lf 2007267) (lf 8486511163792654336024) (lf 138001058545686))) (node (node (node (lf 5704425491) (lf 134701986283568) (lf 5704425491) (lf 5704425491)) (lf 58829979623499) (lf 3522845) (lf 8486529194683838267446)) (node (node (lf 55528894341157) (lf 101166210138124) (lf 55528894341157) (lf 55528894341157)) (lf 50033349713947) (lf 3285391) (lf 8634031101774372962380)) (node (node (lf 11216124835161333678096) (lf 1071971072872398928) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1630363545429098538) (lf 119859653066816) (lf 1130494775062216712)) (node (lf 16778748082) (lf 958517) (lf 9150422824656682041388) (lf 138001997414426))) (node (node (node (lf 10256632915856606773254) (lf 1130525565012131902) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1712209) (lf 3211569) (lf 109963645616186)) (node (node (lf 1368229) (lf 855765297221861396) (lf 1368229) (lf 1368229)) (lf 17181712606) (lf 3391869) (lf 8855464092651374805076)) (node (lf 1387172460461703204) (lf 1957999) (lf 136354072559706) (lf 1130525561388253192)) (node (lf 175926222913568) (lf 1693419988264583256) (lf 128654404042796) (lf 16844931104)))) (node (node (node (node (lf 319495) (lf 1103489671985922086) (lf 319495) (lf 319495)) (lf 125358554284229) (lf 3187075) (lf 9150593965840568942644)) (node (node (lf 10404369013426501148690) (lf 138004682096728) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 48933972369477) (lf 3440961) (lf 8634058116775067467840)) (node (node (lf 10994736881380318601250) (lf 12348751898) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 65428391780423) (lf 136350985551916) (lf 136354475212896)) (node (lf 9076653869361651925158) (lf 16174948529) (lf 7822320290746845429784) (lf 1103478675661520916))) (node (node (node (lf 1140957193) (lf 134704133701674) (lf 1140957193) (lf 1140957193)) (lf 48933703852101) (lf 3195149) (lf 109963377180726)) (node (node (lf 53330676293663) (lf 738671705165299724) (lf 53330676293663) (lf 53330676293663)) (lf 53332287332377) (lf 3318163) (lf 9150539933640156676168)) (node (node (lf 4228243499) (lf 7674737338654227218470) (lf 4228243499) (lf 4228243499)) (lf 1892553) (lf 123157516910646) (lf 138003608412254)) (node (lf 12953526425) (lf 2023651) (lf 9150611964845915668504) (lf 1130517865746268182))) (node (node (node (lf 5704425477) (lf 134703463465030) (lf 5704425477) (lf 5704425477)) (lf 44535388921869) (lf 3309861) (lf 125356540198966)) (node (node (lf 10773348927599370608644) (lf 114361557975052) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 137453853434066) (lf 3539313) (lf 8412724216084984234060)) (node (node (lf 131954281685164) (lf 7674737351848366751806) (lf 131954281685164) (lf 131954281685164)) (lf 137454927315179) (lf 128656283091016) (lf 134702523547656)) (node (lf 34638576148511) (lf 2007221) (lf 109962706092076) (lf 138004682096666))) (node (node (node (lf 18143619768341) (lf 134703328346180) (lf 18143619768341) (lf 18143619768341)) (lf 62128917192781) (lf 3391797) (lf 9150539925943575281722)) (node (node (lf 1515687) (lf 101165136429078) (lf 1515687) (lf 1515687)) (lf 6913040483) (lf 3506557) (lf 9150621005030519259220)) (node (lf 101716973740181) (lf 13503516619794991923246) (lf 131956697071716) (lf 137998775795724)) (node (lf 140750441922736) (lf 2056411) (lf 9150404814656219037748) (lf 1103473179177041956))))))
set_option maxRecDepth 524288 in
private def p14084 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f240528782886f0e1c19d8382884b00f44d9846e884713c4236441f89c611921bec459031f138c21b4097803a17aa020c041032e063c4124041812e065c4e3810900810b5e281848c8083007c16b818f012e26a4020813b02261ef4405876d0196011c009837d084a05541bc80ed08c2107c2198422884b007c23c8425086e108e012837f81021fda1bec12310790c8611e889285af0b5c0c7883c85af063c431818f032e20940208113095204240c789a902760c84091880a831f01041bf843f1352160c1a982d706fe0df413880410276063c0588321024604243f1432181a2007c200811d08da11bc20f842308ea118c4de8152831f034400f813b08020ff44d1803d02461114212846513922694190818b031e079c0e081b90c4e1ccc1eb8177132e0fd22c1c2d706fe26a4138804102761fa42c181130eb1160e05889c10b0517ae01e8445084a113403b45838212200a26ac109025910fe025804702261d4216bc37f1352025c02087b3080e0ff41a981090f5a04b416b437f832e025c4e3437d832e20644d481970082204c1a9840707fa0424096880105af048c2fb41cb85ae209204bc1970396025c412431f89e610fa18dc9a102a9025e4d48197012e072c26a804106360df418ec12310160424431431b93520b5e191888683971354020819713520d4c0e587cb05ae04943c042d781a2007c09d840107fa0474236846f083e108c23a8463134a062c0f381ef02a6011c2fb837f0e99072e4d484d5012e065c18e83530b0620ac1598823063e0c6c39c83530d3e0b5c0e5431d935213541a9809706420c7419185eb0d3e0b5c38881cb8e1e072c4bf47118e760acc39f470f8766100c4b984e08d3f0ffc1fe87108be7222c159889a8bd726a426a83530b070ffc1fe899a8ae7261418844d5812e26a40cb88130f9e0c8c41d82b3107a211416a814f87fe15e204bc9a9008204ec0cb80970566053c40988450f9e09d41598845016e007c26a803d00861e2226ac01f08021114212846501de062c0f6437f880e042c096414f812e0acc4d480410276065c0a7837d06a613543e5837f1055135600f80d11392047423184f308dd0dfe4d481970082025c0a7837d06a609c409d840707fe0ff405b82d50ae617ac096810902160dfc01e8445084a206423289c886ff011c3b0437d85661f644128895016e034413a85f31345053e159813b024604941be814d029e0dfc3ec8825112a02dc00f89c904ea11221bfc3ff07fa0d4c3cb837f003e272c2b9437f84e20d4c3cb840507fe0ff41bf842508ca27243e5880105aa0424100869e86ff13541bf437d856604ec4e1827106a60df426a842508ca160c4158585803e27222c1c3ff07fa161419d8583139e1c322c2c3ff07fa161438789cf9392272e16a87ca938704ec412801f1392119421284450fb204ec159889504ea02dc01e85f380961fda04bc097032e272c1de83c3066e26a4020813b136e270c2f987870f021e0c4e4804b015e11224e1c2730be61e3a04bc197139626a4020813b012e204c41d875904e6011c3c489c3139b08f44214097832e272c1de83c3066e26a4020813b10261f3c41d8273012e042c40180cb01da118420f84750f1217a6021812902a9025e09d840707fe042c0968803019603b42328425088a273404b809b007a053c2f449cd88021a3a4e1c00f085200a407684330016107c25282248be704942f944a98096011c3a8442988c211a420f8429086612a44e180289397007c01088229393034407649c7880a10041e283bd034608040f3499b85aa1c42020c40103da065c4d48817106203440a2801f031603ac2328425088a1e2c4e3899b007a01043f649c784e2214a4cdc7d1015e1fb20cbc4050802266c200819703d92716012800100e111de21f84f308ed11ee214847a93870014112444b89e2112a4d8c01d1361270600e8013008a02044cfc025007a267c21949bf880207e40cb81e6934704dc00f8401007a268c22281ef084a079c232818b01d526f64d281ef0316079a4d5c9ab08c126ee27884609373101420081ed03d206bc10049b7880e04ba4dac4f1094926ce2798442936301444d7c03d088a10942268072935b01c4012844b135713c421949a9880207a420081ed035e21ba4d3c40103d11126234803d085211224d2c0d101d5268e0a989a1807a11d44cfc4f108812676137889689b70e34217c42f09b5266e10081e8842b0f7410a82aa93330f741fd497780f2068a215c4e7085613dc4bb44e589ca12324cbc4e708ff13e423f44f587be05bc0c2449b89ea100a218c43109352656218849b03e912c60fa8195093612262818488885b12c421684fb89f6100a4c1c1790903100c4c18480932710ac27b840293230f441fa498f89d612c225dc5030975139628184e4891710b42458194931b13ac24041d78802075a4c5c4d7089d0cb61178327065a0f324c4c1710305261e1e98315130b100c263898389d613ea4c0c3bf078e0ada141c267050525fe1fe84010d2125f620282fa8eef1db416a877692f7106c207425184a200c24bcc40303e613dc27c849c87ef0f8c16583f692ef0f4420142d985b225d620184bb12e7140c27a497187a20fd418884e7098b13e4262496f86ea103a4b6c3d107c60fda4b5c16903b607321f9c3d107e51b8613e82810dc1) (ReplayFast.packedGroup 6 0x1f1441740b7832204343db407783921004299405180120ff420087570e92051c3bd403d8efa11a404f803d00121d6441c88130f66007c028819100ee113c26b8467020a200c06580ea813f027c3be8469022200241ff83c3077a0ff420087570ec61db43bd81c906a61a1423082b3066e0b4c3b4409f80121d640868834807b00f409f813d103900f605b8838805b04443b14009823e26e400487d5017a0c74016811f088e00243e887d90fae1f2c023803d05661ea43ed80b909f100f600487cf01a211d41aa87d1008e1cdc00d83ff07fa100404f87dd0f32112401e82d9088a0e04271838908ca0c6c4d2811907ca063434382d10e1d00b600487d9040a09b408f80090fa2011c3ed8009003608f411184a509e210cc01680890f91047e3be80bd801211a205bc143102502be4da8432813f02f43ee4099903a07841ff83c3077a0ff419b887106461c32022c4df094612840fb40418fd2028c3c44027816a02dc43b40098012053a011c2fb05cd002602280af0046065c01180af004e0024438884b013e1ce42548040804702bc0118401013226fc0f6819b0d3e024c04d850c8133052401380af01320e5c00484a9039502be057811f0eee047c0138193078a0ef420081e903da07e40d182b30fea028c3c7411f815e0ddc00484a9028102be00481e10efa26e40c980090efa009c40e887110961fc41598459015e21cc3dc88390082096402880d108da113c26b84730136047a0e5c3330081026613b8099032505063c0804081330ffc4be82e68083009c0c98009003621c415987b910ea01440598085135d009e004801b0132010418e81e1032e09cc42588750fe204ec11e80af011200f4220844509e2138c21984a7004e001411140418132002400d843703c209cc0e58207094e138c222803d015e01043f8409981f600243be81e104e6050400d81cb094e138c22280990079072e1398221003608ac10281cb064208a20a0c141028a204a115c2730036088c115823d064620a2103c13b028a205a004c009008b011401f8782828f06441a9862e801300243fb80a30f2100260a3800903920ff420082590a9d03260f8867280e700b41be80c88013051c09f80b50326006c01e844509c6113400482070f8a221c15987bd00a20dfc03942078012051c09f80b5003600f422284e3089a064c103831d0f620a0c04b888705661ef218ec3fd0655081e00d820700a201cc042889e85070ffc0c982e705d2051c09f80b5003600f422284e3089a110c279846f088213c425681c905c60ff420087b101a2047c12b8097040e0b641c0838905060c74144867a863b17cc3df42d980361f7a103c88f05661f1a04bc0b5012d00260a3813f016a006c01e844509c6129c0c982e300121f1439e83210446081c16c400987fa0c74004832b112d0c761a88147027e02d400d803d088613cc23781c90012209442980d1063a046a1a8c3fd00120e5444b4009828e04fc05a801b007a111427184a7088613cc23784530012006c1fe8223045608f418c8387113d051e0c983510f5a125c0a380b50326006c01e844509c6129c226883d0f8620ec15987b300a201cc04288428f87081400d89cd04451ec600d882305661ec40288073010a20a224bc193108e0d461fe832b016a1df42238351092e0acc40988430f6613e604280078322001a24bc83b04da20f2223c1390286205a1a8c0b5003600f422284e3094e0d4441d80b50566204c04b87b286a3006c1fe883d040a08ac18c8386812f01440c8809685a70c8c3464193832622541698877086e064c02084010ff607a2169c437032622843e2884484eb043c43741e1935221ea0c9c43705aa225c1698275016e006c200883d02820d4443981ed031613e401e8443088a111c27984e309ae11bc2268465092e07840c944f9808a1fda1a8c83d080207242a941e183361f0c27c87f6832705042008825032621cc0f6818b1001064e41280d102821cf405b81c9023e07841a881929003006c4d24471831e11c23fdc1f910d51f8e09285d08fbf0c64224439787fa0e0c04f8851072e222a3e2c1c907fa10041a986908f871f1416a87bc86670ccc09f814110e2027c43d4333907220ec04f83328f5b20f4138884688db006c040807288d311d423687de866704fc234409f87fa0cca004c13f03920024005809f04b6047a3d5c1c90ce913e604084f88f3b110401e45d183e207242e847398e7204e441c479984de1f623c0c781028a051c40e4781905e050c43d4193832606343874449889203b23bec3fd07291dde1bb80408ee7063c23c47618102011439fc01b00591cee00d899e8e7304fc09a884a86670ccc1c34469828e211a228c1f102ad0cae1958386800f006c22884bf08d203ac00380031359114600d843b08a2271213ac275133901d600d808100e912ae24c84aa872b0e541c14711888600f234fc7110d3d13e60288070891f13e4247449f89d2127a1fac3f509ef100c27384f909ed1c4638887ab01121d22388c08501061d4234fc7c30ff602043b9448d932a1232274c4eb09d1189e08987628bd703ec0d1443183e610c4246458382ca05de1eb8176895321cc138887a88eb0ff42c5446d8f9e0d4c3ec44618eee1d3221bc3fd086d116609a8137102510fe21f84590efa02843c04459814e028c3cc443f8f3a)) (q (ReplayFast.packedGroup 6 0x113c173830f017a0bb41a9c09b0af10bb648b892112462494486892705da0d4c2bd41d5811a0752222c55305aa0b8a221c1c507350b5605482d5082a163216ac07b0152110c2c641d183a21f3416a444383860e6a220c18303360a0a213c4db030510964658907014e239a171c2e30a8d10861f183768833026c2ba42f78602097a0fec0e1026107560ea8418815302a4227857883ab109447b80a511a902a6054855303aa07942a381fd05c7076c2ad41fd80de026c47688cf014e110c2ad41d581520df42a981d508360bdc17181fd0add1066213890c83fb026c1e8829712ea0b6a0e4c1d903910756054837d0aa607540fe809b0afa102c20c41d5888e026c0ea41fd80f601bc0df81fc83ab075447741fd88820f8c0b4809b039e122c24841d5921e029c46840a983da02a20e5c29304c102a6054840b088902a603d808d00a6154c0fe80a900c6072c0b483d10842260c29341cb87a2148c0b2c165130502a6227844d00f6023402983d10aa6114429d853501360a5c0c281cb03aa02a416d80c505c60bdc29f44518842156a226c07b011a114429e4445888a1132228c4210aad113603d808d0a8e10842ad841b0af9111603d808d089e154c2268063088a14ec29e809b057a243c06284190a69111622784450af1113e14e810c888b0ba4210809b083211140e44419883215bc18782bd017a24ac494891906a6162a226c53100a6154c0b283d1130511262b682bd0af5111e29d82bd0a7d11162aa82bd0ab1072648f89450392253a221c3e302d2076c258444183b207f21b0c36109f510b621682a2887f0f441a8443786fa1522214c3e7082a01da213c8ed014e233a212c0a10146230a210c42508422374051892e884b2474210c1db0aa50b5e1eb8992839b046424d82d70399103e06580d8880708444c343ff86020aba1fdc4f712d90fe60a6897883eb07d44b64135808e009200ec01d135d047609a80cd024604721e1c38b02ad0ece17f825e8743038404b439d86ca103a1cdc3e700ed0e6621682a8872f058c1cac1f702ed0e260b881d6827f05c409f41a187de06821c3c21701d90e0e20b840e86ff00bc04a428b882e0a2c17d437d8532047a1bbc3d107e90c2618480b486c70fbc03c82b686c3263c152435f88320574100435d874e0a0a0fac49f03e90d561ee840e86a313dc1f941fb82b207ea199c4e907e50b7614b82dc844b0894057c0af005103f614e82e501f90b861b382e08657004c0144321861a0f3218ec29901a10c6e0b78096862b0da408d431387420e6c207403f807e003c012431182e6075a187c38507060c2c08d42f985320852177c20304450b86184811a85bf0d9408d400d9316003216cc39d0732103a16ac2d70935071e1ef83d9038d0b4e124821e85a30da420741a588e200a20cec19d07820692027c01b009d00860108428856302c44e0413982721142011c0b1004500a600d8028804b006c012402b803600aa157c3d3062503ae00f80ea844f0084113422580420892111c021044508a6010822881df007c077417b87ae05ea0bcc3d702f105f61eb817c85530f5415442a787aa0a9a152c3d505490ab61e883f885470f5415142ab87a60c52141c3d3061d097e1e9831084b313ac267425189d6131a115c4f10f39088625184a0840f128c24a41f78946121a0f8c4a308ad078626184c083ab130c25e41d3898612d20e5c4c308a9069e26e84d283371374264414f8a06053a0cbc50309a1064e24c84ae832312fc22f418d89ae12e20a3c4f3028d0626279845c830f1404201418589fe100a0c1c4fd0805053e27083b2801b109c0064147884200320a0c3e7133104fe1ef8186823f0f74156411b87fa0d82086c3ff05c103f61ff82de81db0f7415840d187ba0aaa064c3dd055d02f61fe835e816f0ff41b140b587fa0d7204fc3df030902761ef8188812f0f7c0c1407787b20fea039c40103a901c620081d280a30f7c4c4404f85e20914039404185ce0a74170402786d604ba011c04f00fe01c2004c0090046009c3a680fd0fa5009e020840500a207fc200802710a61fdc41e81f10f55009e0118051080a07fc08080090eba0c7401340518046002403b8023001201443be802301f2025a04cc22d0571025e004877b0f8a1d6203bc0f90ec5014607c876c8047008c3e9800902261d32011c0230083216c01ec0090c4d00b600f80ec804f00241fe84010ef61d643a8835303920322011c027004620f40e48853080a10040ff87f703e219d2011c0230fce028c3c34023880a009c0ff8023088e007c05a840707fa1004097804103920344016803d00a21e0c09280430baa046c12c842480a301440e4803d080e0ff420081f100961744339812504ae096421f866f012e098c3bf808b04a1014600484010ea21f8c3a1403d87fe100433885d303e204943c1402d8fda028c3c54023880a009c0ff83ff080e09840118407025e0ffc202840105f200f40e4802d05aa19e434186710ba600dc0628782807b101417c88310f121fa4422884104be07c41778696805b1e5c05187fc804f0f0c1de83fd080200b43be8469016a02cc0138873103a20e40f087b905660d4c19b887101320c8c04e868c805b002404f877d08d200f401683c5077a069c20081c900a220943de81910c6101461e283bd034e07240288077016e) (q (ReplayFast.packedGroup 6 0x49603c81b30249128625082c1058a16a2250c6c1093f0b342d9407b80f60ae224dc3e30cd10cce0dc835e855f0ccc27d4177842605da12fc5f901ae18a20d1c0f7034505de10886b4815702ac12f40c987a6035c27d8251131a05f40bb8053075e0abc064448587de1212199c25106660e9c12f44998426084435943f987a60fe2214c1c108510c061048300855f08241574497836e01da24ac4fb131a09440bb83af04bd0116022838e881f103c27d435787a60d5a248c2e7056d122e16486be884f0534213448782c61162242c1b312ed02ee16280ba857f0afc2344481857a0b0416285a088ff0f8c1f08648857f0afc16186c488eb1bcc16386c088e7195415d863c88e30af416086c688df0f843124295852a183430f82bb0c310a562378295058e181a237c60905821852236c645058218e2234c5bb0b4e0aec2d8446587c60f84331446184fe0a04302438d82460e3222fc3e30cc911761f0843e81570eac055445987ae260a22bc3d306010fee1e883fb0cbd115610c831c88a70f84374445187d60f32227c20900a60322038c1eb00e1029e10880e7014e132a226c3d51325112610982110d61111e10983fe886f0a5c1ff420381e2080a05dc05d017510b615e865083cb0794154442585fe0f844b84419857a1872208c4e708fe05dc1d78970854b0a940be440f84a2039a1ffc3d508590fde03083d502f10fd61f5822d05690e5e212839687870f4c1fa439782c605da1cac0d702f90c06180844086f70e5c0c342d782e6078c038420387da080a05dc0bb05ad0d5e18085728183031406085b486a7077c1f94309858e0b2c2d1417b82c605ea0b2c3d702c905e64c984fb09ce26340bc899085e70bfc22041df83be139a16ec3790e010b6e240817c85570aec15e86c8854708441ff40c38186165a14dc3e30c010a5615d82bd0c19013e024804e84df01341e14039803200e20b6c3dd02d9099e009840e8273012c09c425b86ce0c2212ac4130735070e0e18428844b0cec1a4822e80430c8c010420382e6067a0eec203044d00860ee8020842b1b341bc86ce83e31bfc10986e68117022c0334197865208ba09ac011026906161f082ff030a2642075c323032d02e6029837c800f02e40034039825200e2012c0cb01d5007608c896a8003011c09b822b003a10cc000802483c3035c0be82a5055504f609e858482f30eac0bc4143878e0efc15c40078286001a0efc47f02f902ce05989b083bb002c001822483a31dcc0aa41cf915e020c4514021804200b20e4c0cb032f051401640b7861602da0c2c4e7098a0a0a0b6c29902d70fbc1e6411787d206d403b40e784220c0414140bb87520eac14d40ad841e0a0a055c3950999017e02f800c81430dcc073813080bf0564070812a80af038404e403387c60fd2006c00d006615442108532801b0034019858c806b0bfc1e9870e8067105403f839a801b01fc20880a90a420284210853f030a0034011c0fd0a79003629d850507a2026c14b8187093607c425d819705ba0b6c0198539006e095446588c5015a02ac08b805f00ae0034011403384de026c28280a50a8a04142a1811904b6232c47d81d1006600d405d83af02da05ac1ab814706f61c420c2c41b07ba075429e809b122a233408c80370a860b4429c4125805e024a082c2e106d20a1a053c1d30545028629083d100fe02a421b80a10a76061c0ea81f10a7a026c14c8185020a029c285410591a224640928127123624440828092830b0b2c163850b0a6e085429c8037015a014c04840a1886e15bc054807f0a4210dc05081d505d202a414c82e7056e26041f5814f823602dc1b2838481430f440c28187040e05a41f182e9029e07540ee8419039e072416380a083bb05a408c835303a1053e24d856d02320c040e8814f01360a540868568830b0f8c17483d1030a264c0f084e707ee0fcc16381dd01420b842b5855d03aa0a642b882150136158c01b88cc83bb05a408c81cd122a23fc46c894103be077401980a31362099c13782f2814311242af81d50532106410a80a1119910de15e835187a2264c27382ac85af0fcc16b84e682070f4415e8350814f030c485407f8382163403f80a7086e146c0dc8519037e141c0b483e302061474162805d088d040e081837c814b0db4052428784c60984143821e888f05e40fb84ef07e510de0ac812f02560dac1b980d5086d11161f18970886f06e421b899109ce131423f85830a5e0bdc2964437874e0f8c29185410b06109612f82a58336120a053c1c1014e1632081c1bf0372019203fc1c10b1a01fc053c0a70a6502661f58098814f0f440df81b90a1a14940b1806500b205e424281f703a613bc1fb854d086e0b14152829701fa152a050c0370ac901fe0df81b900ca048405480a10232040c21280a7118a231c03f85150a120b84074851301ae2322081c1bf0372026c227852b0136019405081190242106428882e100b203a42b880d711e2028c45f40a7824a049c053890902062412212c8bd024a049c474810311c9029614482608143109405080a3014a23ca050c42511820284469441183da00221acc29705490bb6176850900c2143a176c05b00b214a216ac3010232095c1ac429b854a07960bc81f7096d075614d810c81530b5422280a90aa601ec0f281d50b1a0e6c20584130822) (ReplayFast.packedGroup 6 0x10fa23fc4e90cf9111e1d483e307c211fc223864089d3191c37a85e3003a1a62223c4470cad139638082c50b850af638082bd0e35106620c861689c7194c15e86488393072432f44e187d608b426fc29900f513761e5807a89b701840f241c98d4a1ca42f8868b0232072226bc20d0dc5134e07282728407269c00440bb817617220f1c1e3035e080a268c1bf0931089e1858226899f1b54102c4210c7d076e0ed863303b6081433641db8cee076c31f444187a61102227c299089d132e36483090d8512ae36886b50956132c362433187be0cc2265c27f12cd13261ef896e89730a8422c44ab8d7e05dc36444a780ca0df224cc41b040112564dd843306f50bce1e982f2823f0f2c08f402d81ee00b2240c409040111de1c481e8850b0f4c1ea86f884d709ac1c5828488e70b0415e85da815b0bfc05643b1845e0c6a18bc03908ee17a20bcc3d102f106860f481a084d308bc0a1423380c2193a0a3c31705a5016602c81470762116203ac0b100e9089e1ee8226811309a4119404f8112013a0b5c3df02d511ae0e28254889f0f440c189930336139c4c883a707560a0c227845887ff018c1be42b787a213ec21f8251074e02b20b3c18307fe066c1d6828280df01bc15b414787aa11ca03fc22d07d60a6415a40558e621cd41bc8732803f01fc45540058196007c094801908c600140c4814701b2059c02a8458854b0a941d94467812e0f0403b445185320874068444587ae12521ccc21107310e760db839a86c3126435e820f0db108160ed8694815f08dc0578204866b105c198c3fd07390bbe1d48360835b05bc0d684ac859f038413941cf839e0b3a0c8c19108750926009824885970cc419a83cc846708cc1774249935600a2077c9ab01dd065e1248196857f0afc1658481059a0b1c2d74363858e0d8a21cc06709e910c61b7815b011d0dfe354868f03b6198a19bc65f0d4a076c34542e98b26129c2cd42cf9262229404288fc851f06142db42578d36018430142298c9e1a040ed869c844f0a64228422587da03c40b7897683f7053421841c992da13944b54037823200dc46d88cb04ae026c2a7418d86160c52039c1ed00e504d60ad80e88267085c18e4095881604c202fc38900bd020618780bc80ff24bc040890080e701fc039800d02b207ec205812e80ff06bc039807e811f0384096404988120bea019c3d907ba0f7c314837f0e0d00b619b834c802f01240238854801712f404784bf0016044c0478225002e103442e823f10ce098c14740178016005c089885c802f002c04783bb07b20f741e782a10d7e044c08084ad006618da005c07d026608940478017012a12fc01680d3005610cc4dd89b507b60f641ee840d07be0d3407f8109021e0c64005813505421afc30386b9015604b42ec4135863221f440f8807065208a425c40d384860914440402d811e04cc04a84bf044a01f41ed83d9044e00b4121834d065e0ca4084810f0632207c4428807109a07244d58134805b01f40998225011e005c0158439031a10cc4dd8227012a12fc1ed83d9069a0cbc1948109021e0c64016881f05420b3c1748292805b0f6c1ec83dd045200b407780d30196201c15086bf088a1ae2114c145026e2162113c08f0266025425f8225002e01f41ed83d9098e00ac21989b513760d3407f8109021e0c6400588211012213c0eec0cb007704dc016400b83ba08a4113881f0076002c016409580a60252099c08f097613243af876505421d4c11283db07b20d3418c807d07ba103407f810f0eaa1d6c09b80cb005a118c233846b063e063425584cb099e1d0409981290072083c2f144cf87b60f641a683290ef21d6c1ee86bd059e0e2c17482930edd132e3b28767098e0772264c4bb0ea6089404783db07b20d3418c83dd043609743af80ff021e1d543ad8137019600b4231831f00721d0225dc1090ebd005e00880170e81023e0178053011e02540d984ba81e703cc08a44c7898e21f442e823d02261d92263c2350486217c0898766844b0ed41dc8225057201e425d42ab8df20aac38b44c185821302261c6c305561ae2260c2c70ddd12fe1ed83dd043d12f61ee83df05d912ee1dd81d701510dfe02e85c68157035c055436386c60b0406885ae86c70b0414c85ae86370a641f7807905710c0e0d9837e84170a641b140058252002c0028463063e062401c80dd0606082c220427383560c6a010c273004110c64b581db0861073e0e780890102240a189c313051d12e6065802c8823102c096409380f2024a157c063013902ae15783a701550abe208899083a3011c0e8802884db0f4c15741a9835213d2111c1a906350816136820504450dee023802884df0f441bd4043827609ba01cc0430071125e1f48413092d0e661ea839888e7016c1b041a180f20d8c1e581a088db11b423944b7896e1aba25ac173095911b623682c7096912be25785fa896f1a4c0ed866a82d705bc0b544b58c6e18e415e863c8963076c34844af8e6612a608c86928917176c15e85d888d317742f682bb0bc90b2e234859f05961ada234c2c5057a1682000c01f00010afe15f846909161bc223ac4a908e311c423a44ad87de25da0cec079033911ce239864c89531b5438582bb0e3d129e0ed8594894709ec251446f88de2642252c61104f6182a251c20d0576259a0e0c1c104a9)))) (q (q (ReplayFast.packedGroup 6 0x1441e9809d012e014c1e5810d09f6263c04f80e7058205dc15382970e25039e32784210e1502a625b82c1014f1084327409f8436133c0f3809f096e08b44ae407b80f608b44c34063814e0d1c053834b0686039c3658063014e0d0c05480e70e5a003419b833d0702079c08c8719030e081c23f82bb12ca0ffc39440e78152029c006834b067a0e040f383d3030610bc0b481db042a075406a80e683ab177c49c86d3071a25220b4c063001a029c05483d309f6094419e816901aa0ecc201870082d30f4c0c3820709f6263c128809d00a605a40d4c211030904661ea883702321bd20b4c2e50c9d039e1ab86ce8153029c00f833d068e110c205807e814f018c00680e701aa03940e780a7026612dc0a084fb04a20bdc39940a7814e0c541e383bf021a02a424841418d12197439381690351029e0738063014e039406a8141067e073c39784fb04a2261c1d981f0829f10841354141814e04a619f8268814f039c07280d500c6133c0a080a7039e1ccc27d872f04a20a8c38540a78282029c07380e501aa04a416f4141814e0cec03181d4814f039c07280d5014e0fd400680a7096e039c07284cf00c6079c0a7821b051a0ea44b1895b045a0aaa094c2fd03021602053c00d01ce039426780d500c6079c0998129029e0a3410d80a712ba258c03d83eb050205020a7c369039504a619b847504d9039e073834901ce00340f38205029e12dc19f8128829f053c073420581ce04cc0a7c09707920cfc0a740e7812e0f240b0809d00a6003403180e70682073c2678205096e0b7c0d18733035211d41cc420d841a0844372422d841e084436d42058676075623280a7087d039e04b83c902c202740298063001a079c0ea84b701ce0344100c33902531ccc02a8381129212a428f40e7801a12dc0e784cf0252068c27d82510e66039c3974129801a133c0e784b703ce0c5410d828d0e5e0ea44c9893712c6238c4ad84d9039204a41c7836083ab04cc18a80d1099e029c04f41a98d1207342f741a3840217920a2c6e104fd03461b3811a813f0f444c984e700f60fcc0a286fa80f70adc16786dc80c7007c028c063013d008e22e837e803f0e240d4834b004606a400f822d04d2172a00fc02300a2039406a800d03ce06a4054822d00f6042c00f407b866e12dc212837e80a30bbc011c3890046003408581a2804706a404b83cb0782008c02880d1012a0bec123807a8047025c1e581a9001a0144068828b067e094c011405180a2025c1e083cb0152075424841a383ce068a03bc41300ed080638181cd0cfd047e1fe82d0813f047c04f41b992c622d411d8960835300341c484770062068e0548517003e0b8c2a9418187a615ca0b5c205075903ce2df83090b69017e45a823712c1008e0af80f2801b00340dc81a300bd003600681b90932041c1f6400d80460fb407081a90019008e199802280ff0e1405e402387da06040dc830100be0fb4011829901ca06e40838201081610140b58041061e01fc05e830c87ff0de439243f58e660d5c39743ed8446017a1f5c4d70ded0506377820d0dbd008e0dc805f02de008c20a81c302820c02011c05f066606e4269834d02de03c40d68301044e008c2c641a3844605bc03c83ef03450c4e18982fa844f0ff411343ad851a12aa13fc6d10d6a09fc362427d8b4a167413f85a084f709ec2dc827d0b5500361c4800c84f709ec14085ac87531b84375870709461c720c8c19104cd0e961c280b487070e0c4548239114d0e0e11e8245127d085610a86d286c70864146432d8196001401d41198cfa04642f1430784f61baa116c22d07d61374180c067013d0bbe033809c859f08440b3c3d502cd0a8627d837704a20d72099c3f502660a1619c826988ca0dda099c13306ee008c2324133884204cc13483510c02193c1508178826704cc1ff84210c020a0e05c817884d710b4323418585060eb4153413386a209ac2108591059a0b1431d864b063a138409982090cc2061432c426b8842164c1a882c50842193c1a88421059a09ac099863e84d7108418e820904d3115c32f40ad8dfa1b5c05686ba81870f7c1c140c18182030c3504225859a0d8a110c30704d10136026826a839f0f441424145874a0bba057c015015d00860a28020839311a42458473058e1782011c023039206ec07082af067e0b3c10283d11326139c0e782c10add073e1f983e30a8d072601182cf067e08141a88377059a0f8c2c9402386720cec01140a7884211b2011c0230376089405340238046029c0d5843907a20c742c383010afd029e011849b06ed008e011816f01e206ac2568023067e05bc1f681ab01e2067c0ec80a70446078c06a856103920f4421f826d075617c434581cd0e51072616685c106ae1712053c38902de0fb40d580f103d2067a011c33f040a0ea4053832d00be0ffc1c481c9039e0884108843700450cb616081cf87fe15ba053c33f040a073c053422187c60fcc27384ef065a08842fb84b10d550cb624784c501ce0b92053c0a70582127a0e7c3eb07be0a641be807b00be0e240f38009015200c428b81cf02fe0cb21d4c33f040a13a41ff8471014f10fc1d483e308be193c053865e89d30cfc1028351058e0b342de44b1829a12c40f943f588be0dda172c7050d021a7400e85e6853b0a7417283f489a305642684447888e) (q (ReplayFast.packedGroup 6 0xdd422a8131039604d40974027804e0f241b5811a804f0ff40b6802706d6056c01f403d836e00f2020c1b700810336009873a807f0c2c01f40258026125401240c3890e195204fc5cf013e1972060c6af018a1c7a05ec047023a004c0d240a391ae028c49640b7801a0192051c0a3122502b607181308153199c01b865a813b02742e640a7867a08ba012c137004902962058264813f035c04f40a187ae0b6a04fc00d0bfd01de1f48076813b01842f24041892e0e7420280410622068204bc1450e3a0c1c368408f81e2067425a81e880f701ec446401f87e20f0c1f18351003e0cfc2364067801a023c141805f00ce188a047c05f00ce1bec1fb862280cf0034033808f089e184a047c00d00ce184c0bc80610db9019e006808f006e02540bc820900a603b4029809500ce0c0c176408f87a2264c04a84e7041e11bc19f860e806f0254104831d006e023a04ac3d1054100de1bb83e3006d023e006829b078501fe19f84188013002420081e903f20f1415983bd0bd607b203dc237110501c60a7835080cf084c10786c080bf0ce402f8285001a0f44033838700a605e44c984e708dd019e00680638762129a02fc00d06ee0f8431283f70e0100f603c8090806f08cc0bc4023864e050a00fc01f06a100762c485510a3e159c01b8576803309ec13e400d80320074011816f001a0fbc01e402381ee008a01ec477033d008e1398018803f0ddc1f083e309c500760d58019803e0d040068019071200740de84b7066e007c19d8062803b008c006838903ce007c00c801d06de00f200ec05f003e008c20b800d0712079c00c81bd0d261cbc2fd803d06620db400e87330dda124c0d382d501fa1c4a01ec03d0185017e00f8023014e04ca011c00d003206f41c48023026612dc00f81bb00ce1c7c02f8431095d019e0068019037a008c09986ae80bf1a4c2e5866b018e12344b5402b86920afa011c01f069200341c481e7003206ec0de8023096e007c1b2805f045e133c1fe83df0e62019c15f8355072203fc08982d900560e0c191895f048a22ca033c00d071200640de84cf0046017c25b822f07fa019a031c4650785008e0068389003206f4267805f0376018c0118225058e0b34104828e80470e2402f822f001a0ff40118067801a0e240f3801f00320f7c08982d90371018e0608063066e197c0fa86a480c7132c16680f280bf0cec00fc00d003206f402f8067003e018c1b9810f011d017e170801e80b7113424e401f803206f403881330e6a003400c81bd00e204cc03384b703ce016c02a8381003e08c40ba805f0242038449c86af021e03fc089894d127a22dc0a88013032200a202fc13300bd01c60068019037a0e24038807b00bf1cd425b872f00be17ea038c05b04d1019e0b8800d00e1018e09985fb0d261cd4357866b095e07ea02fc3f90d5d016e19f801f803206f41a680190226007a028c6a3029a17ba00fc0190212007c00681bd0376018c1be813f099e079c02d80670436017c19480b70266014447c895d1162021c2e54067820a01fa031c019037606f40bf8067044e01fa00fc019037a003400f841d07be047c03f401f803206f40dd828d08a20afc10d801f06a20ea40288966803b04cc2fd81330e661a4c357801d0cd5017e04a806300bd02564ac88b1047a2572031c243046a22ca02dc22900b6018a01fc03f0179016e02d82e880ff04cc2c6405781b6000c06f403f87020d6c03f40198712006201ac4c309820aaa017c70905ba1c12015c02b0472091445c402b917608f44b4401f843605aa00cc035014200d40708019012a119a00cc03507420f140708019012a132200cc035086200d40708121001a079c00f807d02ea0064118802f012e04cc25b833f0055006601a805700a6007c07082af001a079c10d84cf00c6025c0998051069a038403e8175063204ac49a812111c2251c00c80cd01b2116c0c489bb086a04f401f893b01f222c204bc03500f70dac0fe4063866e12dc11480a904220aa425981d3033613b41ae83f2805701541c08939116e004c015843503120364066894880a308b410686f8806b00d41a38341006a018c052800d003e014401a809f0692133c10d81cf03ce02b4099809d096e08b4470807b045a025c49a81610346251c093840f0be902b60318035014f0f7c19a409f867600d204ec133096e050201ac01f00c600340f38035013e04cc04e834301ca0ce402a84b7012e0e0443c81610b1215440e6851e813b007c0318035013e014404e8255001a04cc0e780550bf61cd421386ae813f0144082409d867a003400f8035031a04cc02881cf096e0cfc0a08051039e13ec4c78251026612dc267809d01aa0d5c399409d839e027404b805302c206a40d14035801a079c01a834301ca025c1e480d1026612dc100403580c6095401a872f0842197a03dc0d507a613ec1ab898704a21124056403580f6007c028809f0696039c06a83d309f609444c3818107660e9c1d781f1087e00d405340e7813e0d2c00f807b07a6014404e809700a6058408c84fb04a2263c0b480e7030a00d614f821302ee00d40f884210c8105de22981f107ca190a073c34b01cd05a6223870b06b21c4a04fc06304aa0d3403dc33f003e014419e84cf00f6027a08cc3cb021901ee06a807b01ce0b040bb8986813f003419e84cf003e) (ReplayFast.packedGroup 6 0x3c0d980070006013c00b807d0e7e10d40c480150042004c01680370e621f9401d8024805b053402b80dd019e1162010c80d07160082014c109001d007e1ed83d907be007c35186030c6a02640bd401f87ba0f6c00f86a4802b003c084801d007215840088049009e003c0df81b30006001c02683db07b20cfc00a802d0e6200a43f287e1004a00cc028803b803a00e400883cf0006001c27d825907ca0e2c0278073002e01f439f8433136a0bfc1798089064900ce039840d025900a60248029005b0f741ed8070805301241ec80c0802b00e4039804f003a005c008807d0e7e10cc211800f037e06cc0018007002a01cc1ec83dd081a0f7c12b814d025a027200ac80d02660d3c08e883e802312f4001801d0072158419f807307ba0f7c0368385007d003e00e80070072000c2b0833f10ce0e2c1c2886c800701cc00e804f002e00e42b08007009a000c08a80d5067e028c09b805b00e612043f7802d07be0f6431583dd0d5a1a742cc86a7058a01741f0835280070f641ef862b00e6007402780170072001c02683db08120f740078137002a07bc0d781bf03fe055c05481d908f2058c0c7841f065600a40018011007605ec1f2847d091206543b0806d0f350056003801d009a00e4027800f07b20f7c31583dd002a071c0c58025006600b4356869d0b3201ac02e81de806704243f0402d87be18ac1ee802d01761c22016c3d90812172c06382fb0e390056039801d009e005c003804d0072003c09b807d0e7e10ec23d8155036600541ec83df0c560f6c33380ab0cb50056039801d009e005c003804d0072003c09b807d0e7e10ec23d815502420f641ef83db002a0f7c3158073003a013c00b8007009a00e4007813700fa1cfc21d847b02aa0f6c01680d70e5900b61ef826f0c55003e0398017104e1f94016800f005210cc21d844b08f604e440d8033036607aa019c1c70316066403a87ae805b15840f7800f005210ec23d8043105a0cfc1c2400f801e1e1200ac72b04be0f641ef862b07b61cac019801506f600b421980ad13760c1401d4015802200540f0403387b60f6439583df0c560bfc1d980ad099a199c0fb81b3006605f202dc07d0e7e10ec23d81550242039a027c05b009e00743b783db08120f6417d875f03661dc43a782f10e2a00dc38e405b815e026c3a2404f803a1dbc01c8561000e0cfc1c583850ef100e6003804d07b60f641e7823100721d540278753069a0c64033404f897600e600e80390462013c0848866809f0f6c1ec801d069a0c640268827000e0f3c406832d0f2500e61188007009a0f6c1ee8241047600e440f88210436051c0cb825d0f0a1ffc416813b07160c5a01cc23b048200e4084885d07ba051c42f4039800e091411883db07b20d344078319048a090411881dd08c60c7c44183db07ba086c12e80390f29001e05e801d00e61d6c0268815010e0f741ef806d00e6215400b84091092023442b87b50fd60bec00380b1009e0bc40f9805b0de502f6039879f0016215a043c073017a1e7c0438856817b01f404dc3dd07be01b2048c04d003a01cc3b7882710aa203400b824903b9013600e804d01fe219a026c0ff01ee01cc07280c307b60f641a68231012221244028833009a02f4436834f070102461e78091076e10341d2809a81b30f6c1ec83df01b21a8a073c3db07be03a204dc3d90135030e072801d065e030a026c01307b20f7c1c5862b02760f6c1ee81d106f6035c21e872b0dee064c24d81030099030e19f80ff01861582010c38510210076010801c81cb03fc3af40e380e61d6c121884c80cf0cb43a0401d881a020400e82930522093c131401d8776075c039812b077204341ed83d907ba103414380670039036606b8602815f002c3b840218212008203fc3db07ba091c10f4021804221743af83dd049e051c2b0885f047a21a2016c13701de0dea010c07f0ebe03dc0518021049615841218868804301cc424804710da0f6c1db83b507b200b442f8231004101fe03f885f0ebe01cc4248047015e218203fc3db07b2092c03f409b87020154436407381b2041c04d810f07ba0f7c039806d012901ce07d83bb090a0eec0eb807281c31ca41bc872c81bf1c841ff872281b3044406c40db8116025206cc10f0ebe0e7c1a488670ac2091443440c390ce08ec42f409b881a04c40af409381861882038c01f00e1024627b806a811f10ac035c05f00d60c74104837d00a626441d583a7001a1164220862280d726441f083ab074e0ab4035870101260b043668091068a1c92035c06b055a0cfc25081b3011d024e006846e812312e4220406b80d60ab44c883e107e211d419f82bc80d706bc4c883e1055a01ac27284a1053a15e416b80d90136003403682ed11d501ae0d880790122024c06d80f5044601aa06dc1ad00d5036634082c50b29025604a88688187118425240ad81ae0e5a04cc48303360ecc19f8730812b002c3d0407f86520d32031c0ab012a082418e800d07e20ddc1a883e100fe0a5201fc7a50f3e0e2c3d3402781861882004c063007e0c6c10580270762002418d829907ba0b2c242402784160c6c03c80ad007e009c1f7829907ba02641908009801226da031c0b706f900fe18e816f007e0df403284d1024a06cc0478062807f02b40b7803f043a034609284a6815b0dcc056403f85f2))) (q (ReplayFast.packedGroup 6 0x3a003c0010022000c009858f0c46186c02080070002059c30d4003802e000a002c01d0007004400f800b000a000c149400b8022007c005801a8033001c179400b8006002c00880010026003401f872d0cd21c2431581630076001c26d400b80260044010840b04ee000400582610435002e0118027000200440018021004a09dc00680a50032024c0058059001d008e000800d004601a2013c03d0051009603b8028804700e40144021822e00a200bc1c500510016014834b00520cf4014800500020e6c1a3840b06860b4c1c2895112ae020400b8007005d00164a9802912aa010c45683470222237c4a58865021624cc08080a301960014075838512ad007e12a80288017010400586f28037000401483430de61c640038029067a0bcc38d400f801e004c37d400f801a00a400786f304aa06d400786f30c36193c014846b003500760da8028801f003c014801d0d3a0314006861b003e110c1a5803f008a11140a4814d01aa10442f3401f8052003430d806d05da23d40da84870c9d007601483470e11006e0b182ed08b1005600381e480270d0c0144011869600a2007c4290051002619e802880070d1c014400186fa000c0008053001a006c243801e800700041f3800309be0d2c053400386960d0c18e821d0886102c23583470696072a000c0030686000c18e8219042e00440078009000206bc00a82d7008e00b4018894280230b84001400f86fa02dc1be8203001e000c03c822105320fbc008816100a6003422c801a801f0d14001c00d06fa000c01c8064800700241be800f00a60a640018012802b06bc1af401380420594012400f86fa034414c801500ca01e401183b0800700dc00d4001838200040d7801f001a070400d8027090d000624c800d0382006c0e081590002009c243802702ca0f5c27d80a1131a0ce40078035072a078c0124001800607040ae83850002096c015400180260dc4203841b068a0002009c2750025000e0e08159001a00cc013801b001e000c00e40278382009c00680610035009e05c8026808f085c1b1401587de0052021c23d0ac101061618560807f0a042b0403b8576158201cc1c3008100de064800f801e1cba01ac00f013d00ce00787308063003c257402d801e025a015c00f00a900a6007858c804f003c3854025801e175a010c00f0b99007e007866a803b003c2fd401b801e18b200bc0e101bd005620081730021003e0478129001d00060008312802700044bd401180020f32007c05f006e1084007800d050617f2007c56107f60b0437d400b85921582003c2110ac1000e06b82a4800300041ee8007011600040058002800f000408980948007001c000800f0ac212fc42e810b00e6212440280010202000c1ed83b707760f641ee840d095a02d409688330266048c2f782110bc9003e018800080170ed41dc824d0571000e001800782260002001c0030002093400083b507ba0ee406d82b880070004001807310920f6c1ec83cf02160d3440281010632028c196878c80070e4c4338869000e000c42f40078002065c126885d047e1582001c239000d0006000834900050006007800b05660002005c00b00261584008823d048a000c00b82891111000600985610022090c1ed83dd0016000c00a828904361eec3f980b101c60e4c442813b010a011c43f82710002033440f80f7100d00560398409081a006a005c0130ac2004411e800f000601cc1da8409081a0ee400a82b90016006e1d1819701a5002e00985610022003c11e801504860ed41ee83d907720ae400583db006a0f7c14a81e1039201fc00d885c802b002c1ee83d9057e0acc3d1808d10bd004600980150e8e00440058745011a1d7a00ac0730eb6000c00a801307261de409d874f0096020c3b5827101661d2a00dc073081a135200ac0130ac2000c0398409081a0e8c3b78239047e1d9c0cb876480271dc41ed83dd0026087c441401380e6215c00780130ac2090444c800307262274448827105661f0409d88690212203c15887f8802715841ed83dd002a004a00bc56107b60f74009c21b0025005644685610476003c00183b911320a2408682e6801f0ed41dc800f0569004e263807a801f000c007833b045d003e1dc83b5056a092c007401187ba0f7c00580690e89003e008800f0ee1004600788990006001c0398003081210341d1800f076a0ee412080111105003e1da83b900de003c001876f081201cc20683a3076a0ee41a4856101a600460cb82b4801f102417a800f0eea0f7417586f307be18843a3875f0022023403087448023000c1ec83dd0055003e0018245000f0d242b040038072013c039801d002e004403e873f087611ec00781bf0366000c2b08007009a012400a833f0026007c00d838b0042054c09b8385105900861ed80d900c61a9200dc04d007215840078011036606fc00e8049002a004c00f80730052013c00b807d0e7e10ec23d8007104e024409b802502a60f941bb80d8802700e42b08073009a00a419f801500220074027801700fa1cfc21a81890006001c0a680210026209c012848704cd004e0038003003a00e42b080110092003c0d9804f00e6005c03e873f086a06241ec8015003610cc014833f0042004c016803702960f7c019802704f202fc115403387b200e42b08073009a00a419f801d0022) (q (ReplayFast.packedGroup 1 0x60008700801f017402081630029002e00b80110016000400380130df60164007400b8032002a00bc0110016010400c800f8026000c2e0400b8002) (ReplayFast.packedGroup 0 0x4400680130012000c005800080070014001800700161c94331800f0b85)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14084 : (runProg 6 (evenMask 217) (s14084,get4 s14084 0) p14084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h80 h84 h94 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u78 := (R (R (R (R (R Z702 u70 70) u77 77) u80 80) u94 94) u110 110)
  have u14 := (R (R (R u69 (R Z4120 u63 63) 69) u78 78) u127 127)
  have good : Claims4 f s14084 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6352,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1658 u80 80) u94 94),(R u126 (R u121 Z3157 121) 126),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨Z551,Z6610,Z551,Z551⟩,Z2047,Z3566,(R (R Z5550 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z7248 u28 28),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u57 Z2512 57),Z3879,(R (R Z5782 u63 63) u127 127)⟩,⟨Z1322,(R (R Z2872 u103 103) u127 127),(R u69 Z4688 69),(R (R Z6040 u70 70) u77 77)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1765,Z3319,(R (R Z5402 u63 63) u127 127)⟩,⟨⟨(R u14 Z653 14),Z6708,(R u14 Z653 14),(R u14 Z653 14)⟩,Z2151,Z3619,Z5632⟩,⟨⟨Z1076,(R (R Z7364 u77 77) u101 101),Z1076,Z1076⟩,Z2631,(R (R u69 (R Z4252 u63 63) 69) u127 127),Z5853⟩,⟨Z1390,Z2924,Z4842,(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6476 u85 85),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1831,Z3382,Z5459⟩,⟨⟨(R u14 Z770 14),(R (R Z6889 u70 70) u85 85),(R u14 Z770 14),(R u14 Z770 14)⟩,Z2256,Z3762,(R (R Z5671 u63 63) u127 127)⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z7646 u28 28) u85 85) u101 101),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u116 (R u84 Z2705 84) 116),(R u69 Z4348 69),(R Z5954 u70 70)⟩,⟨(R u84 Z1438 84),(R u121 Z2957 121),(R (R Z4893 u63 63) u127 127),(R Z6218 u108 108)⟩⟩,⟨⟨⟨(R u14 Z459 14),(R (R Z6546 u28 28) u101 101),(R u14 Z459 14),(R u14 Z459 14)⟩,(R (R (R Z1974 u70 70) u101 101) u110 110),Z3498,Z5499⟩,⟨⟨(R u84 Z901 84),(R Z7001 u70 70),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R (R Z2346 u77 77) u101 101) u110 110),Z3833,Z5736⟩,⟨⟨Z1235,(R Z7778 u108 108),Z1235,Z1235⟩,(R (R Z2770 u85 85) u101 101),(R (R u69 (R Z4512 u63 63) 69) u127 127),(R Z5992 u28 28)⟩,⟨(R Z1579 u63 63),(R u57 Z3020 57),Z5270,(R Z6294 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6374,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1712,(R u126 Z3200 126),Z5356⟩,⟨⟨Z564,Z6634,Z564,Z564⟩,Z2070,Z3572,Z5575⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z7296 u77 77) u80 80),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u121 Z2538 121),(R u69 Z3988 69),(R (R Z5787 u63 63) u127 127)⟩,⟨(R Z1340 u94 94),Z2878,(R u69 Z4716 69),(R (R Z6056 u70 70) u85 85)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6436 u108 108),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1790 u43 43),Z3326,Z5415⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z6813,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,(R Z2162 u46 46),Z3649,(R (R Z5646 u63 63) u127 127)⟩,⟨⟨Z1088,(R (R (R Z7384 u77 77) u101 101) u108 108),Z1088,Z1088⟩,(R u116 Z2645 116),(R u69 Z4276 69),(R (R Z5859 u63 63) u127 127)⟩,⟨Z1421,(R u57 Z2940 57),(R (R Z4848 u63 63) u127 127),(R Z6172 u77 77)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6494 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u116 Z1847 116),Z3388,Z5468⟩,⟨⟨Z783,(R (R Z6918 u70 70) u77 77),Z783,Z783⟩,Z2260,Z3780,Z5696⟩,⟨⟨Z1182,(R Z7659 u85 85),Z1182,Z1182⟩,(R u116 (R u84 Z2711 84) 116),(R u69 Z4384 69),Z5964⟩,⟨Z1461,(R u121 Z2962 121),(R (R Z4902 u63 63) u127 127),(R (R Z6236 u77 77) u80 80)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),(R (R Z6554 u28 28) u108 108),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u7 Z1984 7),Z3505,(R (R Z5507 u63 63) u127 127)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z7057 u77 77),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,Z2454,Z3860,(R (R Z5746 u63 63) u127 127)⟩,⟨⟨(R u57 Z1248 57),Z7826,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2806 126),(R u69 Z4560 69),Z6004⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R u121 Z3048 121),Z5287,(R (R Z6304 u80 80) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6398,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1726,(R u126 Z3301 126),Z5370⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z6658 u101 101) u108 108),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,(R (R Z2080 u72 72) u103 103),Z3593,(R (R Z5583 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z7316 u77 77) u108 108),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R (R Z2582 u52 52) u54 54),(R u69 Z4020 69),(R (R Z5834 u63 63) u127 127)⟩,⟨Z1358,(R u116 Z2909 116),Z4809,(R (R Z6080 u70 70) u101 101)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z6452 u85 85),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1818,Z3341,(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),Z6848,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z2188 u108 108) u110 110),Z3710,Z5659⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,Z2655,(R (R u69 (R Z4312 u63 63) 69) u127 127),(R (R Z5868 u63 63) u127 127)⟩,⟨Z1426,(R u57 Z2947 57),Z4866,Z6184⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6508,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1857,Z3428,Z5488⟩,⟨⟨(R u1 Z823 1),(R (R (R Z6928 u70 70) u77 77) u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2306,Z3801,Z5705⟩,⟨⟨Z1202,(R Z7743 u28 28),Z1202,Z1202⟩,Z2732,(R u69 Z4416 69),(R Z5972 u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u62 (R u57 Z2966 57) 62),Z5222,(R Z6252 u77 77)⟩⟩,⟨⟨⟨Z514,Z6576,Z514,Z514⟩,(R u7 Z1993 7),Z3521,Z5513⟩,⟨⟨(R u84 Z952 84),(R Z7068 u80 80),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2472,Z3866,Z5772⟩,⟨(R u121 Z1268 121),(R u126 Z2815 126),(R u69 Z4628 69),(R Z6014 u108 108)⟩,⟨Z1614,Z3071,(R (R Z5302 u63 63) u127 127),(R Z6316 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6412 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1755,(R u126 Z3305 126),Z5380⟩,⟨⟨(R u14 Z603 14),(R Z6674 u108 108),(R u14 Z603 14),(R u14 Z603 14)⟩,(R u121 (R u107 Z2112 107) 121),Z3613,Z5611⟩,⟨⟨Z1032,(R (R (R Z7339 u77 77) u85 85) u108 108),Z1032,Z1032⟩,Z2613,(R u69 Z4192 69),(R (R Z5842 u63 63) u127 127)⟩,⟨Z1373,(R u116 Z2916 116),Z4835,(R Z6108 u77 77)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6460 u85 85),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1823,Z3355,Z5447⟩,⟨⟨(R u7 Z722 7),Z6868,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R u107 Z2239 107) u108 108),Z3729,Z5666⟩,⟨⟨(R u7 Z1137 7),Z7538,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u116 (R u84 Z2696 84) 116),(R u69 Z4328 69),Z5902⟩,⟨(R u84 Z1431 84),(R u121 Z2952 121),Z4886,Z6200⟩⟩,⟨⟨⟨(R u14 Z452 14),Z6530,(R u14 Z452 14),(R u14 Z452 14)⟩,Z1885,Z3471,Z5495⟩,⟨⟨(R Z885 u20 20),(R (R (R Z6972 u28 28) u70 70) u85 85),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z2316 u46 46) u61 61),Z3827,Z5714⟩,⟨⟨(R u84 Z1219 84),Z7769,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2744 u54 54) u61 61),(R u69 Z4444 69),(R Z5984 u85 85)⟩,⟨Z1553,(R u126 (R u121 Z2992 121) 126),Z5248,(R (R Z6272 u77 77) u101 101)⟩⟩,⟨⟨⟨(R u107 Z529 107),Z6597,(R u107 Z529 107),(R u107 Z529 107)⟩,Z2038,Z3547,Z5534⟩,⟨⟨(R u84 Z1002 84),Z7137,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2504 u80 80) u110 110),Z3875,Z5777⟩,⟨(R (R Z1311 u28 28) u30 30),Z2826,(R (R u69 (R Z4648 u63 63) 69) u127 127),Z6026⟩,⟨Z1637,(R (R (R Z3097 u28 28) u52 52) u64 64),Z5310,(R (R Z6334 u80 80) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6356 u85 85),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z1663 1),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5350⟩,⟨⟨Z553,(R Z6614 u108 108),Z553,Z553⟩,Z2054,Z3568,Z5559⟩,⟨⟨(R u84 Z1007 84),(R (R Z7253 u28 28) u108 108),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u57 Z2515 57),Z3881,Z5784⟩,⟨(R Z1336 u94 94),(R (R (R Z2875 u87 87) u103 103) u127 127),Z4693,(R (R Z6044 u70 70) u80 80)⟩⟩,⟨⟨⟨Z141,Z6424,Z141,Z141⟩,(R Z1787 u43 43),Z3320,(R (R Z5407 u63 63) u127 127)⟩,⟨⟨(R u14 Z654 14),(R Z6754 u28 28),(R u14 Z654 14),(R u14 Z654 14)⟩,(R Z2157 u46 46),Z3620,Z5641⟩,⟨⟨Z1077,(R (R Z7366 u77 77) u108 108),Z1077,Z1077⟩,Z2632,(R u69 Z4256 69),Z5854⟩,⟨Z1391,Z2928,Z4843,Z6142⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6480 u85 85) u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1833,Z3384,Z5462⟩,⟨⟨(R u14 Z771 14),(R Z6892 u70 70),(R u14 Z771 14),(R u14 Z771 14)⟩,Z2257,Z3763,Z5687⟩,⟨⟨(R u7 Z1146 7),(R (R Z7647 u28 28) u85 85),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u116 (R u84 Z2707 84) 116),(R u69 Z4356 69),(R Z5956 u70 70)⟩,⟨Z1439,(R u121 Z2958 121),(R (R Z4897 u63 63) u127 127),(R Z6220 u108 108)⟩⟩,⟨⟨⟨Z482,(R (R Z6548 u28 28) u101 101),Z482,Z482⟩,(R (R (R Z1975 u70 70) u101 101) u110 110),Z3500,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z7004 u70 70),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2401,Z3854,Z5740⟩,⟨⟨(R u57 Z1239 57),(R Z7787 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2771 u85 85) u101 101),(R u69 Z4532 69),Z5996⟩,⟨Z1580,(R u57 Z3022 57),Z5271,(R Z6296 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6380 u101 101),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1718,(R u126 Z3201 126),Z5360⟩,⟨⟨Z574,Z6636,Z574,Z574⟩,Z2073,Z3575,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z7297 u28 28) u77 77) u80 80),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u121 Z2544 121),(R u69 Z3992 69),(R (R Z5788 u63 63) u127 127)⟩,⟨Z1341,Z2888,(R (R u69 (R Z4720 u63 63) 69) u127 127),(R Z6060 u70 70)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6440,(R Z165 u20 20),(R Z165 u20 20)⟩,(R Z1791 u43 43),Z3331,(R (R Z5416 u63 63) u127 127)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z6839 u28 28),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,(R (R Z2183 u108 108) u110 110),Z3651,(R (R Z5649 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R Z7394 u77 77) u108 108),(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,(R u116 Z2646 116),(R u69 Z4284 69),Z5860⟩,⟨(R u84 Z1422 84),(R u57 Z2941 57),Z4852,(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6500,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u116 Z1850 116),Z3422,Z5469⟩,⟨⟨(R u1 Z814 1),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2261,Z3782,(R (R Z5697 u63 63) u127 127)⟩,⟨⟨Z1191,(R Z7692 u28 28),Z1191,Z1191⟩,(R u116 (R u84 Z2712 84) 116),(R u69 Z4392 69),(R Z5966 u77 77)⟩,⟨Z1464,(R u121 Z2963 121),(R (R Z4903 u63 63) u127 127),(R Z6244 u77 77)⟩⟩,⟨⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),(R Z6560 u28 28),(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,(R u7 Z1987 7),Z3506,(R (R Z5508 u63 63) u127 127)⟩,⟨⟨(R Z938 u20 20),(R (R Z7058 u28 28) u77 77),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2459,Z3861,Z5750⟩,⟨(R u57 Z1253 57),(R u126 Z2807 126),(R u69 Z4568 69),(R Z6006 u101 101)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R u121 (R u107 Z3058 107) 121),Z5288,(R Z6306 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6404 u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1729,(R u126 Z3302 126),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z6660 u101 101) u108 108),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,(R (R Z2081 u72 72) u103 103),Z3594,(R (R Z5586 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R Z7322 u28 28) u77 77),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R Z2585 u54 54),(R u69 Z4028 69),(R (R Z5837 u63 63) u127 127)⟩,⟨Z1359,(R u116 Z2910 116),(R (R Z4812 u63 63) u127 127),(R Z6082 u70 70)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R Z6454 u28 28) u85 85),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1819,Z3351,Z5431⟩,⟨⟨(R u7 Z716 7),Z6849,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u107 Z2233 107),Z3712,Z5660⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R Z7526 u28 28),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,Z2658,(R u69 Z4316 69),(R (R Z5871 u63 63) u127 127)⟩,⟨(R u84 Z1428 84),(R (R u57 Z2948 57) u61 61),(R (R Z4867 u63 63) u127 127),(R Z6188 u85 85)⟩⟩,⟨⟨⟨Z440,(R Z6512 u101 101),Z440,Z440⟩,(R u116 Z1860 116),Z3443,Z5489⟩,⟨⟨(R u1 Z827 1),(R (R (R Z6934 u70 70) u80 80) u85 85),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2308,Z3806,(R (R Z5706 u63 63) u127 127)⟩,⟨⟨(R Z1203 u20 20),(R Z7749 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2735,(R (R u69 (R Z4420 u63 63) 69) u127 127),Z5974⟩,⟨(R (R Z1495 u85 85) u94 94),(R u62 (R u57 Z2970 57) 62),Z5227,(R (R Z6256 u28 28) u77 77)⟩⟩,⟨⟨⟨(R Z515 u43 43),(R Z6580 u101 101),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u7 Z1996 7),Z3522,Z5517⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z7070 u80 80) u85 85),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,(R (R Z2478 u46 46) u64 64),Z3868,(R (R Z5773 u63 63) u127 127)⟩,⟨(R u121 Z1274 121),(R u126 Z2816 126),Z4633,(R Z6016 u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3092 u52 52) u64 64),(R (R Z5306 u63 63) u127 127),(R Z6318 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6414,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1759 u97 97),(R u126 Z3306 126),(R (R Z5381 u63 63) u127 127)⟩,⟨⟨(R u14 Z609 14),Z6680,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u121 Z2115 121),Z3614,Z5615⟩,⟨⟨(R Z1044 u5 5),(R (R Z7349 u77 77) u108 108),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2625,(R u69 Z4196 69),(R (R Z5846 u63 63) u127 127)⟩,⟨Z1384,Z2920,(R (R Z4837 u63 63) u127 127),(R Z6110 u80 80)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6468 u85 85),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1825,Z3357,Z5450⟩,⟨⟨(R u7 Z723 7),Z6877,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2253,Z3733,Z5668⟩,⟨⟨(R u7 Z1139 7),Z7597,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u116 (R u84 Z2699 84) 116),(R u69 Z4332 69),Z5926⟩,⟨(R u84 Z1434 84),(R u121 Z2953 121),Z4887,Z6202⟩⟩,⟨⟨⟨(R u14 Z453 14),(R Z6536 u28 28),(R u14 Z453 14),(R u14 Z453 14)⟩,Z1888,Z3488,Z5496⟩,⟨⟨(R Z886 u20 20),(R (R (R Z6976 u70 70) u85 85) u101 101),(R Z886 u20 20),(R Z886 u20 20)⟩,(R (R Z2318 u46 46) u61 61),Z3829,Z5715⟩,⟨⟨(R u84 Z1221 84),Z7771,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2746,(R (R u69 (R Z4468 u63 63) 69) u127 127),Z5986⟩,⟨Z1554,(R u126 (R u121 Z2996 121) 126),Z5251,(R (R Z6280 u77 77) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z6600,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,Z2041,Z3550,(R (R Z5541 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z7176 u77 77) u85 85),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R (R (R Z2506 u80 80) u108 108) u110 110),Z3876,(R (R Z5778 u63 63) u127 127)⟩,⟨(R Z1312 u28 28),Z2829,(R u69 Z4660 69),Z6028⟩,⟨(R Z1654 u94 94),(R Z3120 u108 108),(R (R Z5312 u63 63) u127 127),(R (R Z6336 u80 80) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6362 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z1672 1),(R u126 Z3195 126),Z5352⟩,⟨⟨Z555,Z6626,Z555,Z555⟩,Z2055,Z3569,Z5562⟩,⟨⟨(R u84 Z1008 84),(R (R Z7293 u77 77) u80 80),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2516 57),(R u69 Z3914 69),(R (R Z5785 u63 63) u127 127)⟩,⟨(R Z1337 u94 94),(R (R (R Z2876 u87 87) u103 103) u127 127),Z4709,(R Z6050 u70 70)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6428 u101 101),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1788,Z3322,(R (R Z5411 u63 63) u127 127)⟩,⟨⟨(R u14 Z657 14),(R (R Z6783 u28 28) u80 80),(R u14 Z657 14),(R u14 Z657 14)⟩,(R Z2159 u46 46),Z3642,(R (R Z5642 u63 63) u127 127)⟩,⟨⟨Z1079,(R Z7367 u77 77),Z1079,Z1079⟩,(R Z2634 u52 52),(R u69 Z4260 69),(R (R Z5856 u63 63) u127 127)⟩,⟨Z1392,(R u57 Z2933 57),Z4846,Z6150⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6484 u85 85),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1836,Z3385,Z5466⟩,⟨⟨(R u14 Z774 14),(R (R Z6901 u70 70) u77 77),(R u14 Z774 14),(R u14 Z774 14)⟩,Z2258,Z3776,Z5691⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z7648 u28 28) u85 85) u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u116 (R u84 Z2708 84) 116),(R u69 Z4360 69),Z5958⟩,⟨(R u84 Z1440 84),(R u121 Z2960 121),(R (R Z4900 u63 63) u127 127),Z6224⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),(R Z6549 u28 28),(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,(R (R Z1976 u70 70) u110 110),Z3501,(R (R Z5505 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z7054 u77 77),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u107 Z2428 107),Z3858,Z5741⟩,⟨⟨(R u57 Z1242 57),(R Z7793 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2800 126),(R u69 Z4540 69),Z5998⟩,⟨(R (R Z1600 u79 79) u87 87),(R u57 Z3033 57),Z5275,(R Z6298 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1723,(R u126 Z3204 126),Z5361⟩,⟨⟨Z575,(R Z6638 u108 108),Z575,Z575⟩,(R Z2077 u103 103),Z3589,Z5577⟩,⟨⟨(R u84 Z1013 84),(R (R Z7298 u77 77) u80 80),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z2556 u81 81) u97 97),(R u69 Z3996 69),Z5828⟩,⟨Z1352,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R u69 (R Z4732 u63 63) 69) u127 127),(R (R Z6062 u28 28) u70 70)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6446,(R Z166 u20 20),(R Z166 u20 20)⟩,(R u107 Z1799 107),Z3333,(R (R Z5417 u63 63) u127 127)⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z6843 u28 28),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,(R (R Z2185 u108 108) u110 110),Z3689,Z5650⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R (R Z7413 u28 28) u80 80),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,(R u116 Z2647 116),(R u69 Z4292 69),(R (R Z5861 u63 63) u127 127)⟩,⟨Z1423,(R u57 Z2945 57),Z4856,Z6180⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6502,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u116 Z1854 116),Z3425,Z5471⟩,⟨⟨(R u1 Z817 1),(R (R (R Z6922 u28 28) u70 70) u77 77),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2262,Z3783,(R (R Z5701 u63 63) u127 127)⟩,⟨⟨Z1197,Z7704,Z1197,Z1197⟩,(R u116 Z2713 116),(R u69 Z4396 69),(R Z5968 u77 77)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u121 Z2964 121),Z5206,(R (R Z6245 u77 77) u85 85)⟩⟩,⟨⟨⟨(R (R Z492 u66 66) u78 78),(R Z6566 u28 28),(R (R Z492 u66 66) u78 78),(R (R Z492 u66 66) u78 78)⟩,(R u7 Z1990 7),Z3517,Z5509⟩,⟨⟨(R Z940 u20 20),(R Z7059 u77 77),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2461,Z3863,(R (R Z5752 u63 63) u127 127)⟩,⟨(R u57 Z1254 57),(R u126 Z2812 126),(R u69 Z4576 69),(R Z6008 u101 101)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R u121 Z3059 121),Z5296,(R Z6308 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6406,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1749,(R u126 Z3303 126),Z5375⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z6664 u101 101),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,Z2083,Z3596,(R (R Z5597 u63 63) u127 127)⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z7333 u28 28) u77 77) u85 85),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2586 u52 52) u54 54),(R u69 Z4036 69),Z5840⟩,⟨(R Z1364 u28 28),(R u116 Z2911 116),(R (R Z4825 u63 63) u127 127),(R (R Z6086 u70 70) u108 108)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R (R Z6456 u28 28) u85 85),(R u14 Z264 14),(R u14 Z264 14)⟩,Z1820,Z3352,Z5441⟩,⟨⟨(R u7 Z719 7),(R Z6852 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R u107 Z2236 107) u108 108),Z3713,Z5661⟩,⟨⟨(R u7 Z1132 7),Z7531,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2659,(R u69 Z4320 69),(R (R Z5872 u63 63) u127 127)⟩,⟨(R u84 Z1429 84),(R u121 Z2949 121),Z4883,Z6190⟩⟩,⟨⟨⟨(R u14 Z446 14),Z6514,(R u14 Z446 14),(R u14 Z446 14)⟩,Z1876,Z3456,Z5492⟩,⟨⟨Z864,(R (R Z6937 u70 70) u80 80),Z864,Z864⟩,Z2310,Z3821,(R (R Z5707 u63 63) u127 127)⟩,⟨⟨(R Z1205 u20 20),(R (R Z7759 u28 28) u108 108),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2738,(R u69 Z4432 69),Z5978⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R u62 (R u57 Z2971 57) 62),Z5231,(R Z6260 u77 77)⟩⟩,⟨⟨⟨(R Z518 u43 43),(R Z6588 u108 108),(R Z518 u43 43),(R Z518 u43 43)⟩,(R u7 Z1997 7),Z3545,(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R u84 Z999 84),(R (R Z7072 u28 28) u80 80),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2501 u108 108) u110 110),Z3873,Z5775⟩,⟨Z1288,(R u126 Z2818 126),(R u69 Z4636 69),Z6018⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64),Z5308,(R Z6324 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6416,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1761 u66 66) u97 97),(R Z3315 u127 127),Z5398⟩,⟨⟨Z615,(R Z6698 u108 108),Z615,Z615⟩,(R u121 (R u107 Z2121 107) 121),Z3615,(R (R Z5616 u63 63) u127 127)⟩,⟨⟨(R Z1046 u5 5),(R (R Z7353 u28 28) u77 77),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2626,(R u69 Z4216 69),Z5850⟩,⟨Z1388,(R u116 Z2921 116),Z4838,(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z6472 u85 85) u101 101),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1827,Z3359,Z5452⟩,⟨⟨(R u7 Z725 7),(R (R Z6885 u70 70) u77 77),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2254,Z3739,Z5669⟩,⟨⟨(R u7 Z1141 7),Z7604,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u116 (R u84 Z2701 84) 116),(R u69 Z4340 69),(R Z5930 u101 101)⟩,⟨(R u84 Z1435 84),(R u121 Z2954 121),(R (R Z4888 u63 63) u127 127),(R Z6212 u101 101)⟩⟩,⟨⟨⟨Z456,(R Z6538 u28 28),Z456,Z456⟩,Z1924,Z3489,Z5497⟩,⟨⟨(R Z887 u20 20),(R (R Z6992 u28 28) u70 70),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z2320 u46 46) u61 61),Z3830,(R (R Z5716 u63 63) u127 127)⟩,⟨⟨(R u84 Z1226 84),(R Z7772 u108 108),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2766 u101 101),(R u69 Z4492 69),Z5988⟩,⟨Z1564,(R u126 (R u121 Z2997 121) 126),Z5256,(R Z6284 u77 77)⟩⟩,⟨⟨⟨Z546,Z6602,Z546,Z546⟩,Z2042,Z3563,Z5545⟩,⟨⟨(R u84 Z1004 84),(R (R Z7192 u28 28) u80 80),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2507,Z3877,Z5779⟩,⟨(R (R Z1314 u28 28) u30 30),Z2848,(R (R u69 (R Z4672 u63 63) 69) u127 127),(R Z6032 u70 70)⟩,⟨(R (R Z1655 u80 80) u94 94),(R u126 (R u121 Z3155 121) 126),Z5321,(R Z6340 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6370,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z1674 1),(R u126 Z3197 126),Z5353⟩,⟨⟨Z561,(R Z6632 u101 101),Z561,Z561⟩,Z2067,Z3570,(R (R Z5565 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z7295 u77 77) u80 80) u85 85),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u121 Z2535 121),(R u69 Z3984 69),Z5786⟩,⟨(R Z1339 u94 94),(R (R (R Z2877 u87 87) u103 103) u127 127),(R u69 Z4712 69),(R Z6052 u70 70)⟩⟩,⟨⟨⟨Z163,Z6430,Z163,Z163⟩,(R Z1789 u43 43),Z3323,(R (R Z5414 u63 63) u127 127)⟩,⟨⟨(R u14 Z663 14),Z6811,(R u14 Z663 14),(R u14 Z663 14)⟩,(R Z2161 u46 46),Z3645,Z5644⟩,⟨⟨Z1082,(R Z7369 u77 77),Z1082,Z1082⟩,(R u116 Z2642 116),(R u69 Z4264 69),Z5858⟩,⟨Z1393,(R u57 Z2939 57),Z4847,Z6166⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6492 u85 85),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1845,Z3386,Z5467⟩,⟨⟨Z777,(R (R (R Z6917 u70 70) u77 77) u80 80),Z777,Z777⟩,Z2259,Z3778,(R (R Z5692 u63 63) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R Z7652 u85 85),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u116 (R u84 Z2710 84) 116),(R (R u69 (R Z4368 u63 63) 69) u127 127),Z5962⟩,⟨Z1443,(R u121 Z2961 121),Z4901,Z6232⟩⟩,⟨⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),(R Z6550 u28 28),(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,(R u7 Z1981 7),Z3503,Z5506⟩,⟨⟨Z908,(R (R Z7056 u77 77) u85 85),Z908,Z908⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3859,Z5745⟩,⟨⟨(R u57 Z1245 57),(R Z7808 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2803 126),(R u69 Z4548 69),Z6002⟩,⟨(R (R Z1602 u79 79) u127 127),(R u121 (R u107 Z3047 107) 121),(R (R Z5276 u63 63) u127 127),(R Z6300 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6386 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1724,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z5362 u63 63) u127 127)⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z6652,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,(R (R Z2079 u72 72) u103 103),Z3591,(R (R Z5580 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z7303 u77 77) u80 80) u108 108),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R (R Z2581 u52 52) u54 54),(R u69 Z4012 69),Z5832⟩,⟨Z1355,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4798 u63 63) u127 127),(R Z6076 u70 70)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6448,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3335,Z5427⟩,⟨⟨(R u7 Z707 7),(R (R Z6844 u28 28) u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2187 u110 110),Z3696,(R (R Z5652 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R Z7444 u28 28) u80 80),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,(R u116 Z2649 116),(R u69 Z4300 69),(R (R Z5862 u63 63) u127 127)⟩,⟨(R u84 Z1425 84),(R u57 Z2946 57),Z4861,Z6182⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6506,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u116 Z1856 116),Z3427,(R (R Z5472 u63 63) u127 127)⟩,⟨⟨(R u1 Z819 1),(R (R Z6923 u70 70) u77 77),(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z2264 u43 43),Z3787,(R (R Z5704 u63 63) u127 127)⟩,⟨⟨Z1198,(R (R Z7737 u28 28) u108 108),Z1198,Z1198⟩,Z2719,(R u69 Z4408 69),(R Z5970 u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z2965,Z5220,(R (R Z6248 u77 77) u85 85)⟩⟩,⟨⟨⟨Z493,(R Z6568 u28 28),Z493,Z493⟩,(R u7 Z1992 7),Z3519,Z5510⟩,⟨⟨(R Z942 u20 20),(R (R Z7064 u77 77) u108 108),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2463,Z3864,Z5768⟩,⟨(R u121 Z1265 121),(R u126 Z2813 126),(R (R u69 (R Z4588 u63 63) 69) u127 127),Z6010⟩,⟨Z1606,(R u121 (R u107 Z3060 107) 121),Z5301,(R (R Z6310 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6408,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1752,(R u126 Z3304 126),Z5377⟩,⟨⟨(R u14 Z602 14),(R Z6672 u101 101),(R u14 Z602 14),(R u14 Z602 14)⟩,(R u57 Z2089 57),Z3610,Z5601⟩,⟨⟨Z1028,(R (R Z7334 u77 77) u85 85),Z1028,Z1028⟩,(R u116 Z2602 116),(R (R u69 (R Z4048 u63 63) 69) u127 127),Z5841⟩,⟨Z1372,Z2914,Z4832,(R Z6092 u70 70)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z6457 u85 85),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1822,Z3353,Z5444⟩,⟨⟨(R u7 Z720 7),Z6855,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R u107 Z2238 107) u108 108),Z3715,Z5665⟩,⟨⟨(R u7 Z1135 7),Z7534,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2665,(R u69 Z4324 69),(R Z5890 u77 77)⟩,⟨Z1430,(R u121 Z2951 121),Z4884,(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R u14 Z447 14),(R Z6518 u108 108),(R u14 Z447 14),(R u14 Z447 14)⟩,Z1879,Z3458,Z5494⟩,⟨⟨Z882,(R (R Z6961 u28 28) u70 70),Z882,Z882⟩,Z2313,Z3823,Z5713⟩,⟨⟨(R Z1207 u20 20),(R Z7762 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2741 u54 54) u61 61),(R u69 Z4440 69),Z5980⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R u62 (R u57 Z2972 57) 62),Z5233,(R Z6268 u77 77)⟩⟩,⟨⟨⟨(R Z519 u43 43),Z6592,(R Z519 u43 43),(R Z519 u43 43)⟩,Z2030,Z3546,(R (R Z5531 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z7073 u80 80),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R (R Z2503 u80 80) u108 108) u110 110),Z3874,Z5776⟩,⟨(R (R Z1310 u28 28) u30 30),Z2825,(R u69 Z4644 69),Z6020⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3094 u28 28) u64 64),(R (R Z5309 u63 63) u127 127),(R (R Z6328 u80 80) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6418,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1762 u66 66) u97 97),Z3318,Z5401⟩,⟨⟨(R Z625 u5 5),(R Z6700 u108 108),(R Z625 u5 5),(R Z625 u5 5)⟩,Z2138,Z3616,Z5628⟩,⟨⟨(R Z1049 u5 5),(R (R (R Z7358 u28 28) u77 77) u108 108),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2630,(R u69 Z4248 69),(R (R Z5852 u63 63) u127 127)⟩,⟨Z1389,(R u116 Z2923 116),Z4839,Z6126⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6474 u85 85),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1829,Z3373,(R (R Z5453 u63 63) u127 127)⟩,⟨⟨Z768,(R Z6887 u70 70),Z768,Z768⟩,Z2255,Z3756,Z5670⟩,⟨⟨(R u7 Z1143 7),Z7613,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u116 (R u84 Z2702 84) 116),(R u69 Z4344 69),Z5942⟩,⟨(R u84 Z1437 84),(R u121 Z2955 121),Z4892,Z6216⟩⟩,⟨⟨⟨(R u14 Z458 14),(R Z6542 u28 28),(R u14 Z458 14),(R u14 Z458 14)⟩,Z1928,Z3495,(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R Z890 u20 20),(R (R Z6996 u28 28) u70 70),(R Z890 u20 20),(R Z890 u20 20)⟩,(R (R Z2342 u101 101) u110 110),Z3832,Z5732⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z7777,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R (R Z2769 u85 85) u101 101),(R u69 Z4500 69),(R Z5990 u28 28)⟩,⟨Z1565,(R u126 (R u121 Z2998 121) 126),(R (R Z5257 u63 63) u127 127),(R Z6292 u77 77)⟩⟩,⟨⟨⟨Z547,(R Z6606 u101 101),Z547,Z547⟩,Z2044,Z3564,Z5549⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z7228 u28 28) u85 85),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u57 Z2509 57),Z3878,Z5781⟩,⟨Z1317,(R Z2851 u63 63),(R u69 Z4684 69),(R Z6036 u70 70)⟩,⟨(R (R Z1656 u80 80) u94 94),(R u126 (R u121 Z3156 121) 126),Z5325,Z6350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14084 ok14084)
