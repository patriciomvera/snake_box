import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s33083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 15100780689) (lf 1053928081825824796) (lf 15100780689) (lf 15100780689)) (node (lf 69823350956087) (lf 1103472077786349576) (lf 69823350956087) (lf 69823350956087)) (node (lf 55531981545509) (lf 7453277320681902964756) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13490004101) (lf 3473785) (lf 13490004101) (lf 13490004101)) (node (lf 11879637157) (lf 109963243405364) (lf 11879637157) (lf 11879637157)) (node (lf 12027736550504854511622) (lf 134701315194918) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906726117) (lf 8781587012478017601562) (lf 15906726117) (lf 15906726117))) (node (node (lf 1450129) (lf 100064618856502) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 1008911878103760960) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 828743704423596040) (lf 14966972615) (lf 14966972615)) (lf 8121147479)) (node (node (lf 48929945346069) (lf 1117018061242564708) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 136353804124246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 7305577262904345001996) (lf 122610245066907) (lf 122610245066907)) (lf 3326221))) (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 9150620974244193681436) (lf 3422871587) (lf 3422871587)) (node (lf 21475369022) (lf 1103473177566429196) (lf 21475369022) (lf 21475369022)) (node (lf 16040911015) (lf 693636811892932630) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 109961364430872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515657) (lf 8855419039062914973748) (lf 1515657) (lf 1515657)) (node (lf 14027399367) (lf 134701986283568) (lf 14027399367) (lf 14027399367)) (node (lf 110621361574202983892762670) (lf 891813892429758502) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013756563) (lf 136352864723064) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 15302459492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322158224) (lf 6051225685288554807304) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 206716307161176)) (node (node (lf 85232590831888008332066826) (lf 98966247473176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 128658162139236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 8781343810401557757964) (lf 69825498701911) (lf 69825498701911)) (lf 3293463))) (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 1035922479140929580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 1103489670912180246) (lf 5033746499) (lf 5033746499)) (node (lf 1974503) (lf 765694405930991638) (lf 1974503) (lf 1974503))) (node (node (lf 647199) (lf 1116978478555529244) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 126456051843126) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 1103512763341062206) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194349) (lf 101166881636400) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321931657349) (lf 14630469643) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607889) (lf 126457259999334) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 8781397851398063046664) (lf 52232775720983) (lf 52232775720983)) (lf 17249018097)) (node (node (lf 12684861595) (lf 128653061865496) (lf 12684861595) (lf 12684861595)) (node (lf 12416622745) (lf 8412724221582542372950) (lf 12416622745) (lf 12416622745)) (node (lf 1008928926708973726) (lf 5682272796012252938260) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 9150593961442522431532) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459208065340948484) (lf 134702523777060) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1630361895557480490) (lf 6494001596149522546714) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 12080021515) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 109964048711744) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 1103512765488545886) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 999913478834339920) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 16644104312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1080983764853276748) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 8781541966586139164680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251)) (node (node (lf 1564831) (lf 900818891990007836) (lf 1564831) (lf 1564831)) (node (lf 104466222497946) (lf 1117015861346893920) (lf 104466222497946) (lf 104466222497946)) (node (lf 7181475939) (lf 7453178241490100633620) (lf 7181475939) (lf 7181475939)) (lf 3309873)))) (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 15101075609) (lf 119857237147676) (lf 15101075609) (lf 15101075609)) (node (lf 69823216672799) (lf 134702523547656) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676933) (lf 936849887495585812) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450151) (lf 1026919677798481972) (lf 1450151) (lf 1450151)) (node (lf 118211393167559) (lf 134702523826218) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676909) (lf 101166076330020) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 963875882433953856) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 9150666030031676768320) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (lf 8523800631)) (node (node (lf 1261056275853262856) (lf 1117019160485757030) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 8191020978444014092300) (lf 122060489244826) (lf 122060489244826)) (lf 3260687))) (node (node (node (lf 1204363) (lf 3195219) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 100067101294636) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389105) (lf 1103486371706159116) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 738672808166719510) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 10200743947) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 7896071254737473241142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 134703329247300) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080995317913796814) (lf 999900283486847014) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 15944596496403) (lf 622603) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783085) (lf 16644636792) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898621072) (lf 7231817306008113594376) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1153058410315284664)) (node (node (lf 120407194837147) (lf 8855301930079440338968) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 128658296356966) (lf 12416639157) (lf 12416639157)) (node (lf 105784551419033653416149022) (lf 7453232280287582666764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 123156845821996) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1103512760656707606) (lf 13356277955) (lf 13356277955)) (node (lf 1974501) (lf 7674638250666331865110) (lf 1974501) (lf 1974501))) (node (node (lf 1187975) (lf 11543085067) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458404) (lf 12214845494) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478159274122) (lf 1103492972668338246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177937) (lf 7674755358550294872112) (lf 16175177937) (lf 16175177937))) (node (node (lf 6641530511650192507012) (lf 15033524320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187619) (lf 14362001484) (lf 3557187619) (lf 3557187619)) (node (lf 122609976631495) (lf 7674611221371986198536) (lf 122609976631495) (lf 122609976631495)) (lf 17248952513)) (node (node (lf 12684861589) (lf 8043744270026546003992) (lf 12684861589) (lf 12684861589)) (node (lf 16711688377) (lf 9150666042126304673878) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 6493929535256949604372) (lf 1843297) (lf 1843297)) (lf 3162411))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 1116987274044571692) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571876035) (lf 1103492970386636836) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307900334283) (lf 8781397861293667696666) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 3288473613) (lf 1116991672695062580) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 119859653066816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 6272523563778688778248) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 999907975236354118) (lf 2023635) (lf 2023635))) (node (node (lf 100615582834835) (lf 1035945571099918422) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347742228) (lf 1053965465221333068) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769369) (lf 8781559980984648679432) (lf 66526963769369) (lf 66526963769369)) (lf 3383707)) (node (node (lf 14966579355) (lf 8412526031313100505116) (lf 14966579355) (lf 14966579355)) (node (lf 1548469) (lf 9150666049822886068324) (lf 1548469) (lf 1548469)) (node (lf 7181459523) (lf 6493992585651732906004) (lf 7181459523) (lf 7181459523)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 1008911880251736216) (lf 128653330300956) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953575583) (lf 1103492968507588616) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 7674755343157132083220) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3408255) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 125356405981236) (lf 12416589989) (lf 12416589989)) (node (lf 7896134315035445444742) (lf 1103503965905731626) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574827) (lf 828755801064947750) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5570256915) (lf 13422878796) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 123158724870220) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 6124994647185017716744) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712130791)) (node (node (lf 12416393367) (lf 1117024658043895920) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669479) (lf 14630764634) (lf 135802102669479) (lf 135802102669479)) (node (lf 745549) (lf 6493929530858903093260) (lf 745549) (lf 745549)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 109962706124844) (lf 12013887651) (lf 12013887651)) (node (lf 12953559217) (lf 1103472078591655956) (lf 12953559217) (lf 12953559217)) (node (lf 131407143297191) (lf 7453232285785140805654) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774704907479523466) (lf 1035911486239457304) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129204361732267) (lf 109963377623094) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 16443179096) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 999890383050309670) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004497941) (lf 125351037075467) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 117661166977110) (lf 12953460909) (lf 12953460909)) (node (lf 12470404365078690807826) (lf 8781343808202534502408) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2007229)) (node (node (lf 14698111123) (lf 109961364357144) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719513) (lf 131957099724906) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025195727) (lf 936849886958714892) (lf 123710025195727) (lf 123710025195727)) (lf 3326235))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 131952938975276) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 134702523695130) (lf 13624729795) (lf 13624729795)) (node (lf 1974473) (lf 1071957876451164182) (lf 1974473) (lf 1974473))) (node (node (lf 1302667) (lf 1035922481355735084) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 8412697182392592056374) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996997) (lf 1103512763877933126) (lf 5167996997) (lf 5167996997)) (node (lf 141303419117745) (lf 891817192172601406) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810733704834072708) (lf 15436144742) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482931) (lf 15435874380) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 7305703361494888349704) (lf 122609976533143) (lf 122609976533143)) (lf 3187075)) (node (node (lf 2080595991) (lf 981868290106933272) (lf 2080595991) (lf 2080595991)) (node (lf 12819341483) (lf 9150593986731289870426) (lf 12819341483) (lf 12819341483)) (node (lf 6510288977) (lf 7453160227091591118868) (lf 6510288977) (lf 6510288977)) (lf 3309867))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 10847144912193109417990) (lf 900825490670485556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026930679425286276) (lf 1103512761596231716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411765419) (lf 765696604954247194) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 12214919222) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 128655746220096) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 630578720528236552) (lf 7449862223) (lf 7449862223)) (lf 1728691)) (node (node (lf 118209782161559) (lf 119855223881739) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 1117024657037197388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900407449987498008) (lf 5682263784414951669772) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260681)) (node (node (lf 12953313437) (lf 109961632383004) (lf 12953313437) (lf 12953313437)) (node (lf 12953559213) (lf 1117019159881777254) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 828753600833699860) (lf 15369789603) (lf 15369789603)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 8855419025868775440412) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 1103512759717183496) (lf 12819292319) (lf 12819292319)) (node (lf 13208400242012121219110) (lf 6125012669280108625942) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1400971) (lf 13422878731) (lf 1400971) (lf 1400971)) (node (lf 1351817) (lf 136351522422836) (lf 1351817) (lf 1351817)) (node (lf 8486466157489704943750) (lf 1103489672657010736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076833871) (lf 828759099599880230) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161191059) (lf 125357748445284) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 13422805068) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 7453160220494521352200) (lf 132506252353737) (lf 132506252353737)) (lf 16577781943)) (node (node (lf 12416393353) (lf 85772107743256) (lf 12416393353) (lf 12416393353)) (node (lf 135802505322647) (lf 131956428636256) (lf 135802505322647) (lf 135802505322647)) (node (lf 630813) (lf 6125012663782550487052) (lf 630813) (lf 630813)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 109962706534444) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 1103496267847827476) (lf 1597507) (lf 1597507)) (node (lf 15504023753) (lf 6494019608349008805910) (lf 15504023753) (lf 15504023753))) (node (node (lf 647185) (lf 109961632866332) (lf 647185) (lf 647185)) (node (lf 15772016811) (lf 117659958689846) (lf 15772016811) (lf 15772016811)) (node (lf 99740291179273090748661770) (lf 1103490773108179006) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713616) (lf 1071950177185234986) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10182836929063844724740) (lf 14362001415) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132504104607917) (lf 1035951073020133472) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 6494001586253917896712) (lf 14698569923) (lf 14698569923)) (lf 1720444884563640414)) (node (node (lf 1946329101) (lf 119856968712216) (lf 1946329101) (lf 1946329101)) (node (lf 136901614297241) (lf 16107159664) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245099727) (lf 7453376395475658784780) (lf 122610245099727) (lf 122610245099727)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3441003) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 8412697176895033917484) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 1103512760925143066) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 909809594007109654) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 109963242799111) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 9150666024534118629430) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448781) (lf 134704133767248) (lf 5436448781) (lf 5436448781)) (node (lf 811059) (lf 1071964475802632260) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 16107044871) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 1032268) (lf 12282388643) (lf 12282388643)) (node (lf 999917328870719638) (lf 101164197281800) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 6375596055) (lf 1035911485635477528) (lf 6375596055) (lf 6375596055)) (node (lf 12819194011) (lf 8855473103149164445786) (lf 12819194011) (lf 12819194011)) (node (lf 17248821457) (lf 6125012668180596998164) (lf 17248821457) (lf 17248821457)) (lf 3178801))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 13423247412) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 1103489671985922086) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071986469458493610) (lf 909828290133966874) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 1026920777309929483) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 8412679173491640680512) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 6051198663690790535176) (lf 16040730831) (lf 16040730831)) (lf 2007221)) (node (node (lf 7896026205551489900678) (lf 1035953267681312868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (node (lf 6107586635) (lf 6493920523659648335884) (lf 6107586635) (lf 6107586635)) (lf 3195149)) (node (node (lf 15101075615) (lf 1117002669220626460) (lf 15101075615) (lf 15101075615)) (node (lf 12684992669) (lf 1103458883646619656) (lf 12684992669) (lf 12684992669)) (node (lf 15772442819) (lf 7305676346494193844244) (lf 15772442819) (lf 15772442819)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 15101075613) (lf 1080949679992700956) (lf 15101075613) (lf 15101075613)) (node (lf 69823350956079) (lf 1103473177297993736) (lf 69823350956079) (lf 69823350956079)) (node (lf 195719848542276) (lf 7674638249566820237332) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 10268844169) (lf 3506553) (lf 10268844169) (lf 10268844169)) (node (lf 12416508069) (lf 12080218164) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 1103503965637296166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 828753601907441700) (lf 15906726061) (lf 15906726061))) (node (node (lf 1712273) (lf 12885426183) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 9150611986836148224064) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 7231790284410349322248) (lf 16040714439) (lf 16040714439)) (lf 8121147447)) (node (node (lf 48929945346057) (lf 125352782102539) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091763) (lf 14362329174) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (lf 3162383))) (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 900818893063749676) (lf 11208532131) (lf 11208532131)) (node (lf 21475369008) (lf 1103475376589717516) (lf 21475369008) (lf 21475369008)) (node (lf 16577781959) (lf 8781343815899115896854) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 83571944030232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 1035926878798266420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455614601) (lf 1103503966308384816) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090855) (lf 909828290939273254) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161240211) (lf 13422878846) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 15436677222) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823360086160) (lf 6125012661583527231496) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 25233924214)) (node (node (lf 10404368996933625331722) (lf 100065759117336) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9076653869361651826838) (lf 131956697071716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 7453223273088327909388) (lf 69825364451415) (lf 69825364451415)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 1116987273641558060) (lf 11611185315) (lf 11611185315)) (node (lf 5570617411) (lf 1103496267982045206) (lf 5570617411) (lf 5570617411)) (node (lf 2040039) (lf 8781415873493153955862) (lf 2040039) (lf 2040039))) (node (node (lf 647215) (lf 109962706608172) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 128655075131446) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 1103490773510832196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107217) (lf 999900284157935664) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516339658901) (lf 15033171975) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497320592) (lf 1080992566852059242) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106488855) (lf 6494019600652427411464) (lf 48934106488855) (lf 48934106488855)) (lf 17249018081)) (node (node (lf 86322065875085) (lf 131951596797976) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 9150593984532266614870) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708908190) (lf 6051207677487115059220) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260711))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 1008900882987483180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940561512599404548) (lf 1103486373316771876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407546245347) (lf 828753601236353050) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 7600842271574581133446) (lf 12080734260) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 12885524544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 5460866824533992112136) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 122058139484248) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 16643981323) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 1117012562409111628) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 7674755336560062316552) (lf 66526963769431) (lf 66526963769431)) (lf 3482023)) (node (node (lf 1826975) (lf 810733699934355484) (lf 1826975) (lf 1826975)) (node (lf 103366039781530) (lf 9150621013826612281444) (lf 103366039781530) (lf 103366039781530)) (node (lf 7181492323) (lf 693635712381304852) (lf 7181492323) (lf 7181492323)) (lf 3326257)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 15101075601) (lf 123155772080156) (lf 15101075601) (lf 15101075601)) (node (lf 11732696719070564040734) (lf 1103486371437723656) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369543845) (lf 101165002588180) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 117659824472116) (lf 12416508041) (lf 12416508041)) (node (lf 127008023060679) (lf 1103489672254357546) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080994218402152620) (lf 999900283352629284) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 1116998269160849472) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 8781316786604770230280) (lf 62128917192781) (lf 62128917192781)) (lf 7986798679)) (node (node (lf 10268893333) (lf 126452897923174) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 128657491050586) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489179290) (lf 8781316788803793485836) (lf 122060489179290) (lf 122060489179290)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3277139) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 8043600165833586163756) (lf 11476983971) (lf 11476983971)) (node (lf 12953575609) (lf 1103490769752735756) (lf 12953575609) (lf 12953575609)) (node (lf 127008828350631) (lf 6272640665065582018582) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 10201686040) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994736874783114616842) (lf 9150449851752004452406) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13490495625) (lf 134703463465030) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317913796782) (lf 1071957877524906022) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29138736029715) (lf 119852807847943) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460911) (lf 1638526) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 7453178234893030866952) (lf 1728595) (lf 1728595)) (lf 2105589)) (node (node (lf 10537361555) (lf 864774699795087384) (lf 10537361555) (lf 10537361555)) (node (lf 101717107974297) (lf 131956831289446) (lf 101717107974297) (lf 101717107974297)) (node (lf 105785658228184424395685918) (lf 828759097855049740) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1103472078994309146) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 792716003695263766) (lf 2040037) (lf 2040037))) (node (node (lf 1302673) (lf 981879282806915079) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 8043744286519220420662) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 1103496271203270726) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057660081) (lf 909823887658270768) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 702645114753925252) (lf 15301927012) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3557187603) (lf 14630469708) (lf 3557187603) (lf 3557187603)) (node (lf 122609976631447) (lf 765686709349597192) (lf 122609976631447) (lf 122609976631447)) (lf 17248821441)) (node (node (lf 12684861581) (lf 8265105198911463276568) (lf 12684861581) (lf 12684861581)) (node (lf 16711622809) (lf 1117010363788755030) (lf 16711622809) (lf 16711622809)) (node (lf 6510338137) (lf 828744804740546580) (lf 6510338137) (lf 6510338137)) (lf 3195179))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 900819993112264756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907571875973) (lf 1103496268921569316) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307900137643) (lf 6494019610548032061466) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5435957261) (lf 1116991672963498036) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 123158187999296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 6493884492663606050824) (lf 7449731147) (lf 7449731147)) (lf 2023603)) (node (node (lf 118207768879251) (lf 117656804900950) (lf 118207768879251) (lf 118207768879251)) (node (lf 99517816152213) (lf 1117015860944044108) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549304248956297302) (lf 999873890375893000) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3178761)) (node (node (lf 12819095703) (lf 100066027552796) (lf 12819095703) (lf 12819095703)) (node (lf 1548461) (lf 1117018060370149476) (lf 1548461) (lf 1548461)) (node (lf 15504023779) (lf 7305649324896429572116) (lf 15504023779) (lf 15504023779)) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 1008911880251736208) (lf 131951865233436) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 106115691372719) (lf 1103496267042521096) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808365607) (lf 909808494495481876) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 614411) (lf 3441023) (lf 614411) (lf 614411)) (node (lf 1450149) (lf 126455917625396) (lf 1450149) (lf 1450149)) (node (lf 8486430125394151096454) (lf 1103512761998884906) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929871) (lf 7305676356389798494246) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10134659219) (lf 1638535) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 126457259802700) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 6272568599774962565128) (lf 123709085573321) (lf 123709085573321)) (lf 16712130775)) (node (node (lf 101715094462601) (lf 136347898544135) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669463) (lf 125359358771296) (lf 135802102669463) (lf 135802102669463)) (node (lf 745501) (lf 7453160222693544607756) (lf 745501) (lf 745501)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 13423181868) (lf 15235113123) (lf 15235113123)) (node (lf 12953526449) (lf 1103473178103300116) (lf 12953526449) (lf 12953526449)) (node (lf 135805189808295) (lf 7674593214670058078230) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774704907278172292) (lf 1080947482513244184) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11611234467) (lf 12214435894) (lf 11611234467) (lf 11611234467)) (node (lf 58829979623499) (lf 134705074077790) (lf 58829979623499) (lf 58829979623499)) (node (lf 1076488969238724782) (lf 1071947978161979430) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29138736029701) (lf 128649974611979) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879686289) (lf 1008926176720978010) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 7453223270889304653832) (lf 14698602707) (lf 14698602707)) (lf 1941693)) (node (node (lf 8043492070650799079562) (lf 10201169944) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 136355146301546) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195679) (lf 101164465717260) (lf 123710025195679) (lf 123710025195679)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 136350985551916) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 1103490770692259866) (lf 14161600707) (lf 14161600707)) (node (lf 2040009) (lf 7305766419586253045782) (lf 2040009) (lf 2040009))) (node (node (lf 1433739) (lf 1053936877918584843) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 9150611981338590085174) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1103496271471706186) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 936853188446388286) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 810733705035423876) (lf 15435874315) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12148170915) (lf 15704342604) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 7453277314084833198088) (lf 135804653068439) (lf 135804653068439)) (lf 3195139)) (node (node (lf 4228112411) (lf 1008889887871205400) (lf 4228112411) (lf 4228112411)) (node (lf 12819341467) (lf 8634103167064992415834) (lf 12819341467) (lf 12819341467)) (node (lf 141302345490641) (lf 7674521155976508391444) (lf 141302345490641) (lf 141302345490641)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 105565196386356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125357547602052) (lf 1103475378334548006) (lf 125357547602052) (lf 125357547602052)) (node (lf 129207851638955) (lf 7231916395095520575514) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9731940489) (lf 12214255627) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 131954281152576) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 8781280757807751200776) (lf 14027448523) (lf 14027448523)) (lf 1108019663920054450)) (node (node (lf 118209782145171) (lf 1026943867054456843) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 136347898544204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248956297240) (lf 6051198665889813790732) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3293449)) (node (node (lf 15100797085) (lf 13423050780) (lf 15100797085) (lf 15100797085)) (node (lf 12953559197) (lf 9150666053121420951658) (lf 12953559197) (lf 12953559197)) (node (lf 15772475619) (lf 7453232284685629177876) (lf 15772475619) (lf 15772475619)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 8412724189696705167388) (lf 2617548835) (lf 2617548835)) (node (lf 864796144030826654) (lf 1103463281961631756) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007367) (lf 6272586621870053474326) (lf 15504007367) (lf 15504007367))) (node (node (lf 1663115) (lf 702645113813434392) (lf 1663115) (lf 1663115)) (node (lf 12416589961) (lf 12080627764) (lf 12416589961) (lf 12416589961)) (node (lf 114912455614661) (lf 1103490772168654896) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076833839) (lf 792724799788285990) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403111059) (lf 126457260073062) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 14362935382) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 7674521149379438624776) (lf 123709085524113) (lf 123709085524113)) (lf 16577650871)) (node (node (lf 828746454143238280) (lf 7084324427007554584600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911)) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 11543347244) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 1103512760522489876) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 7231889371298733047830) (lf 1892581) (lf 1892581))) (node (node (lf 385035) (lf 10470088732) (lf 385035) (lf 385035)) (node (lf 15771984035) (lf 119858981978166) (lf 15771984035) (lf 15771984035)) (node (lf 99740291233317385788735498) (lf 1103492972131467326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723713584) (lf 891813893100847152) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10182836931262867980292) (lf 14362402902) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 123158725116000) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 828753600028393480) (lf 14698569875) (lf 14698569875)) (lf 1720444884563640382)) (node (node (lf 1279038238836817932) (lf 123155503644696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526453) (lf 16644030584) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 7674755338759085572108) (lf 122610245099679) (lf 122610245099679)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3457387) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 8486484153190006341676) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 1103473179177041956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 1071939182068957206) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695879) (lf 98965106819124) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 1116992771602710582) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167947789) (lf 1103512764549021776) (lf 5167947789) (lf 5167947789)) (node (lf 679987) (lf 108863999901766) (lf 679987) (lf 679987))) (node (node (lf 30238650327059) (lf 16107233392) (lf 30238650327059) (lf 30238650327059)) (node (lf 12282388627) (lf 1117010363385823308) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 1071957875511640072) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163)) (node (node (lf 6375858207) (lf 774704902915325980) (lf 6375858207) (lf 6375858207)) (node (lf 12013887643) (lf 8855491117547673960538) (lf 12013887643) (lf 12013887643)) (node (lf 140752589668560) (lf 6272586620770541846548) (lf 140752589668560) (lf 140752589668560)) (lf 3211569))) (node (node (node (lf 1188963496369373188) (lf 3408249) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503646887) (lf 981894682009878580) (lf 15503646887) (lf 15503646887)) (node (lf 12027664488512300269574) (lf 1103490771497566246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1062978719843958954) (lf 101165405241370) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187977) (lf 1035927978913873974) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 8855401031261475225664) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 6124985639985762959368) (lf 13893198023) (lf 13893198023)) (lf 2023543)) (node (node (lf 7896026205551422750854) (lf 1053967664244621323) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 126458199326806) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107521051) (lf 828743704692031500) (lf 6107521051) (lf 6107521051)) (lf 3244301)) (node (node (lf 12953297049) (lf 10469605404) (lf 12953297049) (lf 12953297049)) (node (lf 1564735) (lf 1103463281693196296) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 765693306419363860) (lf 15772442787) (lf 15772442787)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 12953264273) (lf 1116978477548535836) (lf 12953264273) (lf 12953264273)) (node (lf 69823350956063) (lf 1103475376321282056) (lf 69823350956063) (lf 69823350956063)) (node (lf 195719848542244) (lf 792714904183635988) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 13490069641) (lf 3539321) (lf 13490069641) (lf 13490069641)) (node (lf 1368229) (lf 981883680853688372) (lf 1368229) (lf 1368229)) (node (lf 118210990497987) (lf 1103512761730449446) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177957) (lf 7453277329477995986980) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 12886007872) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 9150620994035402981440) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 7305577260705321746440) (lf 16040845519) (lf 16040845519)) (lf 8523800679)) (node (node (lf 48929945329673) (lf 1053968765702455398) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957927) (lf 123159932829786) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 7674512144379207122956) (lf 120410684874907) (lf 120410684874907)) (lf 3211535))) (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 98967589650476) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421881) (lf 1103478675124649996) (lf 106115691421881) (lf 106115691421881)) (node (lf 15503777959) (lf 6125057705276382412822) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136398098442) (lf 10200743943) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 900825490804703286) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 1103512762401538096) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994831) (lf 936849888703545382) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 622599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 15705112682) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080987069898670224) (lf 6272586614173472079880) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 206716307161176)) (node (node (lf 10404368998033136959498) (lf 105563317338136) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 136354743648356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418591) (lf 6272640659568023879692) (lf 69825364418591) (lf 69825364418591)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 117659287601196) (lf 12148056227) (lf 12148056227)) (node (lf 6644359235) (lf 134700241453078) (lf 6644359235) (lf 6644359235)) (node (lf 1892553) (lf 7231916392896497319958) (lf 1892553) (lf 1892553))) (node (node (lf 81605370723245044590002182) (lf 94563100622859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 131953610063926) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576127045770) (lf 134703328460868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952559) (lf 1071957878195994672) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516071190661) (lf 15033491552) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 128656283254890) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 7305676339897124077576) (lf 47834326425623) (lf 47834326425623)) (lf 17249018049)) (node (node (lf 103914386186381) (lf 136349643374616) (lf 103914386186381) (lf 103914386186381)) (node (lf 136901614280857) (lf 1035945570495938646) (lf 136901614280857) (lf 136901614280857)) (node (lf 1008928926440472734) (lf 6124994653782087483412) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309863))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 9150620983040286703660) (lf 1368103) (lf 1368103)) (node (lf 1459221259480481796) (lf 1103489671851704356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407546245323) (lf 7453232287984164061210) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187857) (lf 981883684142137396) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 981890277923455040) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 5534653800828964536328) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 130854232637528) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279848181766) (lf 1106046) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 119855223881804) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287348761) (lf 909801897425715208) (lf 53332287348761) (lf 53332287348761)) (lf 3514795)) (node (node (lf 10671579287) (lf 98966515908636) (lf 10671579287) (lf 10671579287)) (node (lf 104465551409306) (lf 1035953267077333092) (lf 104465551409306) (lf 104465551409306)) (node (lf 6913024067) (lf 8781343814799604269076) (lf 6913024067) (lf 6913024067)) (lf 3375413)))) (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 864778000343957648) (lf 125354795368476) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12953575607) (lf 1103489669972656136) (lf 12953575607) (lf 12953575607)) (node (lf 130307497435301) (lf 1071957876316946452) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 106507) (lf 3359103) (lf 106507) (lf 106507)) (node (lf 1515687) (lf 119858847760436) (lf 1515687) (lf 1515687)) (node (lf 127008023044291) (lf 1103490771766001706) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 1071957877390688292) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 1116998268757737479) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 1638476) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 5682272789415183171592) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986798647)) (node (node (lf 84122774184073) (lf 1080992560946429963) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505339063) (lf 131956025983066) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410617757850) (lf 6124994649384040972300) (lf 120410617757850) (lf 120410617757850)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3342675) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 12953575601) (lf 1103496267310956556) (lf 12953575601) (lf 12953575601)) (node (lf 135805726941383) (lf 6494001593950499291158) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 702640716170477700) (lf 981868290979348504) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10994736874783047434250) (lf 109963377213494) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027399305) (lf 134703731900490) (lf 14027399305) (lf 14027399305)) (node (lf 8855513644349823500462) (lf 891803991590617126) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004465171) (lf 119856096297036) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686383) (lf 981902379933450326) (lf 16174686383) (lf 16174686383)) (node (lf 5839151171) (lf 7674539163777948139528) (lf 5839151171) (lf 5839151171)) (lf 2105581)) (node (node (lf 120407060603027) (lf 109961363947544) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297269) (lf 136354877866086) (lf 136901614297269) (lf 136901614297269)) (node (lf 105785658223678075989245982) (lf 7674638245168773726220) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 126455380754476) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 1103473178505953306) (lf 14161584323) (lf 14161584323)) (node (lf 1876169) (lf 855785094336987158) (lf 1876169) (lf 1876169))) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 8486466144289054965814) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448843) (lf 134703462678598) (lf 5436448843) (lf 5436448843)) (node (lf 17248952529) (lf 936845485422542896) (lf 17248952529) (lf 17248952529))) (node (node (lf 810733705035423890) (lf 15301640203) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3691405331) (lf 15033172044) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 8781415865796572561416) (lf 118211661586583) (lf 118211661586583)) (lf 1157561459784024256)) (node (node (lf 846763051944411276) (lf 963853891597418520) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9150449853405433594008) (lf 8412724223781565628506) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6510338129) (lf 7231799298206673846292) (lf 6510338129) (lf 6510338129)) (lf 3244331))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 100067638165556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125357748953282) (lf 134701180977188) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407411962059) (lf 7453250302382673575962) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 109963377696822) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 7453115184498247565320) (lf 6375989319) (lf 6375989319)) (lf 1859795)) (node (node (lf 100615985504407) (lf 1026940571136852058) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 1117019159478976588) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549291054346977304) (lf 1071931485487562760) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3211529)) (node (node (lf 14966579351) (lf 9150404801462079504412) (lf 14966579351) (lf 14966579351)) (node (lf 1548445) (lf 9150639029324633423974) (lf 1548445) (lf 1548445)) (node (lf 15772459235) (lf 738671708655091732) (lf 15772459235) (lf 15772459235)) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 1008911880251703440) (lf 136349911810076) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 106115691372703) (lf 134699301928968) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 8781587009179482718228) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 3473791) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 128654940913716) (lf 12416491657) (lf 12416491657)) (node (lf 8486466154191170060422) (lf 134702523875376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574823) (lf 7453250308979743342630) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403094675) (lf 1638411) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 128656283091020) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595529) (lf 6493929528659879837704) (lf 132505178595529) (lf 132505178595529)) (lf 16712130743)) (node (node (lf 10268876937) (lf 136348502573176) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841239) (lf 126458870415456) (lf 105015642841239) (lf 105015642841239)) (node (lf 794701) (lf 675616915825278988) (lf 794701) (lf 794701)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1008916279237279788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17248559281) (lf 1103478675661520916) (lf 17248559281) (lf 17248559281)) (node (lf 9076870067985174806694) (lf 747680007421476886) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 139271) (lf 1116976279532273688) (lf 139271) (lf 139271)) (node (lf 129204227498147) (lf 1026920777310109750) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979639883) (lf 134706147819630) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 792726998811541546) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465157) (lf 131948912148491) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686381) (lf 1117012567778066522) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 738665111585325064) (lf 14430134467) (lf 14430134467)) (lf 140753864851644)) (node (node (lf 1286173) (lf 1035911484024651800) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 15704506474) (lf 12416639129) (lf 12416639129)) (node (lf 123710025162959) (lf 999900281742016524) (lf 123710025162959) (lf 123710025162959)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3359083) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 11543756844) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 1103492969715548186) (lf 15235342531) (lf 15235342531)) (node (lf 1117024664420122824) (lf 8781532967083465801750) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 1695883) (lf 1695883)) (node (lf 130303739125901) (lf 9150620988537844842550) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448837) (lf 1103503968053215306) (lf 5436448837) (lf 5436448837)) (node (lf 974947) (lf 104465953390654) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 15704580202) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 16107044940) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 792708307113869320) (lf 135804116066455) (lf 135804116066455)) (lf 3227907)) (node (node (lf 6375596059) (lf 8634112137980363456536) (lf 6375596059) (lf 6375596059)) (node (lf 12819259563) (lf 8855464095949909688410) (lf 12819259563) (lf 12819259563)) (node (lf 15101321425) (lf 8781325800401094754324) (lf 15101321425) (lf 15101321425)) (lf 3391789))) (node (node (node (lf 9739988966106397196292) (lf 3539315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 8043645206227906461748) (lf 15503515811) (lf 15503515811)) (node (lf 125357748953220) (lf 1103478676869480486) (lf 125357748953220) (lf 125357748953220)) (node (lf 1071986469458690250) (lf 7453277323980437848090) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187981) (lf 12214951990) (lf 1187981) (lf 1187981)) (node (lf 7449485359) (lf 136352327729216) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 5534689829625983565832) (lf 14027448519) (lf 14027448519)) (lf 2040053)) (node (node (lf 6715326495144419672198) (lf 1053965465221333003) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857884217955877012) (lf 119861129461846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 6124985642184786214924) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 12953313433) (lf 981894680399265820) (lf 12953313433) (lf 12953313433)) (node (lf 12685058221) (lf 1117021358905032810) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 747678907909849108) (lf 15504007363) (lf 15504007363)) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 8634085118581622439964) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 1103464381473275916) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 6493947550754970746902) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155085) (lf 774702707851493400) (lf 1155085) (lf 1155085)) (node (lf 1515697) (lf 8412697181293080428596) (lf 1515697) (lf 1515697)) (node (lf 13490512069) (lf 1103492971191943216) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324303) (lf 855785095410728998) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 128656283328618) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672337) (lf 14631370842) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 675614716802023432) (lf 132506252353681) (lf 132506252353681)) (lf 1117028512710705334)) (node (node (lf 1269787) (lf 94568200896536) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 15033417824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 6493947545257412608012) (lf 53332690034775) (lf 53332690034775)) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 981879282807177260) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 1103478675795738646) (lf 5033730115) (lf 5033730115)) (node (lf 16712081639) (lf 7453250300183650320406) (lf 16712081639) (lf 16712081639))) (node (node (lf 385031) (lf 10469212171) (lf 385031) (lf 385031)) (node (lf 8633859947400709554314) (lf 123157516910646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416439491) (lf 134702925807678) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792661942320) (lf 909828291610361904) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 99516071190675) (lf 14362001419) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174817457) (lf 1053968770064531558) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 7453232278088559411208) (lf 1761367) (lf 1761367)) (lf 1720444884563509310)) (node (node (lf 10537361557) (lf 125354526933016) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703129) (lf 8412697199984778100822) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008928926708973774) (lf 8781559983183671934988) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3539307) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 8634058105779951190060) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1103475378200330276) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 6125057707475405668378) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433759) (lf 12080021511) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 109964048302144) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 134705073340504) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 111063023157322) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47832447049751) (lf 16107044875) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466531) (lf 1035947767908483148) (lf 1466531) (lf 1466531)) (node (lf 1108003719927611542) (lf 7453376393276635529224) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326211)) (node (node (lf 1302683) (lf 94568469331996) (lf 1302683) (lf 1302683)) (node (lf 104466222563498) (lf 1117012562812010586) (lf 104466222563498) (lf 104466222563498)) (node (lf 1859683) (lf 6493947549655459119124) (lf 1859683) (lf 1859683)) (lf 3244337))) (node (node (node (lf 1188963496839159814) (lf 3424633) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 127005875298467) (lf 1008916279774150708) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106338197510) (lf 1103492970520854566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071985919098699946) (lf 7674755346455666966554) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456905) (lf 1080963973643681803) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 8412697187890150195264) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 6272559592575707807752) (lf 14966972619) (lf 14966972619)) (lf 8523817079)) (node (node (lf 1253401) (lf 1080989262411497483) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 128657222615126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 7010429357724455305228) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 15100780697) (lf 1026906483658948636) (lf 15100780697) (lf 15100780697)) (node (lf 35738356211759) (lf 1103464381204840456) (lf 35738356211759) (lf 35738356211759)) (node (lf 8634112179769926238370) (lf 8781415872393642328084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473729))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 286725) (lf 286725)) (node (lf 15100747921) (lf 117658213859356) (lf 15100747921) (lf 15100747921)) (node (lf 69823216672815) (lf 1103478674856214536) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603336999258325028) (lf 8781442893991406600212) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 12416589991) (lf 1008905279020564532) (lf 12416589991) (lf 12416589991)) (node (lf 127007083520195) (lf 1103478677137915946) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177901) (lf 936849888569327652) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 12885426187) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9150639008433912496192) (lf 12819243183) (lf 12819243183)) (node (lf 8781650092566125297862) (lf 7453151213295266594824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800663)) (node (node (lf 1261056275853262868) (lf 1080990363466727526) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101717107957911) (lf 125358956118106) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244874) (lf 666609716570521612) (lf 122060489244874) (lf 122060489244874)) (lf 3244303))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 8043591158634331406380) (lf 12013838499) (lf 12013838499)) (node (lf 12953575613) (lf 134702523580428) (lf 12953575613) (lf 12953575613)) (node (lf 131407143526599) (lf 7453223278585886048278) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293082253) (lf 10201653272) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994466657705893576714) (lf 105565330604086) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027399365) (lf 134702926594110) (lf 14027399365) (lf 14027399365)) (node (lf 131407411994799) (lf 101166210547750) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 1105996) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 16107765872) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 6493947543058389352456) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 25233924184)) (node (node (lf 10671595675) (lf 8412580072309605793816) (lf 10671595675) (lf 10671595675)) (node (lf 106115288719541) (lf 15301853284) (lf 106115288719541) (lf 106115288719541)) (node (lf 105785658228184424664186958) (lf 828753600296828940) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 119858310889516) (lf 15369281699) (lf 15369281699)) (node (lf 5570650179) (lf 1103503964563554326) (lf 5570650179) (lf 5570650179)) (node (lf 16175112393) (lf 7453277321781414592534) (lf 16175112393) (lf 16175112393))) (node (node (lf 1187979) (lf 11543830572) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212746) (lf 1103512763743715396) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194321) (lf 891809489148756016) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516339626117) (lf 15033171979) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 131954818138224) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 7453250292487068925960) (lf 52232641372183) (lf 52232641372183)) (lf 17248952545)) (node (node (lf 10537312397) (lf 10201579544) (lf 10537312397) (lf 10537312397)) (node (lf 12953526425) (lf 9150639020528540401750) (lf 12953526425) (lf 12953526425)) (node (lf 1004422578034032798) (lf 6272568606372032331796) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326247))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 9150666019036560490540) (lf 56628540137507) (lf 56628540137507)) (node (lf 11953940561512599404548) (lf 1103490771363348516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407546245291) (lf 7674593216869081333786) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1140957193) (lf 1080962874132037643) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 117660629778496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 5682227753418909384712) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 936857580050448454) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 1032203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 1026943867054456908) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882073) (lf 8191264170624869285896) (lf 66526426882073) (lf 66526426882073)) (lf 3547567)) (node (node (lf 12819095707) (lf 8264952078723155656732) (lf 12819095707) (lf 12819095707)) (node (lf 1581245) (lf 9150639028225121796196) (lf 1581245) (lf 1581245)) (node (lf 6913024035) (lf 6125057704176870785044) (lf 6913024035) (lf 6913024035)) (lf 3391797)))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 1008893188419813520) (lf 126454307012636) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12953575599) (lf 1103490769484300296) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 891794095985967124) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 1368201) (lf 123157382692916) (lf 1368201) (lf 1368201)) (node (lf 127008023109831) (lf 1103492970789290026) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929895) (lf 891802892078989348) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812127763) (lf 1116998268757737483) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 119860189937740) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 6051207670890045292552) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7986667575)) (node (node (lf 10268893321) (lf 128651317035019) (lf 10268893321) (lf 10268893321)) (node (lf 101717107859607) (lf 136354072559706) (lf 101717107859607) (lf 101717107859607)) (node (lf 794715) (lf 6272568601973985820684) (lf 794715) (lf 794715)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3178841) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 8043645201829859950636) (lf 15235080355) (lf 15235080355)) (node (lf 17248559295) (lf 1103512759985618956) (lf 17248559295) (lf 17248559295)) (node (lf 135805726941351) (lf 828753600967917590) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 774698310208405636) (lf 1026904286984699928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745468587) (lf 13423263798) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 134704134553680) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080995317913600174) (lf 936839987864404006) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 15944596496389) (lf 125353386082380) (lf 15944596496389) (lf 15944596496389)) (node (lf 132504104607919) (lf 1008923977697722454) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 693629115311538184) (lf 5839151123) (lf 5839151123)) (lf 2007277)) (node (node (lf 14698127515) (lf 13423018008) (lf 14698127515) (lf 14698127515)) (node (lf 12953526455) (lf 15436071014) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195735) (lf 909828289194442764) (lf 123710025195735) (lf 123710025195735)) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 128654404042796) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 1103478676064174106) (lf 15235326147) (lf 15235326147)) (node (lf 2040049) (lf 101165136805910) (lf 2040049) (lf 2040049))) (node (node (lf 1695889) (lf 1026915279751708683) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 963870384271835190) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1103503967784779846) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174948529) (lf 1071953475720118320) (lf 16174948529) (lf 16174948529))) (node (node (lf 810731505810817156) (lf 15435874311) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 15301640268) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 828759097586614280) (lf 135804653068487) (lf 135804653068487)) (lf 3162371)) (node (node (lf 1302559) (lf 8265123213309972791320) (lf 1302559) (lf 1302559)) (node (lf 12819341491) (lf 8634085152666482901082) (lf 12819341491) (lf 12819341491)) (node (lf 53332690018385) (lf 7305586274501646270484) (lf 53332690018385) (lf 53332690018385)) (lf 3260715))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 10847144912192639614982) (lf 8043600170231632674868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 109964384813188) (lf 1103503965503078436) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407411962027) (lf 7674611231267590848538) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 100064618446902) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 126456722931776) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 7674476113383164837896) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 118208171548823) (lf 1080983764853276683) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 1117021358502264908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549304248486510616) (lf 5534689831825006821388) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3227913)) (node (node (lf 14966841503) (lf 105563585773596) (lf 14966841503) (lf 14966841503)) (node (lf 12953559221) (lf 9150666050922397696102) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 8781388850795878055956) (lf 15369789635) (lf 15369789635)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880117485712) (lf 10470015004) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 12819292335) (lf 1103503963624030216) (lf 12819292335) (lf 12819292335)) (node (lf 13208400242012121219142) (lf 1071938082557329428) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 1515685) (lf 131953475846196) (lf 1515685) (lf 1515685)) (node (lf 8486466157489772093574) (lf 1103486374122078256) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826438324327) (lf 8781415882289246978086) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 117661167050838) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 136352864600140) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 828744803935240200) (lf 132506252353743) (lf 132506252353743)) (lf 16577781975)) (node (node (lf 12416393365) (lf 136347898544139) (lf 12416393365) (lf 12416393365)) (node (lf 105015642742935) (lf 128657893703776) (lf 105015642742935) (lf 105015642742935)) (node (lf 794653) (lf 8781325796003048243212) (lf 794653) (lf 794653)) (lf 3293461))) (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1117002670294368300) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 134702523645972) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175128805) (lf 8781397859094644441110) (lf 16175128805) (lf 16175128805))) (node (node (lf 253969) (lf 810733703893778460) (lf 253969) (lf 253969)) (node (lf 15772000427) (lf 1116992771199696950) (lf 15772000427) (lf 15772000427)) (node (lf 99739700883462732043010058) (lf 1103489673596534846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856716849) (lf 891806190613872682) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182728842672787832836) (lf 8456339467) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106114751766673) (lf 119860190232666) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 6272640657369000624136) (lf 14430134419) (lf 14430134419)) (lf 69826438225983)) (node (node (lf 15944730714125) (lf 117657945423896) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 136355548954736) (lf 16711622839) (lf 16711622839)) (node (lf 123710025162911) (lf 1071957875780075532) (lf 123710025162911) (lf 123710025162911)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3391851) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 8634040091381441675308) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 1103503964831989786) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 891795195497594902) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 94566456066059) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 1035927978309894198) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1103512764146368586) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1071961177267748926) (lf 974899) (lf 974899))) (node (node (lf 30238650343447) (lf 15704342539) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499315) (lf 16643981388) (lf 1499315) (lf 1499315)) (node (lf 1108007568553951430) (lf 8781442887394336833544) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260675)) (node (node (lf 4228112407) (lf 8855473066865280729112) (lf 4228112407) (lf 4228112407)) (node (lf 12819259547) (lf 1026940570264436826) (lf 12819259547) (lf 12819259547)) (node (lf 17248821471) (lf 6051225691885624573972) (lf 17248821471) (lf 17248821471)) (lf 3522861))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 109963242995764) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 134702523793446) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690218) (lf 7674638252865355120666) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 12885934144) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 5682263782215928414216) (lf 14966989007) (lf 14966989007)) (lf 2007269)) (node (node (lf 7895918115861830975622) (lf 123153758814219) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 123159664394326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376087627) (lf 6272559594774731063308) (lf 6376087627) (lf 6376087627)) (lf 3178765)) (node (node (lf 15100797081) (lf 1053952274437324828) (lf 15100797081) (lf 15100797081)) (node (lf 12685058205) (lf 1117024657439916144) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 6494019607249497178132) (lf 15504007331) (lf 15504007331)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 9150593952646429409308) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028272) (lf 1103472078054785036) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 7453178242589612261398) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 810731504870522904) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450121) (lf 8486484157588052852788) (lf 1450121) (lf 1450121)) (node (lf 110514274869385) (lf 1103496269726875696) (lf 110514274869385) (lf 110514274869385)) (node (lf 110620845065368920025317422) (lf 882806693175001126) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 131954818211952) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446929) (lf 15034024032) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898670280) (lf 8781325793804024987656) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2039929)) (node (node (lf 10404098780955983101962) (lf 7084360455804573614104) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 126459138850916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 7453178237092054122508) (lf 69825498701915) (lf 69825498701915)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 1008900880974053420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570601027) (lf 134702523662358) (lf 5570601027) (lf 5570601027)) (node (lf 16175128777) (lf 7674611229068567592982) (lf 16175128777) (lf 16175128777))) (node (node (lf 385055) (lf 10470121500) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 125356540198966) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 1103503967247908926) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723467824) (lf 936849889374634032) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 99516339626131) (lf 14362435670) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686353) (lf 1080990367828803686) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 747672310840082440) (lf 52232775721031) (lf 52232775721031)) (lf 1720444884026638398)) (node (node (lf 10537361549) (lf 126454038577176) (lf 10537361549) (lf 10537361549)) (node (lf 136902151184565) (lf 9150566962934502342742) (lf 136902151184565) (lf 136902151184565)) (node (lf 8265145767599913156766) (lf 1071933684510818316) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 8855419034664868462636) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505150531) (lf 1103478676735262756) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545428901930) (lf 6272640667264605274138) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695903) (lf 12080701492) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 13423345728) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 134706147213400) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 114361558040656) (lf 2023669) (lf 2023669))) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466515) (lf 1053962166686400588) (lf 1466515) (lf 1466515)) (node (lf 1108007568553853078) (lf 891787498916200456) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3350935)) (node (node (lf 1302679) (lf 8043555121041219354652) (lf 1302679) (lf 1302679)) (node (lf 104466222563482) (lf 1026943868799320160) (lf 104466222563482) (lf 104466222563482)) (node (lf 6913040483) (lf 7231817312605183361044) (lf 6913040483) (lf 6913040483)) (lf 3260721))) (node (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 1035937877538422836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 1103496269055787046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177963) (lf 8781559990880253329434) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940553) (lf 1116992772206690358) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 8634058116775067467840) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 6493920521460625080328) (lf 16040714443) (lf 16040714443)) (lf 8121147495)) (node (node (lf 13745439023113) (lf 1117018060974129252) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 131955757547606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 7231790286609372577804) (lf 122610245066955) (lf 122610245066955)) (lf 3293453)) (node (node (lf 12953297041) (lf 1035913683047907356) (lf 12953297041) (lf 12953297041)) (node (lf 35738356211743) (lf 1103466580228128776) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 828759098391920660) (lf 1876069) (lf 1876069)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p33083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e401a502780aa3e327dac0ed1f6940961f882e29f3b01b40ef818f02e9368e16182c11b451f2e7ce87ca9e3b175478e5023809a03cc7c640ad812a03d4056449980e212623fac79d0fe940862e185c51fb314cc2c647ad9fb21eb280fc1030a4520763fb881c8f4f221c3d34fcd811a03a41638043013d1f1600b8fcd0f89407603781df071e05d280dc1df01c53efe245855c9e1b3efc156478980a63c32136c06704d903163c480c4a03301340798f909fd7005c7f5809ea02f041427a80e2a02b0414809c4f701c53fae7f5877aa02300c4239500f8656038a3cac8610f29403635b850ea01702447dd500990161daa803c7a9101940161da839ca0071ad42915001894e148a7ffc5110b2a143a7fec4411fcd3e567ca80c49ee30bdc7b84ff9901a206644488189f2f026418180e28f07018c0628783110e1dac03c80071ee516b639b85ac901f03147cb81608f0f03143c18787110e21dc3b5880f1ff211ea264c09b09913fee037830501c53fe600480789fef0dec0024ff586f63eea7f9c039014516ae2e485aa9fe31dbc3e64fef89be018c220847c9fdb018c23e4f799ef203127e7c063007a08747e782ac8f1b1e340624feb90ee1d52205c73708153fa60628783110e1dac03c4fe78cb212ea7f2c76f10453f8e3c180c49ee73dcc1364873911621cc36e407580c601d27c0c76f0fb901f6031807c80eb00f403a400580c6001441f87c504d600440038f80800b018c3b987a100093e567ca82709fc31e743d54f85802e03147c287528fa320fc3e848158fee20523c2c78501893e1e0628f87033d3f7e7e984229fbb018c073809f00ee3f6e3b7877a854f02441534fd990c21f3a7ebc8270fee1e027eac7d1107e1dfa7e9c87d0ff53f464e0813114213f3e3e880171f9b20fc3ac487d90fe21f23c5c78b01893ce632086b28f931f2479c83209f973d841b24fc98e0e168439e4fc78dfa1c8a436c0f510d92236447888d1ec91e463c888890ed93f1627c80e29f8714142e140ab81e602aa7e0c06d03d60e2c0ba4fbf818a3e143e54fbd910e1f223e0c8770f811dbe43b876e9f6b019c7da4fbb80ca03147cb81669f733d843914fb78f963e741914f31809e3cc27dac03b00e93d8e7b187228ef322243bc4f6d9eda0c8a057c095015d3ece77b88429f4b0244033821f1f4a0aa47d8c7bf1f5f22243e54f959f2a1f02057c0f9015d3eb60338fa4898f026c2634f9381d20b1c19140ab812a013405547bd809a013c0e6475f813613cc263475b902a03143af878c8ea31ef43e287510eb61dac4098f929f571e1c0624f939f2601e27d4c877101d3e9e3e2883f10253e9610f826c9f4711042a38482800b01d4002815e9f43027c1908f9f8ef23e7644487da9f37026c7ccc4f301c51e7643b879c9f2f1e747cac8770f0d1f863ad87e09f27002423e4f91812a02ba436c095038e21b23ccc8870f313dae03a80c51ed61daa7c7c8610f593e3604a80ac9efb3df43de4f8b83a2057a7c4c8870f791ea644487a89017221c4054f878f523e1644487849ef33de43c54f83822605d23cfc79f10c21f0a7c0c15f00ea3dfe3cc8f7d910e1daa7bdc8890f213c8e04d8f229ef309ac7bbc75b0f893dd644888579116215a7b9c7c5018a1d6c3c54f71843e09aa7b7c3211edb03143ec8f6b910e1e0a436c05501551d8e3b1886c9df71bf43b4873a8fe71bf477d47678a02176a117c7670fe508b6116822f0de51da63b4888c9ed305c41d04f678dfe1c827b2c6fd0e793d8e1b38f6190f61f9e44587e69ebb1be47ae476190fa1d843fd841e8ed31da443c87249ebf0c5c20f4f5d869e0dc21d9c7150dea1d141d987289eb71bf43924f59844e00d27abc7090e790f161f6814307891fb644787ec878b1bd41a883c506e13d56446888f0fc93d4e1a383668f4b05641bf47658eca1e927a8c7610fe20dfa1a0c3df07c20d7415e432f86820cbc0714f4f805e00c42fe4f4d84660c3c15e4f4b863e108a7a4c30b057914a623080171006221c3a7451f8a3e033c2944f47803a00c42374f4587be0f8c04c8225061a0af27a1c5510a9204922afc4510abd3d0604d84fb08a2132279fc6f907760fbc1b74f3d8316044c0a44f3b8f7a3ce644387d89e6f0fac1f14f3587e21cd2799c07109261c5c2484f3180d603ec0ca808880030024002800109c2150c23d81611e5f2044796c8610f3d3cae2498f298c36188c3794f2787d20d441b7422981aa036c01a4227844e08a43794f2580e213ec2484f2389fa1322790c0fb03be063c1064f1f8a0a038a78ec4f703c616fa78dc0fb03be063c1074839910e20e278cc18b042f044c0a54211842e032c1084f178baa3c5627b85269e2704041a14f1186121ac22afc09b09f6130a2acc55f0dd215622ecc5d90e69174e2e987349e17026c2258f0a8b8313d4038849b0892124a2dec5c101be16f2787c1e30baa13dc2e14f0d80d603fc25480889e1713cc26142618a6a14dc37886e306de0936130824d00693c2638185690e493c1e1f987349e0b1c8c3028f0390f6211644588449e031bc437483b504f60e8277fc6f10dd207940f3839e9dfb144c28d80e29df71c8c39d8ef990f23bde447888c9deb1c042b387249de7048c0d94ef19732158c5bf4eef8e061c92776c7250dae0d92775c22b061609fa164c31b0591) (ReplayFast.packedGroup 6 0x10da873c87d0e49439627b851d01c5438e2f08660a1c3019c4098fa91eee3eac006826ca1bf024c275885aa1bb025407a80e2a1b703e486cc0591f19435e0be8076a11f040c84750d58ef22032869c0ef01ce03b46d650d188fa433e80480788b0314040ee85491de6160410085bea027078c0819012a19b01942a388751e5e059a865c5f30ce9432601f847d1b7b402403b4db99b7a18546dc4f9d82363e72863c5b90a66161a779c5811de543160eb837b02bd415e17b821f1f6a415c3b5503d81da0bdc10f903c9ad314cc2d785868fa71f343e98fa9104e120428886110c2a1ad48318d68a0730bdc10f9038a0ef1a0483b4dbb81e203a46dd50458ef23ebc8224fb7858208747db50c380b23e427bcc08f00ce0bf40e98f78a183077c2168214a17f00f403c50298bf640a2316c031022e046424c86278c4e18b437950bd8522389a85dc307068542e668c81811ac942de22a84530de542d640a847a9f0f024417c8f86a167052c858c3f706dd3c3604882f91e191eb67be826c886b06d43d64431886a10c439a50af891626fa82dc1e120b542b616d8f90a1570d3c1b750a98a021262853c49d092542962ea8214a1470afc05850a18072135c84fc077213b3f6c050509b8eea209c288509983da05d284bc1910419421e20d83ed210d425619880aaa03701b480d50938da21b2c39a50918aea0692847c5d50425423617c87a71f7a422400882aca11703dc02b82d71f2142260e9819ea10f0d5c1f144118822038a842c30703de4052841c1ef1e3d420635886af0be619ea83fc43b08f541f60bb8031092141ee8178470a0f314148314f1f862a3c7a83bc5ed0cf541d63c9877aa0e7135c0505071858640e2837c4f5092141b61b287e70ff2107a835c1611e5a1d5a834c4f50a411b3636686c90e690b7e2c685c685bb0b7c16e8734a0cf112423750658a8e059a831c3150d61411e01782629acf137427184e109ca359c6ae8d6903de01c4823506182c23f840d0505f826e41763ca87569b47112424c4ced8586368c14a8ceca0b7071c0cb820ca0b3087c82bcfbd055941560768fb500ee00e46c1503d858600e481e50538a7a184424c47ad833e1eb41565051844e098a72cc0791efa3dc2709ce1302fe061472c504f8ede01e2709cdd10306384a80bc0ed202d40fe07682ef058240fa430c6f90dea0f323f2c82b0fc90b96085821f00ce0bbc04882c10f92011c43082a90f9a1ee43e08755048208fc13585e5068e1c3421087f9108a21cc21f860285c30b9439982e09f6f0bbc7db82a8a09b112424e8470a097207c286504981ea3e42823c31501c5411604f80070551410e3b78076a0831124238503f843a00f481ec2a91fe201da81dc68305cd40e604f90379faa0aa23e4c091058208743e450359efe01da819cff100f140c63ff8420a05f113c22686f2a05b075442d501d80ae0b7c7c850178d6e13942874ffd862a106a7f9cfc1023a0f8a7f6c7ed0fc93f9e1788fe381d2010c1638f949fbb0e8c0bb4fcf86da3e9602d814e9f4703a4178804304360b1c13587bf1f121de43ec809f064206d420e8f20815b015405643a38e360e721cdc39b0dd60e8a7d0cfa708f91f2617787c89f2b02347d04f7380ce3dca795c0671f29223e0388f2a9117013c0a7488981223f3a3a8c0690ea1221e077850c90ff024c7f3487781263ff22d6c4f10b5921d62748fa290e302347ee486f80e2405a432c4e11fd9218e0468ff290c30bdc7d2407980c601e203dc06300f501de0318076833f023c0cf426b80ce09aa051c08d01450aa604882a88343023c0d041a5811e069223fc06908fd11f6034847c813f023404f44b9812612e223dc06908f5120e0348482890301a4240426f80ce09ba139c06704e509c6033827082cf01940b3416180ca05820b1c06502c50596032816482bf01940af44b7812612da050c08d0141029604680a4855b024415644bb812612ea155c0910555068e04781a290bf064480e485190fe21423f8c87f0fe1211e43f88468fab222c3ea47b391161eca3aac8770ea920ce43b88328f7321dc3dc479390ee1e4a42dc8871fc51d3e443874e902f221c42f4801910e205a3ffc8010ffd1fae40087ea8faf20043eb485590de216a429c86f10a5212643788489057223c415484d911e21523fbc88f109914c63fb853090831fdc432483f8fee210241bc7f7106d209e3fb882690131fdc404483d907e218a3ddc83f0f7520a64308828906b218441e482d90c220d23aec8890eb91d4e4448752900b222440247b791121eda36ec8750db920ae43886dc8a6320b42984829905614c23aec8290a61005e3ae80168eb31d6400b47578eae005a3aac755002d1d4e3a980168e9f1d3c00b4f7180ce3dc27c5c10f00ca3e2a7a6c0991e993d2604c8f489e2f040c78b44c38136130a059c09501650dce37c837286eb1be41ba44c58136131213fc06f04fd0af604c82bc892701c4249417580da05d20bcc06d02f105ee036817a811301ac04440b1812a02c20bbc06d02ed183e37b860e86e31be41b843778df20dda1b7c6f906dd1ca637a87289de7025c77941b3812e06ca24ac0710929125e0388496892301c42484f278df23c9a792c4511e493bae0378eea815b071c05647c98f920aa2815c06d03be06440ba4f8383be01b40c58f82a053)) (q (ReplayFast.packedGroup 6 0x459c6ec87ef02220744087817d0a7a05843cd87a9034a15d42af819703320f5c6c890dd060e0c441768faf0af6354c6a38d3d043e0a9c6c682c11a65376e02481369bb3026418680e29b2305f429e810f03a2023c6c881b522ad36b607680769b2314f40b08f2d0ee207847fe908f08360bb41838d911af236b46758dd7807603bc03b4d9182c23cb43b88d9119e633bc078915c9b23434c8af8d8f807601da3f7c11108561bc437581910ab6459c2ae81970332363c18887ee9b1f0f3c1ea837903c20f5c7fe817d1b1e45a46c883070fdd363e1ae835f07aa07841eb8ffd00e214040be853d012a437417683071b1a343c01b80591b3a363c67b8d251a5e348c6908109043e0b0415387cd0f2620cc6d0c137036a084c2e4856c9b1f01c428090dd05da05f429e80ed1b1e40842e481fd1b4201dc3b587711f7a20b46eb821f21460a9a6ebc56d1ce1368672f8e691cca397432c903e9b1f157c6c785af0cae084c0da8da11bb640fc6eb4da181da01dc3b68f7b1b3f042409b4d9d80e2140486e82ed00ca39ac6938e611bba39cc048821f021201ec3b58fbd0e9e0ab421e86571b1e39d26cdc06519ee34ac6928d231a520424049821f009210f482f4d9981da01946cc8ddf1bca376c6f08dd9007e10f4048821f00ee1dac86f815b0e9d366607681090f2300ec3c880769b23366c6ce8d7119ce36846cc8d9f20ad1fbe1bc916a82230de40f0842b0de21bac0c8855b0aba01c4280819702220b943f78d911b9b0c1c20d47ef8dd61bc40c8855d00e2156c280819902fa10ac0f090dd060e345401d87ef01de392484781b5037e3874085807b0f231e4409b4d9783c2423c0df8d8d80ae1b9437886eb044e02540f0835f1a1d1fbe0c881990dd61bc42ae807103c2156c28090dd060e345401d830d1c720c4471682ed02fa0d141fd83d71c3a184e08585e58122087c03380770ed63e243a78fad08721794308870d09260dfc3f7849d10e610fc72242e583c237246b7830721b904461bc81e108561bc437581910ab63ff48b3855d0a02065c0cc817d0dca0d141fd916d01a60bb4188830d05ca37146b78dc719ea37540768d8d0426175c1e783d70e6a370430981109b1b0de40f0842b1ffa375403885010dd61b941a286f107f606fc6e08111006e00f401f8dc31b9a089c22486dd86be00d2088c07702221db2309c03d203a370a088c091043e019c03b876b1f123eb4308870d0c260dfc3f7887302221d4c21c843f092612746e642e586f2459c1724447889201647c8868908e510d601d80631f6a087c3b5876d1f7a3e247bd8fad0e1a0dfc11782ad0122195c2f18f41086a196471186dd0216111c3a744359c3e042c09b42e5832e064437886eb0ab615748b6830d06220bb40f0842b1ffa06640be83cf07ae0b946c680b701e203b468d8d131a1a34448478d970216087c21a42e586ba0d7c1eb83cf07aa1bac37881910aba156c2808197033205f421581e107f645b406982ed06223634687803705ca390c6898e1b1c56042c72a8fb50426170c3b581b50aea1e9c0d14e558b92175471f86b709ca389e84d807685cb1bc4375855b0aba343c0be8d9705c9343e0388501006a114481081fd1f190b9601b80571c4e1f343b780771a1a34441728d0e9c4f0ab48a3821f1c49365e37586f10aba156c280817d0cae363c81081fd1f1a02c401b805900ae0afc6cb8d191c4e38c410e8ff09b2f024432c8d1f1c6e388c72a80631f6a087c085843d1b271d4c3b64d8f8a0211442624d8d99ca365c6c78d8d1f6a087c3b58fbd055a195c32c8d931e8245a62d79168a2db10ac8b5c1e1083545a60e68212a2cf10ac0f0837922cb033420d516380820bbc161916305561f343e8876f0efe01dc04f81b71a19458e16186571e82458c68f86591a31458e02080770eda1de4431809f099e06dc70f51619b8e33d417782c3007201dc3b58fbd229e0a9c6e1821f050637128afcd771b1635c46c2809105de0744087915d89ca203a6cfc6570cb23d046cf515ba29e0a9c690821f0506348a407c065101d456608481b722af07440cf8fe102c13fc67da8ff1054d455610f82a6a2a71adc80b8323099e0b0c2af8e6ca2a3017c01a514f843a0b14153514d830637fc1508cfea29717d48a4c7190de51f2e17783210f960a9a8a3c2ef043a0b041544f9f899e0b1c0518f9f0645451635b8324a287079408d817a892f140424b512389f6448a8a0c34f07ee0dc289fc65d227b0fec15283dca2770f5c843513985b603dc7c85137881a0d5c1ee51358bbe1812899c6190fee210a898c14306e144be127836ea25b1d1439a41538a6616220a6c153003a0532895c6910e7544a6186841aa24f19fc39a512581f21492891c45109251d06301884710b111d63a0873488db11b40108474a243016488fc44b08dd1fae3f58364a23b0d441f1511b835e073288cc71b073d445e3a585daa22b1d1c39a5113868e10041bf511187de1cd2887c34f06e5443615b8f368cbf1a4432f510b8bda19d2884c3fb07bd441e38d81710ab544160d78588a2072014410510190f61c9287fc7490e6917be2f885ef006943f61f58734a1f71c9487ccfd3084143de10081f301c50b2e18d82caa1eb0fec21050f3856e19da878c2b707b943be11282bca1db024c04890e2a1d721f442c50e98662) (ReplayFast.packedGroup 6 0x34640778d1b1c720b947168e4b0076042c0c285e49a37043c8ab84470306381268cce49088e380a687c42b1a0707848b24cf5807233be26780a099d715f425b4ce785ea3a5a223c10b02fe455a0cfc379085604440f08447033d1fbe318827e888f02941bc842b0de21bac0888351079a0d7c815861307ae0f3c1ea82a1068a07841fd855b0aba14047fe85af051a194c321855f0836124c06682ed0042112410681b5029e07342238e211b82386c70e8e19030a10d2223c4471bc637740c18d98888f05fc01d8d991b3902961bc842b0de21bac0888351079a0d7c815861307ae0f3c1ea82a10dca078405284b519ce343407a905b041a085467b81b50e861cd4697855b0aba111c0c085af051a157c6cd461383c2373225ac08f05421bbc37586f1085607841ea83cf06a20d7c25a82150422039408180f5036a33946758ce919de01940e8819905de3e3c06284e51ffa33ca25ac42b079a067429e81e10ab615742808ffd0b5e0a5c32986430abe19f420d8493019a0bb4010820d036a053c0e684b50fde043c8ab81990f5e1f447c88613057e060467e8d0b1a0e196415547ef9a26347c68c877f8cb22c92309cd6d1a6a352c6b28659228d12d668a8d5519fe043c0c09156814b044437786eb0dca1bc421581e106f20274052819d096a0f541e783511fe60f343a1855b0aba3ff42d7829d052e192c327855f0cfa1cd4170868a896b0de4088842b03c2067e8b2821483330744087819e814b0a8421581e1014a066410a8211018e03240728103020206d41ea83d706be0d746928d2d1a4e133c26b82c305de34ac694915b08961f4401a877f006e027a0ccc2a10dd61bc40cc40a58dd61bc4052819983320f541e783d71fe61572052c42b03c2085410880e5020206d41ea83d71a4a349c16182ef014a3f548ad41998dd61bc421581e107aa0f3c1eb8d251fe6156c7fe85af0baa0a7414b8d310abe34b46938d2105f634ac07586b700863e7a088c6eb0de210ac0f083790332065c0c8855b0aba140403891671ffa0f5c6ec8111013a343c2af86130fde34ac67b8d251a62010417d8659096a45b418883071a46349c10f80e9058640dc05144b58a02133c2698d2d096a34a23f7c17d0332065c0c886f10dd6156c2ae916706f207842158ffd07ae044404e8d0f0abe184c67a853d03c214040388dd906f210ac7fe8d030fde456468347efa2b2074408781610f3620647d78cfd1a160bec32c84eb0fdd340e28091591a0e133c2698d09096a340a67ac1e10a0201c46ec8d1919ea347c6898d0d008206dc6998f0f1a3534ce275865905f603ac26780a10eee3ef440087ef8972005415646138dd61bc40c8855d06f20784215855b1ffa140403891671bb2065c1eb8111013a343c2af819902fa00e407387ef1a66184c6c68d971bc2133c6ef80769bc300e47238dd1036e21c416290bc9bbf1dd4413876d0ef2039c01c80a1036a06dc1098dd50b9213942864d9781ce00e46e38e3d036e133c84f4d8d81ce00e437586f10aba0de47fe855f1b1a390c71e84e50d6e133c03b8fe50a1d363607383790de21bac1eb8ffd0aba458c8b0461386f2459c08887ef1a66078421586f10dd606442ad855d032e0f5c04e8d0f0836039c01c837903c210ac7fe850100e237642af8191032e05f41a283fb05da0c441838d8d1b9238b43098e389b1b05f46cb908f036a36346e88e3d086a38c26d0ce431baa10d471b4d979ba638fc71981b708693636073803902fa06d46c690430ef5363607380390a02028404f84d3058638ec25a8e3e9a671bac37881910aba0784215855b0a0201c46ec819707ae0274687855f02fa365c6998d8c9b2f06440f0842b0de21bac2ad83d71ffa388c2ae8197013a343c2af8e1f01ce00e486b84cf0eea45b44138307202e38723f7c11101ce00e40f086eb0de206442ae855b22ce0de4215819702fa365c3f784cf09be01dc3b687750ef2209c05081b50426172428647ef8fde039c01c81e108563ff428080711bb20f5c04e8d0f0abe39fc03b87730eea1f84413841b1cda0bec073830722a639d26cbc37902fa065c37886eb0322156c2ae916702221fbc0f0842b0a0201c46ec83d7013a343c2af8d8d03fa170a25ac49b096936467ed809e9b1b07847fe908f1cfa39bc740841b0cb20c441838e67207a39da699c3cf013a065c0e64d0f83c216bc8b483ed04251fbe29e803901ce043c0e8903502c112d62ea85208223078437586f1032215742ad850100e2459c6ec837908560f5c7fe8197033205f429e81110fde023c0e8810f02c21e6c7d787a91b22437417681a50aea34cc6878ddf1b1a3684076880f09d612d46fe8e15228e365c6f74da180e2078428090dd060e3c3c7014d8d82fa01c40f0850121ba0bb46ef830702c23cb43b887a3106e1e6c7bd8d8d1f6a3c3c6d08ecc9bbf03bc26f880e9b1b01c40f0850121ba0c1c18882ed02fa05843d188370f363dec7fe8d8d1b4300ec6d04d8d9d363acc07684eb101d343e69986eb0de206442ae837903c210ac2ad850100e2459c6ec87ef02220744087817d0a7a05843cd87a9034a15d40cb819907ae36440f0850100e2157c86e8307012a05f408781d102c23cb43b8835f06ba36346878f0f006e36b47428ec901de01d2699c37903c210ac37886eb0322156c2ae850100e2))) (q (q (ReplayFast.packedGroup 6 0x39263f383649c8f028483a81369c8b19fc2624e43802a001c8684463807e01dc23188050ed939063b5880b08f538fe86a80a09c7b1a2439a4e3b80ea1dac134885a9c730d1c8364e37887643223f2c7e506c938c63f591349b8b3e041914d1181b6035c038806d0b8a38c42e14cfb80de01b40358cfb1a2206146e24cfb80de01ac0c1818119f538ce40284609c6314cc2ae4e2d84e61e7c0b34e2b842a0fcc1074e298d9a149a485c90b0802262a712c4011eae388e20f8e218ffe225a6d2cda5114d387e1ab83a49c3b01bc036834f0741386e3b8881108f6002403b4e19866a0af270bc2f11ee51d463a8826c846b1bb437882349c2b0d5c709c3eb07bd381e10d8e0585fe09b2701c47d018609b2700c50d1bfb413c4114dfb809a03cc0444df98452124a6fbc503092537ce06780cd0d6537be22584c29bcb0bd40748faa9bc70fb439a4de18afa0692205c1db0602102a6efc1d1021e059a6eec06503b21e2a6eac5351ba711643794dd1831605da6e6c5830abd372617b82729b8f075c0b34dc1a1f21c9a6dfc5db079e3bf26dec4ff0cda11642624dbb971a16445aa4db987ce44da6d4ca91141a04c44de4da5917604c446f4da180da05dc01480e29b3b21ec42286029b370f9c39a4d998e361bca6cbc74b1e69365638a83b70e5136362f086029adb0eac8a04d678a66161c89185609acb07846ec4d638e36155a3a0c5e10e82196a6b0c68f0bc6196a6aec46908d600d26abc01d2021355620084209aa701640594d51886e353618b86ba9a973a4475186591d553526423886a9a8f178430287eb8fd6212a3d6c7ad00f1351604d80970b15350e2208f849a833bdc39d4d3d8d0a1cd269cc67b0cfa19fc3584d378d1a1cea496c5990b2624b269ac7031e0934c61a3813106cd238e04a8097039922ae38b8fbe8f4b22fc455813111c51c3e38787a49a5f1784302422f8e0608ba696cf51112508be1bf8725045e2212695c6f9222134a604d80971fb1349e01c80771fb6218a692c7130e51348e7bf815e846708c411986f29a431bcc11983e29a3f0244177878a9a3702bc1fc8f8c9a33139c22084831ff212ea68ac1050a49344e033821b0e9d343e22490a69a1b13ac22086150905342e0a984c89a13024c274885a9a0f0bf40ed8faa99ff086c11f4cfd828a0dda67bc18302c933ce382873a99e30404676c1e101c533a608089d983c6038a4ebc4210ff21fec3f3887d1dd92236446887893ab3c0c39143cf80da0f3a4dac5332209181e2f0860691133764071809707c520de26784cb1afd029605283cd06a2078410683f7052e0dd40de912907c51f4e5c5859116a512d6875865c888f1aec21ac7631101044687c8eee814b078410682150e261d0c39483ed086a044437886ef014a0d441eb835f1fe60a7432986430ab6157489185011ffa19f42498021029e073404e89a3088e33c4561444787ae0a8425a8d2f1a1a060467b4111886a1c4c0f082150e8608341f687290e3e172429e83e3012e06f40df81af035640ac20d80e106220c1c18a81110aba156437685350baa18d43d784c90542111c3e98d511a2a350c69c8d5719fe35546a98615030219644ea47d38a7a434c3e989c1111200ec41b8ecf1d6a196476548378ae220dc03b48899c02381c32c8df68fa7343c6e4914d1c09111e0f082150baa106c18a830706220bb407085c9041a06d444484470fa6434c4eb89b51d2a37cc6748da8936b26d482a821f0ed63ef47c482a71f5a0b0c6dc49d78e3e275c32c8ced1b7e00e44ec4ced8ae220dc03e4ce980762766161887093af26d46d28e93007211042738dbd08f526d638f89b51bf2275c75b49b58e3e26d475c8dfd13af34647da49b58c2a2764348864f13ad1f4e22387d31a1233b46748d4d1a6e35246a28615099e26d2676c065012619646798d611a82342c07480410586110410f81091fd51f4e6a38d631ace33b46ae8d3d1b761f4c8aa444799e2111c85c8d06888f33c4684844719fa196468544478302111a684cd130cb2347a678ce1319e205fc0c28e5b0cb23902678ccf10306371c32c8dd499e337ec32c8e16911327044448d1b007200ec672cd87030635ba444c889088e06046728d13008233c2444c8891a0a338c67e8d0b1a1233ec00484e101d20b0c30a8483208a203268dcd231a36060c6904d2382fe061469147af898619f2088c713042a1d0c394902b0f5e176c2a481109a4736546788e409a4335bc6788dc69a37361c6788dfa9a3315c441bc8370ee9343e0bf81851c9533c607482c3013e3f54155488999c633f467d80e9043e41c23d7c2150e261754250855b0a6a190c249444799e234fc6b68d4b1aca03a402082c30cb240e221ac1e122510f3e038855885cb040c07a8d84833f1384867848082231c4c37a86f30aba1154329888e814b14f421581e106f20fec37883450dd604441ea83cf06a20f5c1af83cd2056184c052819f1a1e083410a81b50ab615742808ffd0b5e17542af8297051a194c321841b09260bb40108439029e073404e82e5086a043c0cc9157088e1ebc0c18dfb1bea37b43e8821f0bcb0b04153443581da175421a8dd31b8e37546e18dd10d6e19647db4435811e042c21a8e13030a390472d8e290cb2222221ac03b01da018c03b8da11caa1dac21a874f043a3892172c07107f6) (ReplayFast.packedGroup 6 0x50425882a50c9247348e3885d0c0e284242ed0b9217a4354115809b21920fb40d789b501c2037c25e82290b1207341a082310dd2053c6e8819703f64722303c9dd13f6283411d90e310b2217442387d70c0e136c16651cd836a16648dd8a3b15062d3c2f090e3047621644238604a39716243718734a3930e8420d51c7828242e432490bd21aa458c4f290c907da06bc25e84f3039a11cc0a78195095e29e28e2c3e706ae10341ef51c38e3241128d8c1fd029d42e601780312171413e79c89fb0b2a282a79cc5970b322d320a0c14107d611d4258904f1e7246ec8df91bd07d647144fd8a170b2a282c8d886e50dee0f748e18a0ca38b0fac2cb8599169a2d648d886e50dee0f745a791c387f617847e3874710f6221442b87ff0cb6107c34683170da60b8c173851d2383015c7c6504f828212c415283eb08ea46ec82791bf942a16645ab51bd95c616644f751bb96a61664508504fa09e27ec2ca8a0b0e8e27cc28c85daa09f165c2cc8b4d16b246c437b8b4f209e438a8dcc33505c546de18b82e2a35f13cc2ed4f398e920ce48d782e305ce015c7c680cd01f23ce28dac697230946ce07c8f8ca3631d1c87e51af89e613fc36951ad8a7606c42c451ab89e613128d4c3572295458e22884fb098905061f581af0b1241c4371853b08ae0acc8b190fd098a1d1c06780df045202a40e681410429469e7b291a5a062225a8abc44b22ad468e55d8401172146861ab841907b9467e79b83dd03ce06ca8cec3471f953ce679c8fbea087410c2ac47118e2218d28cdc7170c692d0e1f88b42a3331b64330519781be106a5dec5a11779439e37e90e6a32b0ebc1cd519387e244b28c8c859108e3632088c4010221463e0188021029d463637a87430e69462e29a8034a3133f7c39251878e8e176a8c2c70908021cea8c1c74b0bb6142435c51818e2e155a730c5e30dfe39828bfd17522bb4574449517d8dda1b9c2ab439f873e45ee0f2811b036545e67e58726a09f1bf48278858a2ef215c43486b8a2eb1c1434a8738967f1a4434b8b3ea2e71a4434b8baaa2e3167c2d08b74a2df158c58d516d806a0d7c8b5c5370de545a634b87f29f2b0bcc7ca44758dea11d28b3c6df0e69459619b82eaa25b1bd48964ec98d223b228b1c3f121fd2d0e19882ea967b2cf45a151618d223bea3b4c7691f9139967328eeea2bf215444a873aa2bb21f47e3515b8d2a33ca8acc1dd01c53efe19c8fbea2af094c30751538dfa3c128a6d0eb0cbd45162b189b6a26f07741095133861e1aba700c0ef1c013e1e0e98f869e1b074c7864f9581d23e523adc4ed0eb539de3828e769c3703bc70d4de5811a3792898c0f12289341e0338d06833f03bc0cf50cd83b24332316c5030c5940f6080903c9e3f025478f4f518d063d42860c10121813a560858e949d27010c7494e9b80ce3a6a6f0c1d51bc141ce075907299e30c1c67850a181d6428243fc4eb10fd21de27388768b5b076c2d6487580d221d27dbc4df1f6d3e7e0f48f9e9d7307a475c511187ee44c26e8c1df1ba11fbe18987eea21710047ab510383de3ff2847c1e3211d42b607c90ac90c7039c431503f86a240fa86bc681221534963a18d249adb050c6b64ef383d23bca7a6c66f1e99435683690bd1f21434e02b8262a1a319043288492a193131c2628457220942f600f802121730af407084c4a14f18543a850a3835e162a84dc73320eb06bc838c5890de20f8a836c0cd019e0af401984c4a0b7141418780e2a0af08ec1665055a0aa233c34088d2a0ab1a24341897aa09f21f4391504586ae0e72821cd631f0540fe1f483dca07b10cc1095039a1d61c9281bc6f10741029621580a4a06b0d441f483dea03b10ec23f501181f202c2721c4ff061e19c435647519c861d426e4c21f1b911c2e02d81508e0f1c2c380870717e13fe64dc859313313fce59e8b410d1e2d1259ec6950d222cf2167c3e3059e3d12438c03910e13c7e03580f31e3d3fc610d82fd04d53fae0278113031a052a7eac5f700693b2637e8ec89f8311248374fbf8e921b4a7dbc43d099612da7dac41b07ce0f8a7d6c61f1bed3d2607f84ad011108ae1158f489f3f13f42c185c29f0b046c7e04e6b87f21d1c7354dad807636b2355c0211baa0d3c0a74223844609fa354c6a901c21aaa7a8c2b705c53cd62ef91350d2a44ca2b2c4d7008a138421d856520fe38cc406456589ae0114075856508c2440c2864eed8aca159c5cd475b811e01a429f81d50eb641fa767c05309560222766c20f1b2e08326cec6ff0bbe36743914e619cc21c8a702c6151c091ee63bd87b904813b2e2c484c89d931da439c4eb98b0606ca68fc2a70fa2347a714c0db019238a268dc5231a36445275bc1d90a8e058267fc2c704360bc47f18eb7083a1dec3dc87c119fe09ac1b0837907993ade163809e9d6b0c6c2114eb383961cd274dc091043e1d4a74bc1bf03653a5602081b7026d199633284c49d270b1c0514e8591021c9a740c3791e5539fe10d826a9cfb06fc7c64e778d2a185a73ac695080233ca739c21f1ee539c617b8fac9cdf241418d895a9cdb0de420d488d911a3f1a735c6870e6939a67dc8f529ccf06bc1ab83de9c3f1c6c70f4e6590f61f9c7a94e61905621e272fc6ed0dce157272ec2fd1fed396e3a48d9a9cab1bf439c4e178436385a725c441096d)) (q (ReplayFast.packedGroup 6 0xeb48fb471387da495a1dfc5a322150eb61d689b507da1bd429981af0e2634841af83570b7216ec8109275136a16e41f68533035e1c4c0c5d163098a1574010818b20910eb60d783ed075a0efc1f681af20da1bc45b381fb112d497e11d925ea4eb05d438991630ab9411e02d9046a2bf3ecc6974f55a2163d5486a49c98b3e16844e447d7a2be0f162f0865c877308ec16687d71a5d0eb60d783ed20da1ba4378853b16ce0f8c1d6801f04560f14824885d242244a41dc8dd1074134866908b6690bb06bc42e858aa0db06bc1f691050b1a484491d43ad835e0fb41f18f45227e41b47939211075a44a2939c3b90e511f5e3eb884a9a8f0d1c11d8d46a27f0fb489f8b66a4e317c45a7c595169d49be3f6837ea4db193c345525f868e38c292ed0b70931225e00f802f24b90efe1a883bf24bd17c644b91f724da17c4547526d912e49548fb85f187da0d440d78f4506ea050c79383e316ce40d4215906d242244a410a85f1019e1712836c58b219241b406f8214a4d71d8c3fe45bf8a0a16fa934c103042a037c292503f87f60a9481f5267878244421dec3bd2221499629a86f2a4c71a4490a52619ef6203292fcf4506dd225e1b08896a4bb053c8244b8d971a0c6c523525b80b2073292cc6912309495e0f0912987c644a41ef523186361aea89fc01f005e48c244bc64b112d1cfe434886710ae3bdc39c873f0daa44fa8eec86910ce215c77b865f227a477292ac5951505225e44b90fda4a22e6a44bd1f7112e43f42cd864924aa06bc8e2859516a62d645aa8ab3243e224c43e8f0903f626ca92ad1f70c922e5c5cc90fd173a166c929c691249f457472a4897912e4944927434188360d022f8c5330e3617c2928c59516ad493e44b8b9aa49b13f42624897a3ee43f42cd92430c8e225c2ca8b5314762d645718b550dfa1a4418d8e551126225443e87630e4a174435e4897835e225a884c4c50b19225e1f68b9d14922e5c575864717321a4418d8e551c4a225c55e87ff06ae442420f50fd835e43f42c5524b8b2a2d4a90cc6912431492644088530c31412682481cca48f1a4435c5245803e00cc23751498dee17ac8a45243961a165458f52418b36470a91fc31b0ec112d625a8722a47b2e742b489c6a463053c9184aa38dfe2a8a908c0d1242148ee27e85c48047025c011922aa2df2c7c8b78b28a4731b741ee5237812e00ac5b34ad78dfa1c0c37f8ad6a46b13f491052338bc61a3c32e523187da489c917c1e107bd48b62ca858f150948ae1ef83e101321b72914c1ab16cd1b761ae86dc95531c0c3808aa8a44f073407a8214a44b0c6c20f522386060af2910c44b0989487e3488e548be31bdc1ae85f10de533ce2f18697227e33ca8ebc71923ad4876711873aa43710341ab83a5208a0ec40bb52198636485290bc69110f621e442b8ef70cbe15dc72a5215888e3f1a909c6950d71484606e81ef06812a261528a88a41f164451f51dd8d22196c36a873aa3b710346dc871b23b543f642e90749c9336e420691dc979f08ec37e8fc70fd73c1443d86d91c911b5e36b87ea977b06f40d9456182ea15825b4cb6916bf16542c78b5e96d32f3c2c88b68943b1a1c87e4a01943a165c2ca8a00943b2da42cc8a1c96d7167c5de4b6396c616442c78b6a96c72f442ca8b628bef1c642fb86f29787168c2cf8bc2978308ac1ee427d8dda1ba413e463d86ae18f408a83e296cf0f8c1ef830d05792d962c7859516c909f613e863495130fec1f04a878b462f0250fc6ef07b9286e7818720940b1c5c37949fd93fa28142ca8a1e93fb16642cb8b6a93cf279c2ca859713f9279e5b385991435278e4f18a870b32279a4f1c5950b2e278a4f4ca890b3227a2906c69721723dd4679520b8dea0d5c38a86f2a4132aec2c78abc93f716444fd52079566164455d4fbf8d0e3efa902d2050b1e164c5055205970a165c50447618ec21c8a8fcd1f91721480e57491fd8b222b8a8c3c41b07b905060a0918723f948065c4859116a147fe5c8859116b12e1e5c38591169d47f60a091f69c73100471c49d593aa36328fdc59116ad47de8fb85910b1e2d328fcc58f173947de5a58595170947ce54691d58b222a0a8e8d0b91eea470a8c3c75f230d470e34b87050e7144061a388732201468613d91c2a1370af41ee463d86ae0f8c8d081b282830504343909b237647cc0a086872136474450b91d5142a12c43428a0d0d0e277411d863ca3ab1bf43428a0d0bc21a1c4ee823b1e0947468e8859923a947468f981410d0a47dc2cc91d323a22d628fbc68723eb166451d51f382821a1c84d91f1950616644f2509b90ba426a8f7c7f710f147b611d91eb8bbe1bfc78251e1868e1c34415463d8bc218f430291e1141d3d7e1fd8f5ea3d30cf421b51e79c4646128f2c7190741478e2998d62a3c3210c42690b8a3bf08ec8ced19d1ddd3f2e1a38fcb0e4940e681c90e2a3970fb40d791caa3bb08ac82251db84560ebc82251d98e2e122c2ab51d784f640128e9c599169d181e37f8722828319240a0860720ea474c4ee89e5141a08ec50b91bb239e193c50a51d38c920504303859916b22a0c51d90752376474c8eac64f16ad474e5a791d18476473e2f09152a39b178478251c980ae02ca8e3c23b21ab0d1c1b2507587da41d26e9c4571ba542f61f3912ca173178c34b865a8c0f) (q (ReplayFast.packedGroup 6 0xa8a5adc4cb1c01225e22484948ed3145c28e88888e7f178432d472589662d6a389cad70e410d060c5820306810ee60ac8e4e86830d041ab8351171e0ee47aa8725148d0ee639f884c86830d041dc88970fa50ee638981af0fa50d061dc8b8f0682225c69085e1171e2e343b491d4971b17843b48a8c8e4b2a348ef8aba86830d041f691ff0dfa1c9443d887910ae3bdc679864124011cfe2c88a830476467455943b9877236ec1dc8b8f1d920fb45c6873e9f9344f41e24b8d971a2a545278bcf17692e367e48b8d14a93f262f08b8d0ed22a6a39fcaf10e7e28b2690ca47109b164451d476984761da21dccec9171e0fb40d783df07c634841fd82a5013a3f247e583b914a2213454b4fcb952a213452743b9a2c22a6c1dc8a549f9329cc57883b914593b265c7834123fe480c3e98dbb171b3d6c440876310f6215c2f08ec90d221aec32d857717193d9679f836e9a6b100420f4d298d22111c7ad473f95d22bcc57b873f0dfa1a447ad8f030d760b0490b434187da48dc0d78f4507be0f8c1b7830d1a6a0ea41a04b8f9a522e3c2f88f5586a20d7c378818b07da06bc882858d0b62131401091b120913c2600d814f11c526d62d789b49a4334840c583ed16ce073400f91b095131c242008a889a532e3c6948e858406062a44bc3ed031606bc44b8b669a6b062c06f85b32192428a694c5f107da062c0d78b670e26225e0fe88968e270fb41ef8f4506de0ea43894b8f83160fb4936918c96cb16445a44b5f850a0e82580c33d0da52a263488a638636487239fc6910e7e15dc8ee49d7880246948c2485d9032208236bc0cf0b8d17c68fd8b8e8317062c2f88b93031649c21c6c56316f1062e0c58b9723ee1b5c93f818b071a0d5c42e823b157a178469a485d871a1bc40d7858d096244142cd927f03160fb4531885d1f8d1b5e0c5838d06a22a3a0c5d24b23ee06bc1c686f10b1a12c436b89b50b76166c0c5927f06ae0d7c37589d7151215a40fd8175135e271c2ae91d1215d2a260d786f10b1a12c41ab81fb15112b2e2ca8ab295130fb45448a551452267442e8f08951308ec8ce8ac90dfa217439249d7871a0d4492a485d90f621e442b8ef721c62a247b246d78dae0e34378906d24fe0d5c42e858f148d21762c78acb234e3f2a36bc38d06a21bc4836922c8317062c93f838d06ae1b5c5b2858f1ea91b5e0c5838d06a248b20c5c18b071917d636b86048a571c5c37983ad8bea3f521c6c52b172e47dc742838d24fe14ac69481fb1f910e368fb83ad24fe0e341b0852b07da06bc6948f4507be0f8c89f885d07f6105c152822b13ae45bc1da80870546194478949d7a39a298c580884d8476275a29ac5f700690e36295838d172d0ef60d783de871b14ac547927f16be14ac69083ed246e3a141c683bd1f920eec1b782370a690e36742927f16be14ac69083ed246e0e341b79111046e3f2429acd2f10863bdc4268cf30df225145ca85351e7d0e3693f8b5f0a560e342ba85e10dfa483c1d48aeb1f8e3c1443d8879110a482442b8ef70ffe1004885841f0aee0b04330438d8a560fb41c6836f1e8a06bc5c2438d9d0a1be493f852b07da0e340be814306ea3d140d7927c871b3f245c283ed035e14cc81c83df16ce0f8c1c682329f932ddc2b389ba9d0b2d7c93f91f70dfa0fb40d783df07c60fec152921096bf2e74295c58f0a551da674286048a571da42958d2924fe2d7c2b481fb13712d7e3b4852b23b649fc88486fd16be14ac7e48d291f96291a873c2f301e23dba7e5c23b1f9648227e4cd292459295e1d787e48a571da429591f68fcb1d248f4452ba4fe442437e8b5f07da06bc83691c507be0f8c295925514ae158c92b8ab916fa08ec2f087e494af0fec93b927914ae3f248738892a4f30a941fd81af239b47347ad52778dfa08ec2ca8f0316a5484639291cd90f621e442b8ef721c63d94258859b0b151da63b4927f16be4424694922d148e1bf411d91cd17151da688492110ed247da8d3c56316e91da693f83ed035e0f7c1fd91a724ae1bf43b48a44a4af158c52251a78dfa08ec92b85630b96469c573525793ae3c0c578521196be49527aaca470476495c9048ae90b963d5281cc3ed035e40e44da485d87da06bc1f1912924222172694c3ed035e34a45b350398b7644a2565c7010e062b2a79fc24504aa00d25afcb5f07da3cfc1dd8b899e8a06f41b84b5fa0722d7c81c927f22121bf41f692791ada163c57489b90ad21c9443d8879110a215c77b87ff19e610845c483fb0e3249da93cd2570ad2163c93c52578b1e48240888ae8a07349fc884928307da06bc7a2837502863c9c81c8af1138215a408883a9158540e61f681af1e8a0dd40a18f2707c60a9437e903924220ea48945039835e26d42c59257096240e2884c59516b134a60d78033136a14cc2dc9108831706bc1f686f10dd60d5c83691050b1a34a42dc85bb068203340c58214a5070d441f681af206a3d142158f268a6b14d42fa8a04a50314d48a5527f875a43f293ed267139d49ee40087769d0b21247425191a3220f1268fc2ef1a3d49e693389b8a4ef0ea45e051018e06440293ac4eb096d3c0e3908f031a5d495e2b491449a8316544d948679a82219a8f3c4010d22479a914c0c5106a16a25e0c357178241123f2c3470fc9388e18d8e229a430fb40179228875b) (ReplayFast.packedGroup 6 0xbcc7f1534b9f0201d272ac59f1ca91976348865c8d5f141435746a38be61a8a9a4c00901de01e43ba882709ca13548065347858e03a400487bf0ef2027c9a2c5991d254d0e08a81190b1142ae1d490aaa56f026418792b6939f1ba44e750a789de429a9a0c0e700f138867108d54a67f040c2ed4981836e27ca475c4350d7d23564c088d5047623aa3dcc043058e1ee474946af862a1aba99ec039013d277e2c889dea677043c0b0533989fa37ba99bc57503654cd616182ef06413e067c083209f83126c7e053338882139c23e5331807201da997c11f02f548862799220a65b07b40bc532b843a0b043e5532981220bbc1608f6ea64f086c1364ed19d420dec768532590121e02991c0fb03be0852943c11b250d4c8627d845109314c7e007931d802a3dca96fc68125bd4c6e27886a0a63301940338380a62f1ae47db873ea62b37ec15150258d0e40921bec79907020df4032852d0e9d4c4e1e387e4a62307ac0bc51af8b6246bc2c347eb87ce16242c684fd0896104491545f58fd61b542fa47eb8fd61c8a6e2c0ed1b8a01e2987c20307994c3626f850ea6170fa41ba47398dfe1a5c39c53098dda16242c6845924990df61be838103ae0582983c4fd09854c164ce856914914c0e7ea8a52a2971be48a5483b8b5206843d4883a9aa31a5489a8fb3108a0fec4348d50a6031a444ea873f09961ae297fc695226a352435d50e789c6076c87352fd8d2a180c4218ef70fee456c30c92fb87f609941ce52f990a62252942c3ef25094bde29b855c9f67456c7d99134a5830e9c7ae5285874e42aa42ac0f109c63dba424c5e1109221549608604a2ef45dc32d4fed80be4a127abcaaf16562b7c53c87091fd934b63848d2d1ead4bd680984f50aad4bce15c82af03153e660ee809702063e62806c0f120193fa60318fe88fc703c4191850f104e1f8a978c1d90a824a0a977c4ed20fd4bb6270854320fd4bae04c830b01c54ba6273844108f5427e269909ea5cf046c75c52e589e640447c6802100ae3d4426252e383a20582213c42f084e1cd2832c1d920c944ce3389132a5c303e42798f8d0042130a96fc5ed0ced4b760768078a5b70afc04f52d98ee201da96bc5f321e54b560d789098de20f7a134c2690c3123de484840111ed4b4e0d792d187da0f7a7d0c4ef04363e82967c67109894b362cb88baa597195c35652c9928a16544934435886a1c8a963c06f00da1bbc37383a0a58b13b468352c39b2601e2960c3c5046e0a9417150f187d643c295fd0f3056e287a879c68321e51f1610d87c51fe13cd63828f349c37138470d513185ea44c2351c67f0d45050e1fb81429e3f07bc78f4f5187d63d42749c0e91d252f1e1f48bc69ba3044c6e852738e2a1d0c9394cff81ce33fa71dc0671c75416617b90589f4318547d08e04a57b00fc03b43378f861dc403b800704d90ca619b832901c54aee0278088a25f0fd489752b980ba11ba95bc1031f894ad615783e0a1f343e439152b3861233a2958c087255f05c40cd52ad9c1635640bf8e4ea2cb029c8b24fe79d823a246d98fe71d4d4aae04b809b0b194aa60b983a0a54f151c76d52a5a41245aa951c097013603448108d44a54305a41d051718dd21bac092402387da025c04c80d101a6421c011462f8c5e1bca728c37b1ca12f4602e814e97872f0c8b88bd0a53f00d40d5922aa4cb0d5c5c24bc58e364992383c7071789452e1a7914aa53b15a45a6529b8b5e054a94cc3ed22291a8e3518676a52f025c04c83e2a21344245ce528581364a1294ac1ef07bd4a4e1fb81ab027e0732948d2091b313f667ec858b251f13dc2e250718b2a2b8a0d6c1ad20e136662998d98a51b0c0c1848676a5170fec3f952899d1236cc1638ec0a50f07940bb5073808a41ca5e3c35106e12efe0f2811b02e91c965df8725178d4a162258034a50704240b0527f86720baa937cb2b15ae3f1c5578879068e49ba93ec457098549e61d0839d03d605da36bc0cb0dad49de91d858c8d670c5435952718e12444a936c34f1b313f767ee839aa4af14ec0d69257249a163292bc5870b1213140d682289fdb43547f69112835306a42c452378e324824379522d8742485e08f86f2a2d71c6c8b55211827e00d2907c35306aa00d2904c35906b600d28f4c4f70a412c7e4d78569163d45c62d08bbe939745c44e55111a2222bd28efc71b0a6e0d6c3794b858e363da20a1c14306ed27466b1871b139f1bc41ce49cb96ee168c5c249c99392273c2d189ca939b27442ce89cca3ab045c08c86f2a2af078c2e24f0d843e3c32838c53b0b112f1637f8bc495471c8c7e38aa29a230fe42f68683056e19dc6889157035e41c41f0831503de421a688c5ed0d060adc33b867b09fe026c37b82e723aa1bac8ed8d1122af0adc2f686830cf619dc27f91570985104620784109a230b9c1fc81af20e20f846889082a3bb069c1f051db8d06365a8eac09b07f23cdc1ee81a7035e103c071802709850b9e1fc80a7066e0b9a5c4c3ed17120dba8e8c5911365473600c802700d601c48d8c473095d3f267e4912aa33b0c7c68f513f8ace270a888cae70ace2692864c9b90ace2dd2857c69120db10043f94f0980523c227eaca450ace26727e5cb7d0ace270253dca7b0b2229da7aac1af0b193b2616388709b2b07cc0de9128971f1d0c6ca4b8d8622))))) (q (q (q (ReplayFast.packedGroup 6 0x13f407a9125125a12ba5e4c0eb25d2133c71f4b018e623e7c0e6400f90162c04974847b19a6335c65d8c55001e03bc18081d31fd12c060318ccb1992334465c8c5301de0c040e990de925b1dac40592e9024e084c65687df8dee1cc42258def08e6160c92d45d18fbe00ec3ef81270b6a122c958832d02fa1bdc37c807b0eda1dc47bd87b7105a15bc56b872310f6221442287ff0ba22a4c54b8a7302722a4489a8eb5002208fa2e8c087024e16d445f85510336122c958817d0fbe01ec3b8882d0ade2b5c24d8723110a1ffc43c87ed10f61f9c3b68f7b0ed61e64496935d0ba204240b18b5b1601174625085d118852d6e0eb928296030d1c37b87310e5e0dfc0848137036a1084109903d06ca2bb407a823704760bac51647df810e049c2da88bf0aa2066c958832d02fa2ff4250828d052e0a740848c131806300460380f10fbe3cb441690c525c6058c2b78c0b17fe34b41ec932b18091f7e078821b05e21bdc37c87c30fbe09ac1bd8c0b2206306435b8ba3152e08ec191492d8dea1bdc55e8b9b172a2e4c575856d1a5a3674417882d07fe01243cc8771250601ec5fe48bf8b6a021c0be86df0dc6155c2ad8191181232cc250803b00f632bc3b885cf105a15b22e5c49d195116d624d832d0dea27345bb8b810c8a2dec30388791dee2e0c2e591748937021c0be86f70df217240fe849b01c216d42ea88bf095e19142b6882f106620b43cc88230ee224b424c8b7b18b22de45458a07127a24e421c86ff0bbe04d4096875704723c12496c087095e05f409392b10aa2066c14e892d1882310c5fe893f81de4af2496d28303ae02dc060807d1826302c603851122061adc60c48bf893a117437b8645117e2dec62c8d9d16f122fe45f882d010e16d42ea817d0dbe1b8c2ae8191195632bc70d8c08917f17240be856c8b6b1cac2ed81fd0b92021c0be86f70dbe1bd437c86e30ada20bc416880b0ee21284322855716f62e045bc8a8b140e04d403d8d9d181e4bbc60b449b8b6e07dc395849b0b6a176c250893e8b6b07dc0fe8207010e1b8c2ea84af0a02038c955892d117d126e0fe81f7040e0cb424d893f21b216d249fc5b70dbe1cac37185db0aae24fc77e45b5840e07dc2db85c9010e1cac37185d50c8a145c07184dd0b6a46bc27e850516f647fc5bf8695183230bc66b8cdb0076274e2678e009113177c97e45b7979224ea28bc02d13a5126e3958071093611242ed850113a6038a196cb01041219441968bc911122c049b586e50e621cac397929707be0f7428b85b70b6a038c7cb8b5a8a2f1cc437292970dbe1cac37c86e30ab6176c0b7816b03fa4db40d982b90282161a196c889160207dc58086e50e620f7c8b481fd18b20f7494b936b0e560cb42ed85171706038c7e382b910f621e4592864110ae3bdc6798b7a865b1b84395872f0dc60cb407190e5235e13f428281b30cea1b4c0178e18865b1cac397832d16b70c3c2ea86d293031b7c372827720092226580936b1eae0ed44449169076a2c040fb85c926d605f436f86e50e621cac39786e3252e105c3b480e30bb613748d784fd0a0214140fe864126261b4c5bd833505120a7c05883a122f630ac4c08615180631e463f8c7d00762d6a444c1f70dbe1b9439886e31792441c7b485b5062222227abcb0103ee3bc47ab91699792245a7abcb0126d6049c395872f1eae45a484185d50da60a7414f819aa2d33d5c93783fb16024dac37086df0e561cbc371855b0bb6145c0718dd9062a19dc592864116f645a45954f5796021b9439881fd1eae450c89453138dee11b2937cb0103fa07dc62c8f578dc21b7c37287310e561cbc37c86e3083644a41ec832d062a19dc36985d50ab605046b4917a98b31bd45c04b01a6d61b7c37a86e30ca245bc5e48ef11602156c2ae850126c631640714d2d8e0643e23bfc6e10e5e19d46448cad0efe32d262cc73118b20f1c20787e498b30cb436f86e50e561cbc83486d30d1a0c4c18a900526ce2aba580c6410dea45bc36f872b0e5e1be4371815502e234b49378b010aae13d428186d3066a0cf49b48f5696031cac397859b0a0a13dc5808c58a4df1bd48b78171155e1be453c81550e622cac93783fb08024c4c56f4d2d8dea45bc0b78ef117924dac372873101c634b4187831507b934b69b586f522de3bc40b78bc901c60cb4395872f26dd31666968aae930330bc4c08c589857303c6298c2b01ce042c0db8790a6df14843694d2d95be1be453c83471a5a2caa9b6d36317921b7c37192f501c54dae1038651040a0cfc04181270e561bd4397916f255e2abc08186d30d1a4d9a9b4c6f90dea29e437b8a5304762e929b3cadf13ae2caa957c3b5255d410637b9040a6cb11b460653638dbe1b8c0f181df0ab536fe2da8dbea6c31bd437c88e3953227140988a148f4b049c39886f911c61e929afc59516a14ac61da92b0a6bb1b7c371816f03c6156a696c4011a593bc63728731252d2f2636f86e300da01c42ae49d38dee006c23949cd8dea3bc45e449c9939227344e9535b8e320e928afd15f22554d6634185f30ced12d62f1868f09690f261e490e8a36f0a948db535788ae15fc2645355847617d29a9c2b31e6d4d460768074a54b4a9401a52b38a0a4aca865c50509fa432a94ac1e9252949f6299927ca69f1bdc759868921854d3601c8fe89fc7) (ReplayFast.packedGroup 6 0x21e477b86f706fa2e8c55f8e7504062bb21becfc7026604ac2ef812912b225741be4443826604ac37b86f512c62e945db856b175a2b1c4af882f08861d3c11c82671e69110e2ef87050d2a1d7430188430fee47842218616825f194437a8645026604ac37b86df0dca04bc4b18ba5176e15ac5d6895f0d2a20c441987050bbe1cf43a9875d1112180c1d7884310962bd477b87f70ffe3d2c21091750c2e4b1430c475d8bbe1c1421d843f1cee213c422887306c644d239ec6f50dee2e941a488be825f191432886f70dbe1cac3718fc710f23bdc0978b9f174645d42cd85570942176a097c00f0f4a19443228133025601fc37087310e5e2f3c0978953149a253c1be85e1175217d411b82b70cee0b8c33d84ff1e21126e15b8db886fb3f1c43d884510f21bf43018f0506c608e4415819f887e1d3c00b88030a621644230412f9f8e220442986fd0dc21cbc2ef812914a204bc23b84890c2e1a348b98bb10cee0ac487b412f9f8e21e477b86e10dbe1b8c2ab859b249e470c34690f3176104a643c8ef71102214c36f86e31cee45d423b859b0aad01fe00786f70dbe1be43718da900fe067c24d8181030a4d84094813113e619143288a0f142e284c2ef86070d2a220492788530b3639dc23b855682534d841bc86f91b4a1bdc6d487a511c2279446e8a79025e04a4322837d15260ebc54d8aa30dfe177c539887b1102221442288530ffe10843288a970d2a44d473b8d9d0c3210ec3e2449b801e1be44d0800f1332126c2cb89ba8937003c03f849b0c8a190436f872b0dc61cf42ab85db267e1d7239ec5af1ff118067a88fd08937003c4cc88a9114a4d8409681350df21bdc6d489bf0dfe177c391887b108a44d46ce8363047221cc2c98471887e14c400b432d8e5636fc071419f801e01fc37c8da50f4a0cb40cf89a10302061453c837d05421bd437c83cd0dca1cc45fe8bbf08560f7a1bec6df0e621cac37c86e3187e3024147829f0c8a129479080fb18ee10dc1be8a92865b4d8437c8da50f4a1b7c398872b0dc626640c08569030a27cc505832d187e3024147829f0c8a129479080fb18ee10dc507837d9956155c841861519690cb637287310dea1be41e682a117fa2efc10580a507bd067e0078131010716644d9407f8df226dc50381311515003e093807f078e020c043819b040a067c778800f065a1cc43958645051210dc188837d04fd0cb6778800f00fe0f1c0938083010e066c398872b072e0a2421b400f810601fc1e38087033e1914104832d0dbe1cc439586e3001e0cac21b82a307f6104c11b84710aae166c37b86f509362e945db8bad1f662eea24dc49b0dee22345d3449b95ae126c8f58bae8937457439e44718dee1cc439589cd16f62de46a88b82801f020c03f83c7010e049c0cd819f040a082437b800f054611c4257805f0936172e2258472893701fc1e38083010e049c10285b70336077c07186df0dc6126c863858d2286046c90d449b80fe07ec104920488e316dc0ef80e30dc64db480984f316ee31642c3858f234d003e03f83c7024e020c043820503f616dc0cd81df01c6067c10486df0dca1b8c216839d001e405427985872409003e093819b02fa12bc2db81df01c6137437b86df0dc6355c0bd8557256616e427e81b3181200ec03d800f0ed50df60ef86f7003e00bc019817b26da46c20cfc083094201fc1e38127010e08240cd81df02fa172c6048caf009201ec3b8882d0ada173c65985510a021712041c07f078e0cb437b86e10e621cac37a872f033e01c41be8083041245bc32a861f053e123c21b81f51bb219dc8b1877e86fb0f1c093819b03be08241028ef10dea45bc03886f70e621cac32a848f01c60cac2088436833f01fc1e3832d0dee1b7c37a86e319561954308837d125a3024104819f22de32bc78b855686fb1b7c37a86e30412063c2ae916e80ff0df424d807f0c02410437b847108960a8421c832d0dea195414c828f053e18446308c77192a32ac656821b05e2139c1368fa709051d7624785228c030df430082a1195118061be849b065a05f437b86e50dea1be458d8b2914f22c842fa82390c020d8c1508655051e0a7c3088c77170a325455782f10e0609b439187bf0f8621ec41688730ada163c086843f0eb90df60be8bff065a126c4968c2b262601ec3b58f8910160ed437b87310dea1cbc37c8655051a0a5c14e8611185e314c5948a79164224545578703068e1c8c2fa935510f621e411c86011466215c3f682e3054a3d4459283c510e6381c086837c98a718446618c7918ca187c99382ff05e23292621c21b18830bc41364c2fa03a120423f8c79018600541364c2b893630ac37b846d195130ae0938bff065a126c496817d0dee1bd437c8b1b165229e456f8b2100f64abc3b58655155e17d44058f890c2234b411c901d07fa32ac136862518ed2ffe24d8b0117fe3024600832d0dee1bd432a861102fa0a3414e8c03180e0bc410d826d0f861f1c416881518561bdc37a86550c3e30646038b270ada1adc2e4851f182530ae606901d181d2ffe24d931296030a5c604492d8dee00ec0249364917f08e471845d188c216542b645b58b92149224dc087065a05f409386df0dc6126c2da935d117e17442ae81911956302401d807b0ed61db44058f7b25d232b44968c271d2a314458092e6925b)) (q (ReplayFast.packedGroup 6 0x13941808faaa64f4c3c2848d831a86137c2864fc586123f12989cf771b914c3e07792baa61b343c6bf52af80ee002423e429b8536338a7c5c37b1fe1397695d8e5d03c235f272ece5d03be35ba72ed2af1ed235d41bd8f8b0f423ddc7b48d7506f6073c72e8ff101da35cc1498d789eff3dfc03e52fd99ca338a971c0ed25753e2e0ef81dd1ade3e2c6b85007a00e35f2962d01d1afd4aee7188ce2a56320d440852af83be3392951c28b19c50a1e1438d7aa4df15046c3525d8a061262928c1eb02f548e6080901a9e77137c21e84b89c5b0a246bc428b851635ea3d7cd7900230a746bd400b83ae01941bd800b1f563eec3e0801104e5002e005800d1c591a7635b80f105da0c441868d751aee3fdc6b98e711e764202293c2ed060a0c1c6ba8d7d043e0dec139879f1bbd12366c580e1019a139427784f11b0a36046c4848d09161a742f986a30f5e16bc293469d89162cac34e8b24a42f047490b4f7d9efa01e290dcc1b09be13842718d831b0236242a49320a3c305d46b745e585de179286fc53d0a8e437a872d0e519c546c61888c1b005e04848d886f322d61c5c13f51b1805e0c44314900704fd469e2a88d88a2d307bc33882dea2bb35ec1418d72852b0a546b9515180a611ba892c81110263cb47bb8161002209b288ec1911af5444e27084df09ca36046c18d8b0c3e4c82883c4a120dd43a681791509f3b07b40bb4da184360bc4078850509fe36246c1809309c201a46d088131f523ddc7d5826b03b207541bc8d6f1f3a35c2872cd7901e200f403c876b10163e8c6c5850509fe36246c1904125d1437e0bd8d6e9b43110427392e908fa36846c58615051e35d26d0c53d21be3de46b781df1b413de62a18d869b4303ec0c78177250e05e46d0801d1ae20de41848315061e0c4c7a48d791afa35dc6ba8d8501e2087c7bc50df8a0a41046c450c781de01e214dc29b1af542061608322a0ef0e3c6bd50418a7e361a81ed25d1b01405615b814109fa4d5a803c3891af53dce033878d1ee6207400a84ba9ce702447394ff99aee0f646b84ff79faa3f427f0c61509de3ea43e0847d1faf00547024fd581e23db617f90a687ab0bc40338f730f163db410c821f107a0afc6bb869f07a20f6432b83d516cd3f466718295852a35ea7c2cf851af51eb6001800d0f593ee66b78ce51fed3e9e7a58d7a9f4735e417a80f1214e35d47d182831af53e8e6bc86b709c203c46b9803d00f21dd4413900d0b2a14427b4c28d1af53d5e18a8c550d653d2e0e7902b0322046c0bc8d7103a635f42158e959a06029271fce051b0138c61508d7a9c4f185421d84ef090516ae29e855121a2362429384f10e6e076c2d54e219bbe3f840cc4e1b893a3eb258fcb1f165138661b78f5d00b6052a708c569172515262a4854f045931661f58c589bfb4c145294dbf8aaa1bca6cec16f033535464ce89dd026228926a1cd431c22134c6c24d4389ae132c6c14d4181de37f466b4d3980be11ca693c0e71a4d172e02c86f70b95336e02e815099af132c9864cd381de389a665c00f17f532ee7eb850e98b33cdc0f383dc98ab1bbc3378fb498a708dc7a847118be61c422e1c5c314a2038a617c0ff257530ae2cc8b5097ff026c04c809707ca2f26378858c973703c49954aa39c42442a54cc095013240ea528c0d5254529361f392969437420433c49e589ce350a4e6c0d501a6026c04c8d3892bf0fc487449598132025c1f583e0929f0f9c1f0492d8132025c1f4911c91bb21d48038de0917f093c0a144758d0e11d2454ca1b1b1922961f582d1060e0f8c0f380e291130fac44482b32471222601a81b12455213e2f68031056e0d7c87990771e6e13fc0d884c29097026404d907690670adc1f58f5105d203dc7c6436787ea093c171434b869604b41b34831862a19da417c4ff20c51fde37a8bb68f8b44d430c823704ca0a8a3e1c4ff0b0d1dfe7bf81628ebb06d45e4473d8856440a2dbc0ef01da327a110c21b04420d922b5c21b04dd117e3818fb921a9110e36c836486c7202c41742b1835e4712097c07b02534024974407f81f213cc291400f8dee1bd437c800f15162a645488a790ca2191454d8a9702522a4a007c07f001e350403f85690dea494403fc5b700fe003c37a8b9b13762c7c3228b95026604ac303887b0dee2e4c5a685df0dea2e6c37f8943128e3674782845f06c608e43ab88730b2220a203fc00f025e26bc03f800f024e1b943988181030a04ac09984431bf630245fe82b1037e0e2c1ef44438e621bd437c8203039a15ac1bc84428ad71cc40e6856b05422ff45fc828d052e0a747c2808d180630046038c0b00ce1f149a38ff08ad730fc6048c27053e0a641478c9518c23e8c63b4443879a2efc61f42b18dea1be49878c08825f003c37b86f50ca204bc4db89bd138a270c32289bf138e04a62ef81291f8d04be328812f16fe0ac43228b7a8563003c37a8b810dee2de49aa8fd50c0e22143ff82b1062e0cc4211911085631bdc5bc86f5170247ac11b86ff001e4d547ea87310e5e0b8c15284b5056e3f2a097c00f0f4a194403f86f70dea19140978bb9174e2ebc1be8bbb23d64d5411b82b114a90df69b1820106590ac637f87310e5e0c9c17182a5056212d45da412f8c8a0604328807f025e110c37e8fc710f21fb41be8ac12226080c577437d9f8e) (ReplayFast.packedGroup 6 0x3146c442df8c3a362c27584b10052009472e85ad01c603941458d75023635c408f80bb020e1a8416f8d888cdb18746c5828b1aea18543e7461d9cba064c6be828b1aea046c08f811d0176306c3f786570c3a1bcc3378c551aee0de410f8f710f7e3ebc156461d8b5a207435886b51836397408d811d023e064c6be87ef0cda360c014802501c603946b880bb020e0e6430e841b083a0cbc6bc83250fb61ea46f08d890aa602f240ecc1b1cba046c08e811f032635f43f7866d1b06184431387cf1b0119b633686710c3a1bca3f7c5ad032635f408f811d0062306c35986110c4e36043e784c51b051f3e01480251cba16b407180e5051635d405d84e71c621d4467146a180ce023c062c1d5018a3e3c6f0461d87323ed22d6c5ad1c62338c07687ae8b5b064c6be85ad1af60e2c7a545ad89ba0a2c6ba8067023635c404780bb018a1e2c7d58f8f1eee3ea42d68d8b0c3a13ec6c086151fae137423e461d823635c404780bb09ba0a2c6ba8067018a3e3c2d68d8b1f563ea40838d831bc236242808d810c2a110423e45ad820e1a820c9c11b1ae2041c0c985ad1f1e1874350c50509fe0cfc6c4461d8b5a3e3c0c98495023635c40e983fb051635d4047811f023a02ec0178e5d18361a8430886271b021fbc6bb861d0f9e195c3388d891b0613b42be8f728fdf074c05d81070062087c7398e71034a139c3df85751b063ebc264865705591f3e30e866f0ce21bcc2c6881c8d4300a40128e5d01c616b47c78193092a046c6b881d3051635d408f811d020e00c435087ef107a360c3e790911e4520f608d8d7103a616b47c781070af6069240ec5530b8d1fbe0c98495023635c41458d750062047408f8029004a397407186a10b5a3e3c0838d89067e35c476587cf80ce195c3388f0d1aed1a8660d86a11b1213b42748d811b0649746858dbe8d43397460d86a11b0213846c287cf09ce360a3e7c6b10a3a36f437985530b891a862a8925c8b5b064c24a811b1ae2074c1458d7500ce023c08f811d017600940148e5d1836031426e80e30b5a362435084e109be36046c185510c4e4c82350c193023635c40e9808f01760a2c6ba8067092a031401480251cba1374317c2e501c516b627182e4892b00940148e5d01ca4c3c07184f91b09064e08d8d71051635d401280291cba362c0c980e5261e038c6c284f509ee13cc6c08d891b0615f48208d0d256216b20c9cd8b023635c40e9828b1aea019c04780bb0c5e18cc0628fab106a3ea40c9853d092a360430a862ba63a120a24ac53d023635c42a88d890b5a15d42be855f1b05064e08d8d71011e02ec0e9828b1aea019c319878d103a1e2c41e80310326362431586151b024c8424a91071b0612746c2857d1f6e35fa315c73701764c6c32b862a832718cc01890a91b0235ec1458d750c2a019c08d8d71011e02ec0e98fab0ede3ea4350932d02fa064c9578ce28d430a2c6ba8615023635c404780bb03a63a02319c11d023613c427784eb1b1236046c18f43264118be6c5828b1aea019c08d8031004a00a472e86110c5e1c5c315863309ba13c427284ef1b1236146c085c51dfa41ba319c6570c22362c6b881d307f6023c05d8031003a00943c580c5107a3e3c35087371b1218cc8658733245518ce0e981071cba42442e3462b823635c40e983fb051635d4033811d017600bc315462f8c22362c08d8d7103a60fec1458d7500ce047c08e80bb005e306c37985f30c5718746bb821f0c560ab432c8d831ce600c426e84c48c57023c05d81070f9e3ebc7c78785034a13bc27585751b023d046c1461d9c260af2145d077023e04740178c1b04fe0a2c6c083d18c5618cc379428b9836047c08e802f04fe0a6c6c5811b1ae202ec30e828b19c618bc1e881d51b1213dc6c287b185123e8a317c0ed1c590f4660d829b0516338c6c584ef00d2023c1e886288c3b4a8c01480251cba038c0728c1b023e0474017827f0536362c2778069023635c404780bb07a21874314cf6b007a457230ec029004a397407181d51b120b946748fa287a3306c72e817d02f21c5c30e86f281770bb41e88d8b005e02ec314862104fd18a605d82871af20bcc80344bb806200bc3f786310cda0d6c25d43d187a202ea25dd16b24b90f4617a8e2c867f37846c142cf867e1ab214dc6290c5d02f68b4853b0b8d02ee6ba82fd1afa0bc46bc80290176009467840bb9aea0bfc6c584ff1b06140c6c084410a0a362401282f71aee0bc46bc82fd1afa030c05e80bb020e00c400e80290dba0f641e88d710afa37843d587b1103a12ec32b82cf1ae6086c3aa803d0535342e27f866d1a153a560be8e5d19ca35ec1c5842b1d2a05e291bc1db1e960e2c6be448b8b9e138c41f855f093a15d46bf848b0b513e168918ce30b9e138c987849d1afe4af4245876b107216a42ba855e891701c42e7930f03b207540ed8d6f1ae235f404b811b1f0a4af43ba8827264e13ec6788d790bee122c91b4f8582fa3e1291bc4fb007e173c2718cd30d6a1adc8318d8a8bef397488e817686b3018c03885cf09c64c3c72e8c1b1f56216c3b7881f257a4c9c0be8ce50136114427d855f0aea48a429e849906b205e430d801d0a7648da1acc0630b9e4c3c72e8fab24521dbc2a092bd1ade05f40bb427d86b209f42fb534789ca13bc2758d851b02360c04d886e8603))) (q (q (ReplayFast.packedGroup 6 0x35bc0e880031b0202ec30a84ef0522149c6bc92e30c3a0dec1398d7c8a4f0a440018d811ed235d430a80c51ade0c0c6bb8f790a4d0a460018d811ed235d430a80c51ade041c01280291cba0a44072930f01c6361427b84f31b1223746c14291800636042778f691aea18540628d6f03a2023c03280bb0f161e347bb88150c3a0a446bc85ad1c0a338c00a8007090605647b54291818a35bc7b48d751af6000c6c084ef03a202ec04780650f163ddc30a82911c0e35ca30ec0031b0213bc0628d6f03a202ec0478f691aea18547954163800636040628d6f020e00940148e5d01ca4c3c0718d8509ee13cc6c490cd1b05057e3108d8a8173000c6c080c51ade023c0e8810701763de47dd40038006058c7188ce3000618440af80c51ade0dec05c8d7d016e07440ab8d7107b235dc7388f89059f1dac03e40b9818a35bc0af837b1afa02ec0018611017209cc1bc8e5d1af60b3c6bc842908350b3e00180bb25c602e43088e3119c639cc6bb80c51ade057c1bd8d7d07b235c4047878284e70c1c1868d791aee4b8c73940b9a57603146728273017201f2139c0c1018a35bc083876b0f32058429e827322263612139c03109ba041c06080c51ade1dac3cc81610a7a12842484105818a35bc01280291cba42140828d7d1ff60dec6ba4003806209cc2498633006209cc24980c51ade00940148509261e000c6c482cf19c6339430e80c103ae07446be8d7119e235e424e8d7f257a1dd441386a10a1e37346a146a18d6a1adc83c8d8a8c4f00fc6a08dcd1b0518760188273093203141678ce319ca4c3c29e8d6f020e3dfc0b042cf806209cc30e4003a61e00c41398493018a35bc0ec84e3000612946714003806209cc24c853d018a35bc05d8107059e05844078f2d00064b62167c0c519c90a561ec8d7684e703146b780bb020e137428084fb09ea36246c18d8503b2024c987827307ca203a139c0c51ade14049378d8882bf03146b780bb020e057c26e850109f613d46c48d831b0a0764049930f24de3eea0afd2bb02be189c6bc41638c4a35d20afc1631b0a00c40af8493092200940148e5d052a04144378fc51f2e12320b1c03102be124c3088491018a02ec9878e3119c6189c0b18ce51af21e8479682cf1eee1dc46ba8077000e09ca313c03102be124406281631e5a33943b8866c82bf03140af8f2d0ee238c467186271aea0b3c6bc8ce50cdb4b8c03e42cf8052397460d8295060a3fec4379347059e3612313ce3119c6057c79687710f423ddc05d84bb0c4e35e405c82948c4f02ec1e8c3d100f112ee96e83d1800e09aa0afc0c51ade12ec6be815f016e03040ec81d11b1235c471881210246338c1e88d7502c6189c319c4a11b09058e0628d6f020e14f467281628c4f0a546bc80bb0062397460d84990c22189c1388d8b0f8e1adc41385110b9217121e8c0b706220f420afc0c51ade041c0af44bb818a35bc08381d702bf057c1f2ce3125f90a560628d6f00ca02ec083803107ca0c1418383031aea35f46bb81d701220a547d5930f1b0a128424884930a7a18446e3879f1b910f9601280291cba0f5608080e287a300a40128e5d01c603146b781070062306c0ec81d11b1235c471885810242338c1e884990a7a33943bf807c859f137c6c58d830c6212ec16742958f3a1f040b390531b910a2e13f849906f214f46ef42798f561f0410f819386f609aa062c0c50326362c1878315023604741f24193818a09e46bc8303060a35dc6ba828b0f7e064c3088e7083270a2c3df80c504f235e41828d75060635dc10f8e3f018a09e46bc83051aea019c0c9811b1ae2023c05d828b0c661e149878d8501c200c425084928517046c6b880c504f235e41818d77060a35d410f819301c202ec08380311f5e1ea415681a50cae19642ba84c91b0509e61ea8d81051635d47188ce300c6046c6b880c5062235f41858d7725c6038406681070062397413c863309323e1c0b581b5052a107410643d5851635d47188ce300c6046c6b880c5062235f41858d7725c603340838e5d09de3e1c0da8295083a425c6bd4295a5c64cac8ae428ba5c6064c06280e1023635c404780310516362427883d519c616b46c082950c2218762528492852b4b8c14a45ada5c6185414ace1705290f560c98067023635c404780bb1f563ea43c58f771cba0f546c086151c0a3cac00a800706f2120c7b5853d02fa05e21eac193023635c404780bb018a03841acc7831fd2184401f930c851700c414584e509de36141ac8d8085174b8c95d819300ce046c6b8808f01763eac06280e100620a2c7f08d808517154424c86110f05064e06280e1019a046c6b8811f023a02ec0188025005202dc0ea81d31b1235f48418e310622362c6718d750326429c6c041939836064a062c11b1ae2047c08e8031183616b43368d81018a07546c481938aa23ca424c40c58052009472e85ad01c60b9430e8d8b247235e435b84e501ca064c6be828b1aea046c6b8808f018a0f521acc551220d03163368d81018a360c2d6811b1ae2023c08e80bb0062184499084931e86343c25084a51b0e36246bf8d8506b2338a336c61d1b1600a40128e5d0b5a038c1458d750176039416fce31214e338a062c61d1b1613ac01480251cba16b407180e5051635d4033811b1ae2023c08e80bb020e19b46c082df1e86) (ReplayFast.packedGroup 6 0x3394336876b0ede1e6413c828b1ae2025c0b280e284f34c3c188830b062635f46bb8d8b03ae02441804105889235fc01f84511b06140498780791a821adc6c583130209059613c80031cba35e46bd80b902fa33941c781748173000c05c885f1add02e63b58fbd053635f43cc80cf1836075c05c837907220e140b2853d0a8640f205cc0e5019a02e413f921b05c90a6e06682831ae60e2413f8eeb043217946bb4279a2ba09ce01e80e500f1088e17892e3000639743b787c100fa12ec0be8ce503630de40ba416788924b8c28886b71c36362a0adc61f1b1504966bf803f0d4235046c181238eea1dcc3f0876b0f320bc49718e5d09f6448c9908d0f0a7a35fc2458d890aa235bc0908d7d0d420c9420e8123024a39b467b412583a2189c6b84123807e1dac7c4876d05e24b8c031830d062a35dc6c580911ee2139442d934902b63a6a090cd6f03ae3ee2082c775104e1dac40084df1a1e35fc41b803f1a8210f480684b90d6a4b2c6c540c58bda183a05ec0111af235ec08192e30d8e13e406281211aee1dac7de81051aea0c4c05e41219c62338c0018c1b00fa01e46728037007e00f48158d7f1ae60e4c1c384a70c1641ea082c0031f1239c47b8861106f240ac6b7837b1afa0c54356865720b103167188ce302061b1c27c8e5d01320c3c95b901b00e235bc6c08d8719ca150c03e900925d2360c72186710c22488496240bd9cba01bc31092eb050a1ab46bb8d730cae451a05dc4491c3502e60318eeb044635dc6b9809105f200f47b5402b800600ac00d802d0136360c2738d810c3e12846fc40038062000c6c080b91ae202ec26e84ed09ce04946c440bb820a048c6c58279017a36241398425024235d40018d81018a35bc03280bb004a00a471892b319c635e43c38167102620547bb87750976055c03e4167800636040918d8b017a36242128505017235c401892e9024b0f546c14123820a02f46c480031b0204846ba827301760b7a082c425024235d40018d81018a35bc05d8123020a04946c58615001635f4183830d1af235dc34e8e711b0a1f1c40a8d0d1c4e360c7858d7e820b038421281211aea02f46c480031b0203146b78107016e4c3c9718d851af20414184830302ce362c6bb87a10c2a4c4a092c425024235d40628d6f0176041c18a830f1afa35dc0eb837b2015048e21281211aea02f46c480b91ae203146b780bb020e160c6c18093024604946c583151afa075c7fa4125824602e46b880bd1b12160c6c18575084a04846ba80031b0203146b780bb0c2a002c68c8d7d0cb20c346bb412381c2109405e8d89018a35bc08380b7261e4b8c6c28d79020a0c2418181671b1635dc3cd8819017235c40018d810aea160c43b8d82824303146b780031b023de47188ce302420c146bc92e3018a35bc1888d7d03ae0c2c6bb809101760492090c0bd1b1202e46b88123024203146b780bb020e0094014802f1cba306c1398425067e362c14d82790a0a09fc07183791f76075c6be91b103621b5a19fc33f051e338c00187b11b0110960018d81018a3de46b7440b89fa0f562c184c2867f02f46c480250052404c6c24273804a00a472e80e5261e038c27b8d84817b02f40b1cf691ae902f619f8d8b04e635e405c8d71000636040628d6f020e06ac05e83071afa0dec20587f520c902f61398d790202000c6c0833f1b1618540628d6f03b2151c05c8d710176009472e80bd261e058c6c2837b1f3235f46bd8d83085221d4106817d224902f60018d81067e362c30a80c51ade07642a380bb01790cfe1398d79018a35bc0ec80031b02151c05c8d710176041c72e8309092a09e44078fbb02fa0dec6be842d020206ac1064279817235c4018827884e74aec97180c51ade07640018d810a8e02e46b880bb006202f430a8d8b04e609e604880931aee360c27f867103621322139c0c51ade02ec0ec80031b02151c092c10719ca203a05ed0e1263e120a05cc0031b0203146b780650176023c0e88f691aea09cc6bc80b925c6184405e8d890a8e13b43c688150c5502f601482731af209e40128e5d25c602f407180031b020494148c4e105c9049601482731af209e40128e5d25c602f407180c51ade0744047819d00ca02ec0838031003a1e143d486dd034a04942ba85370dad09ce1398d8b004a00a472e8309092a0f5405ec2731b1603146b781d1011e000c6c080650176137427f85050f1a360c6c48815017902e61398d8b018a35bc0e8808f0006360403280bb1af24b8c293878d102a02e427f85051b06362405ec4410a8e11ea05ccd79018a35bc7b48d7501720dec6be837904f20674018801d004a00a472e8291018a35bc60d8e5d033a45c41398d8b1af209e405c83791ed235d41bd8d7d1af602f46c48029004a038c97181d10176023c03285270f0a1ea40838df30ce20cfa05ec029004a038c018801d005e37cc8818f57084a1b748b680bd07c5149e0628d6f1ed235d405c837b1afa0de46bc827904e6362c0ce80031b0200c400e80250052397426e84e701c6360c6f9867105231b747da40b99af209e40018d81004a00a472e82911af24b8c05c429189ba13843174279a5c609cc6c58f691aea03140ce91711ade07440018d810176041c72e80e1062a0c3c6be8d7706f609e405c81a509da15d46c492f70b8d09ce7b48d75018a)) (q (ReplayFast.packedGroup 6 0x189c35b815b0d4102e602f8449006a0864113826d0a9e18446d14075800e03947188ce300c6216c167402b8122023c7fc4015801635f400380e51c62338c7b481211ae900361f2800b800e040400580151b0215446c48d871c62338c6bc800d1aea001c0728223104600ac6c284e30b9e14342888167106e1adc6bf8d831b1602f430f81228057040c00340159af200346ba82f1001614f4015876b10163e2403a830104da005423f4075801614f4015876b101635e40068d7505e23e240018d8509c211ec00a826b06f240ac6bd402b9c62338c00380e500063974015817502fa01f2015ce3119c635e40068d75001614f400380e50192031c0018c1b06f21c6c0158d890a9609cc03c807d1ae600fc189822721d235fa015c2f11c62338c00384ed05ca431c25d8009216a1f1a006c0031cba003483b8174801b002c00380cd183605c40068d810a9a1554116862504fd00360be800701ca38c4671800d0ed601d48ae400d801605f46bc853d000e03947188ce3101635ec1418d871ae601d405c8611090213bc0af400b800617da003c1651b020034003850105163622003ce3119c6001c67281651b021ebc7b48d75001a001c6b781d71afa39740e88d71012e01c40ec8d892106362c0058d850d6e37646bb82f125c606c43b987e1210235ec14b8d72800f04940058d85005605946c080710f5e3da46ba82f11c62338c0018e5d02f605dc1bc817d03621dac7c48f7104d609c46bb80070c2202649908da301c6360c6bf830f050e362a0d8ce3119c619b43d7412582ca36040388e3119c61ebc7b48d7525c639740d88d7d1bb235dc09286111ce23e243b58e9500f904960d88d7d001a002c6c281651b0238c467187af1ed235d497181c11ade07646c48d8719ca01f46878124838306c46be853d0016361401581651b023da46ba87af25c638c467185511b0e362474a85cf1f0a088c6c188230a1a059c41b41b1801a05946c081d703b606c2006c00b1b0a00ac0b28d8100e21ebc7b48d7505e238c467192e30006397416f8d77038235fc01f80bd1fd21dac049800d1f12360c13584fb06f237646be837b1af640ac6b741c180561ebc7b48d7505e238c467192e300c607047d583090c221eb2184c1651b02024c6c184fb1a1d0b7e01587af1ed235d41788e3119c64b8c03180911f5607067188ce30f5e3da41118d74817b00fc863400b817a05946c084f500e238c467187af1ed235d49718e5d066e0c246ec8d77067e18442e08d7f007e002c40d876f0f8201dc0ab8f7080170b7c0b28d8109ea0cfc30884930872002c6c18d8b1cba01c419b83091bb235dc0018c1b10fe15d429190690d9217546c481d51ae217640e081b2867f002c6c18d8b02ca360427a8e5d00e20b7c19b83091bb235dc32c8f691aea00ac3d782f11ce21f1c42090030d3d0cde3d78f691aea0bc4971800b1b06024c7188ce3005605946c084f506b10c266be84f51cba075c0ed8d6f1b1215442ea85c485bf05942508d80801705946c0830902ca360430884a11b160b7c6be81651b023c9401587af25c63da46ba82f10a7a002c6b7854d08a213d47188ce31836223c1898337106a16aa189c0031cba05f40ba83871af50b7e0b28d8109ea01c47188ce30f5e3da46ba8e5d1bb235dc25091230c220b7c7388d7f1f1200fc182c76b25b900ae0b28d81060a361401583131b1613ac6c183098942448a182c3091b121ebc7b48d7505e24b8c7188ce3060a04846be81651b0201c427284df1b16360c04d9082862739740b28d8100e200ac6c584eb1b063e6c26e87af1ed235d417892e31c62338c18281211afa3764246830b89423c92015c3091b121ebc7b48d7505e24b8c7188ce3060a04846be81651b0201c4015908286131ebc7b48d7505e24b8c7188ce3060a04846be81651b0201c472e84e309e213a46c28d8b1b060c547cd430582ca36040018e5d223a05dc2a88d8909c613c41828d8482af0de40018e5d02fa055c8f043018c2a0c120b2c1651b0a0c04182c0bd1b150c067188ce30f5e3da46ba82f125c6429a0b2c4770f5e3da46ba82f11c62338c9718e5d1faa05942708d8b0ea218441808d7701320c3c071806d1ade0c1418480931132360c3288e428613018c42d8fab1fd21e1c3b587c1000e01f40ac826a860b075c1828d7c86033da46ba8e3119c61ebc17884e125c61d443088fd51b1611dc0b2821f060235f435982230cae1f341564305983607440ec8d711b1241e436286c107a61cd2180cf691aea087c04884e11c62338c3d782f125c6018c0018e5d0602216c7d587870ed61f0429e807d04d605f41bd81771add0c062708e3119c61ebc7b48d7505e24b8c0018e5d03ae35bc180826b0f8e3e243b592dd00fa00240be81770a7a42d2180c1d71ade0de47d342dfa0021a8c910428b851635ea14dc2bf06450a2e91b81d91add0a1e2848d431a8210f4863868f0ed6200425c42798ad600f47be41b1a34e35ba0b2cd811aea06c46b981651b163f5495d41b185e201a498784dd000639747fb8d8b09fe14146c18d89012611040d8878b10b63eac7bb876b1f5211ec86f837907a23f420d8c0031cba07646b78e312082338c9748813102a3ddc3ba807d07a205f40d84165862e36848724105850e361c280806f00c6397460d8d79020a12642a885491ade) (q (ReplayFast.packedGroup 6 0x3c46d54ceb81d203ac75f4ce589f649f47924ce3893e3156029906698a7025c77f8bdd0611306e1f583dc97c33b9c35b8ec6978b1a445b947c58e021f120e0cbc52549059e0e0816688cb01242324bdd8de62ef629d853900692e4622b914a971316645aa4b81808206dc6774b7789ca1adc2884b37820210b41a14b3383c6176a598c6ff0d1e181c25a91eb088e2204995876301e21ae2596c84510ae36342688d60896b1bfc25a46d3820a13fc879451d862e314a17bc51d0da5087e10f82f705512b961f582b720752b3e27f92ce950f026482d4a67811e40b2521c541053528ee5438bde93ff167c2ce8b3093f7132c32d49e59dde3be48c249d99ece43ac91948dd80a611ca43ac4bf10e919a637686690b1922fe2cc8b58913316645a4487f93462ae42b38ac690ef1b74894467d81aa12fc2c5858d21061bb433e48758b62162a2c0c09105de3eaa004cee51d123b7c76d80091d4d15ae2c0856a90df0ea48a04867a34a456a432c59513fd217e27f84c2908310847e98fc68fb71f6c50b483d938e285c0988a9a906f00c401081508feb0064012806b0fe920d64f785930b322b9240ec05f0c1641323fac15103350946047857d09d248a2121c24304a200d23f7cf4719b51f6e2c98b908f9f27ec504455b8a66156a17cc2fd05f23a422d5c5af235e16aa3e2c7030dfa2b3a3d8cbc317b914de382853683270bf40c947af89e640023d6c0e926690f261f883c88f43078c85240f981f24b923cfc4e520191ab601786ac8f230fcc8b243418bfe0d023c5c4e71c951e0e2658f3a8eff138483f4751878222fa39ec0e726611ca619c90248e0f00e49a046d7831e4c8a364c4ff22651b160c092f0805b14fc977401b805a006a34fc71f0d3d1a76343869c860306f418046ab8e361aaa360c3ed253d1ace1ad922c8d5b007492b402386a22e2200dc01b00451a8637c926c8d3f1bf4383469d87e249fa336c4991651196632b81408b432cb459b85a1166518ce1f3922a8c6303d486c462f81ea39f2315c05b1eb10a6e0e8933a80870b0c99e4009808600246d94043843638147c4876b0086431c6ac854f053e3b02004c21b1c0a1f043ee82ff046e09940048ec1054603c435b829b2031002630a8e071f121dac3178009218e18aa317c6151c0e1f1c40a88650c570a7c6ac4629861e19c487746278dd240da0c3c159030d189637b8d3c8c3b0fe423a45f78d1a493a2f2c7430e51111e22387228b8f1a543f945c18d2a1c1425d45ad8dee38f21dcc567077116ae99f85230bb516062c08bef0d2e2fca2c0c6910d2a2fb22b5cbf117ee1a3c5fa454f8f7e1de49a28fcc8a933f740ba45378bc61a5c30c41a98b7606a229ac67b0cea149e18786b089931d2c69544bb90ce1ae224cc9af0ace2c6a24ac69522b64be430c449387da06bc5b3448d86b2185a245c6952429120e2ca8a3a818b1a04062447f8bbe2244449884510a21f1221ac6ff086a1ae2221c04508c24c940504429847621143f384430c0910962ee86d51a6e19da00fc01f005e052a1fac147027e0eb21f2ca0f137e04c454943d581ea02c21e9c74b1b350f4634883c487570d8c2b6439389e6130a1c8c4a120d10e3e0858790871313a46754387a18e1384720438580b6015c0e64373a19e4ba21acc09313c90cfe08c918a866f0fac15b884f1a22467a18ac68323250c4e1a7914b0a690c2608a81b2860304540ee81b2849b14ec29c824c85cb1d1c89342df97862f82167c5b30351050e1e08142852b1a0c15b83eb05d1096e0a3825a8523051c006428b87ea483c1ba428787de4a1402d92c0828b0d3c1d5814506e5061e39381870eca220a141c3f5049e42aa12dc25b001909fe18d922524d61aea139ca1302622a5a138ca6714c2142c52141c19dda07042b48b76845b026c27e89d884471cb4399843683833bb45c0416782ce27120d8d2ad0362372c0c28d168363060c0c08d0082cf45144dd41658d0e148a0b1c68f0d71057e344860e82b71a3496f412387da048a0abc10f20c10496341935905c61a346a64123a20a3d5494a923a824307bc2e241058d060adc33d40b983ba2f1c08a8bbc80571bbc373839c802b138c0ed885a80230c54676400b87e643fa003c3ef2581001635486b109fe19ea001c1631af6000c178829d1af1000e005800701ca38c46718003000a0b9427184e5002236246c58d75024235ec39e8d7c800b000c1bc80151aea03040058d6f000e03947188ce319ca001200ac00705ca00460088d811c62338c27184e51b12362c318810480230a44003400d86a24c2a001c00d005606c43b58fbd001635bc0e88d71002a000c6ba80111af20f646bb915d00eb08742f2402b802a000c6ba802b000e03947188ce300c618a2001ce3119c6000c6b9821b000e039400a80750ed63e2413580b91f7a00446bc85e51aee09b40058d6f00560f6471d81d11ae102e60018d73043601d43b58f8904d6005400380e51c62338c03181570056216a03ac0031ae638c4671803d0016001c0728ce500ed000e0058e3119c6339400a8003085635ea001c0111af200540058d6f000e38c4671802b00ea07440ec8d711b120b940d8876b1f12000c6c08fd51b16440c1bc8f710529000e003800b1ade0b940ec8d8903a235c400a80cf0192031c7188ce30006306c2c080b91afe) (ReplayFast.packedGroup 6 0x412235fd0a3239619ac83a462587da446a304c2191b25180e00c902888ff04f40ad443584b601b20adc0191ec904b600c82451e7e17e45ee40db9d6a49ac91840c9814e2b92038c2a502b501be341873480db006483a910505662ef2035c1dd037a0832030c019028e4842013c11302ed009690b81768033244c3298027003200944218472804b01bc14e802500de0a4c793402580320324012814f122601bc0308331067a0c5c038806d00d612bc0d885090c8a1934459889d115e227c45886bf0476352489a40d988763e82064c0610412228a037c06f1142244c03080db01921944101852480df1894450850900c201c4036806b004a006403788c111d203640a488b5036204c41d789210c1223fc30186511a6226244c887e90ec61ae430a8d051c1e060c6e740d980c20f1c06c892080df1894030806f00d610d411b847f1b4a0a8c48983af116e04b4035823700de0a8c03083af11761c8c43d87e71ea623b223fc06100da0f1c3fa44358c4a0064012815111421424030807100de01b4035847f12260f1c14b86510c8a369467c8de91bce37ac6f68dc301da0bc40c190a7116610d4458447f803200940a8806d00d61fd423f462580c201b403583bb0c4a080c104889b08ff06c423f4625914225840358061077601bc151823704ae230c32288b90c4a1c8443d8845118d18964a28569114e189496648c7929644d44a848c380c20fbc37c8e2884bb097417548b98df6387445b48a38c4a228a45bc7030dfe191447d48a1922601c40358843095e009c00c84729087193448940d981b60364037806d00d60a8c328864d0c8a08dc4c8897f131244d44218ef7116e23fc4ca86b11142456a45bc06100de01b48ca83fb1f662652450c6951ca23cd244dc061004a0064101820902951a4e0988f628c4b07ec030460980de33ec6fa45f78e8e1892246c68f24610f3e1f68e66860b3e2418243cb89c211ea13cc7a7098615d40d040d78b5e359a030c0db01920f2c246860900c2246c30185230bed018648280d70796123430480610192194c14b8645116226242fb8509079e25a43808ef50ace23ac4408319063e1d8c35c82790f421a4a13cc07100da01ac13c8d5f0a8e347213cc07100de01b444d8ead1cae3a3c0ac8278913701bc03690a70a8e38d2349c07100de01ac6b58eb1214e3ba21e7c3cf0b36262c037806d0d25182648f8645130d180e3218645124117de1e586090c06226c45085f70c8a248a450c645122d17de038806d079e397c2cd85f6913701bc0368969079e166c4c58693911a0fec4858e1f11f5182631d864d1235180e30487010e4622143ff86930c06035c14e83cb052e19144688f5113091a4e06b87010e4622143ff829d123a0a5c3018f511185182606b87010e4621ec422829d07960184038806f00d6226c45089190ace34bc4ea86090d262f8421d847d1f42205469f8eaf0eea02f2304c72311021d8c30486b8913701c403584af08ba275432289788c131c8c43d8857123217844ea89fb122112361e586410ca2246a1e5c3cb12c2194c48943cb879612344ad860901ae0a7414b891912221bfc39188850ffe180c461868910f6215c2cc88b907f20b8c15292331ea22472304c64d0796252a301ceb5120912361e586510c9224621e5c3cb0919061e2b38186891b256c328891287971ad42ff871f0c221954303887b108a177c301845d11021d8c038806b095e1424909896480c3035c1da8060826b1bfc09a406180c2244a09ac68f088d018606b829700c104b645b859911b50186328860911e2035c45d83c10796258438188df068e24144ad806108be34b43918f6307fe0ff443d8881110a04b409a885710a61ffc211831711360c7c7a8864d0c8a25544a589511ac21a3c2f182390919228e96689448c13035c1e589610c1223c438187231fbe2412304c6090ca2226e73788c68c13194430480d707962582304c31711e21934322895b0c1224bc0fe85951289182649389510e061c8c43d8b2d1ea2255220dc0b700ed035e20d80d7114d11fe45185991135035e96480d708fe24ec69e860881af01b4482847f00de259406b88f107360fec42048ed8b3223ba23fc47f12c11826685860900da01c447689010ab223da480c90111ef23dc4b5490187f616bc180903491db24144208d2d1201189e07691888c1301b4476441b8c12353206bc90501b2035c1bc84010836189a6a6c17d00da01ac0128019029e06c26a0c3510779182623f89610c120de406b80c902fa08346a081bd01b2106c81a460981ae03240be820d042a0fdc37c891300e201ac6a683cf0f42175c25787350c1247326a6c90500de01b4478839b1c3a0fec37d90fb0ace24ea6a0c06d00d606c2476c1fd0fe91c462a18ea68c4f01b46a08e4d0a863b5223fc47f00da01bc31392c7241511fe327864b11da194c482806b1a9a1c2448f89190e22461444a87630d760c5c321847f12351c46038806f0d1a1a54348891b0e2224726a0c07100de01b46a04d4d8ca6248a476c65311d9350e11b8f269a833b447294d3d80de499269bc5df249117de038806f0bee466a695c6f1177a346615d83e29a2f017492d4d0d856e44341f086ef06ae07bc7fe90f287b70f6c3794d0b80d601b40cd4d018d1e33de4fd86b899df025c8ac4ced8e56176a675cceb1b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec0c44bff8bc612d43478135054a186418b82e104ca4c5247fc0e111fd261e073898688ff0d4423f43bd97fe0ef2036cd4500d91fa66a287e8886b351421a42f78e8e0bda5c0c0eb17012dde0788b768087039c0214d4187da3502059c3eb01652cde1838b3687931d141e447a182061e82356c0310d591e1e03487868fd74aac3f54d8580c64b0a355c0310d5533fe01c8cfe86b301a41ac4a1d869e3862452c095114923fe06a88fe930f011484f483b83aa20ea4b0c03f06e50e3e0c2838e90671a0c419495999f62eb2444c0ed26951f7e07a934e8bd313f43ef452b92b222221fac0470fda0d1c98c85e886271d1c50e429187d6361a11ac641062608d43a88291077f0824827429186260a0c11a87510f7d08d6189824f001a25841a8892d050618ec37c86410c8a14ac148813f07ea08d438f866d125a252c3e29203170e1c9c8ff88791dee36144bf8ac316fa0efc5c5452b8626190414189610f7d08d64c382350a55361e62c91868ac335a48b185609b0b04445624d838f8a1c7c6b38b0f10fe3f2c6ae91109b0340bc5e647bf8f7e2e226bfc353207247fa4fdc5e11a863c12136c04b04d90c4e6bf8d8107523c9c49683e907523d74122834f0e3209ec4fd81451ada1be418983ad12322d9a6c0cd811afd35f6940892d1af936061a78719075209ec1ce83a103d624b41f48f2717ba05ce1a78719075209ec1d086f902e64a044764d7f8c8a25aa6bdcd7b14512aee0c5904e93d72aec2c989ea9afb0fa40ad4d7b954e486456449658e061c84440876310f6215c78185e10d2234a44b2865c90572bc44bf8af68f7f2b348dd91bd215e0d4a2f4c12b04d90bf64f28ba684db1fb40ac870f0702086c17e826d0f7e1d4c2f4852d1055279634889e49af3492c5cb4d779366159c5a44d758d2e27922b0c5af0ac135ce4c690ed12f935c60888bb888ff0f041f4847f178d35be77986f29ad714cc2d791d89acf44fc5bf49a3957a15a44d147cf8f9e16642c98b4a846b0acc11a4b6b85e2371251dcb6b1475359694a912882df05bc94a855894331bfc50c4d5f86a233ca5b0ce111379002e34286f700152b2e92a8a8e91e32b2c55e437786ee09541228b608ac306a429981ad0ac10ef61f686dd07790dde1fb90b106ee051c4784b6187ee0184478837086a722fc50b401f86a6007a566cab30b3227aa50cc7010e062b32501cb611406164450c4b618b32164c5b04ab5956a16445684b899712284a6aec4012255226644c8a069aa710043eb4d4d8b22291a6a4c3f90b5934fe3a58f06943f35a48b18a1e9a7b4d7c5ca4d2b973215a44e14d1d82322f4212ec68904b934362cc89e088330184437416d82da10641cd486590ca2e52685cf4f23a928165028b789a0b474c5064cfb96f6159c4df4c2b9856283a67ccf4f23bd33c619a8f5099df43d41e74ce9831617e40e04bcd80ba11ca432c59710c9295e1f3840d14ad28ee51d8bcc835314cc0d44c538dda161a1c6c38d17252f8620b841901c52f761a7838b02ee044c1b84bbd8b32164450449b9a3a226e2597c9a10ace2a2a041c08313312c3e5c18ae58ace271a558c1ef01c52a1e5cc859516a929f610580e2873f0d5c206839f238900461038010943f16bc8f14a058ace26f2189c71904f60ed44fd86f9028a0c4a4fdc35b254127e65a78b9293ef4a1c1d249f5a482161a4cac3fb079d264620683af2341262e3599278828b09540a2498987d64afa4c3c33f14092616152865c92ff21e477b887b10ae0f4481f912a92f304540a5496ba486255410188b292d32c542cc89f692cb2e6c35c496186a20eec897495b8d1a4a2a4aacaaf16562b7c4a8c4011081252e0d783ed06a2350421a81ef2251156e2d7855a928b16842cf85a3165d24ee152868707f246e2497c7231f8e1c0c558492796562c9c56f8a33063634d2353c6a50d4e038a451c8a313ea16444f84923962e16644fc492183be05e248fc0cf01be0832194c1a7065124162c88b3484eb29f42ca8a76846b09d411a44478636111a00fc01f06e90cee19d890480330064695491d80322a1a48dc01919dd246600c8c52922f00645ee491380322ef20e0c019038118ae00c862a848700641214633803218ca33ec0190cf921de00c887685170064145424d80320932116c01904590cfe00c833e875b00641d6452b803214aa1fac01907e90c4e00c8312922300647cd490b80323fb2008c0190021229600c88a4865b00641964889803222222f7c0190bdd170e00c85c286fb00641be49058032403a194c01906511fae00c87ea920300647cc48ff80324bd247dc01925651b0600c86c091ef0064948441180321042478c019241d1da600c876891df006490448ed80323cfa36ec0190db923ae00c8d5c91d300646b248df80323e5a46dc01919d1234600c8dd8918f006467848c380324372460c01921ed22ee00c901291730064841432f80320cba130c01904c1038e00c80e2916f006477e4035803200d245ac3ed1cd60b941a048b393e6166458648b186a20f0489748af87164c42453ceb31685228e2cc8593161d228658685911639227e1f58d0c81670adc50f810480af02cc6a98057018922761f692d51ea9226e3788f5490870f0479347e980320fa40d787e9220a051c69547f590d248c23f4c00d06a20fa40d78385221a) (ReplayFast.packedGroup 6 0x26d422e8a9b1aba2a5a22ec7030e4621e43f6887b0fce0fd67a9818124e247fa136c569151e3d4c0c092711739099e00b81a90e3e0f34133896b0e061c8c43c8ef704da2cbc4da8a8d15361004885912b0b362a5c54186591cd612cc656426d8ace1c0c39188790fda21ec3f38f530302003c938831304da26d48ff426d8e3e35dc5bf8b79165a19144ac42678ad2159c381872310f61f9c5b08a8f128e250c2f089d51e0a0d1c7a9804b047221cc095929d0b2211c20d4c2bf0e062b7c48389030ca22bcc57b87230d22220490a924f0fe61d8c0d44111936a2e1a00bc111158604445668111002e123400b8267046a0444389887b10ae09b4127868907ee3c9c14e82e3054a2b149198ac084db1c4c56b8ac5157e25fc5644017802e099c1fa826d0222192422e426d8df239aa133c11104da099c246cd7b158911761a0848c84cf1924088826704db0444136871f079a1172246c9b515691176562896b15921a44322845c87eb044447843b98dfe1d82136c72710f621141f5871f0c9209b411b8d2f157d0d9e3488d2922c2487c0d4d0e70d71067e17988548223067c08891ba833f067c08883b90e061c8443c8ef7035208d41b341a98352067c08883b90e061c8443c8ef710f61f9c54a8a4f238e2e8431d8366835306a411a819f02220ee4381872110f23bdc1b3cbb106ce2ea20d4c70302221c8443d87e7152a3d4c093801707d606a44da87d283532da40d481af244d0e1e21d8386877304443288b24863b342c0a5426d8c8209b20cfcaf10223044411a83f5033e0fd48de411182220c7429883b9091914c638f83f50222094c31d83eb04da1efa139c27313850fd600b83b907ea14c411a854513ca0d446bf453187ea0ee40888531091b18ec381872111021d8c2a289e514aa12345d74545977235d45d545318e3e0f341fa870307721c8444287ff1102214c08882530d1218ec1f5864d1b120c5c3818d35175e2ffc5dc43f58e061c8443c8ef710f6215c18e823507ee2bdc6af8aee863b0ee408883f50c761c0c39088791dee22043b1887b0fce2bdc5168af3120629cc5778d2922c2487c204831d068e0d944ec816309c64ca222ec6a91dc90fd638f83cd0e060ee4390888110a60444129863b0c9a2bcc5ff8aee87731924088422f80961a3c25a81630c2e0874117877e84db0f34328826c85fb08d40cfc3531aea30aa088c111046a067c17e8b231aea2caa17ec111046a067c1dc865105fa2e8a1dcceef11021d8c43d8857046a1c0c2f088a90ca235c44f28b591a022eba1baccf316b234045dc419f8e062bb457785e10e4221ec440884510ae1d8c6c68ae315be19446808af282231c0c00b872110f622143f387ff033e0dd40888d55174d0446381872110f21fb443d88570fce211429e8d8d1a5e0e040888a9a8703471c1ac437595da28b48e38a72833f1c0c390887b0fce005c0cf83750a7a1c0c390887b108a34bc6c682bf10f21fb442b87e714f20d6602590ed0bc21c0c1a38f530472440498c843f021a1d643ab87d1105215e439f90e305f60a9a0cfc3590e061c8443d87e7033e0dd65488f531b522d3c5c389b51725067e381872110f21fb443d88570fce211429e85e121da3634697819f0ca22a5c4f28a9a833f012c38183471ea608e48809319021a067a1accaed15be1944579896515ed09b619a86871b11005e1368017158509b600b826d046a2864390887906b23bdc5788ba90c922ec41b3ce7517690d6613682351432005c390887b108a2e844e08b7d175244d411b8d87001909b600b8ac3002e1c7c1e689c107722df2133ca6d157e05669aa8a28802f25ac00b8ab90e02005c3288ac502b2193455f41598e4e21ec42b88a91566134439f86911591005e0ac89b708ba3bbc43d884510ae22043b18159002e04ce11a8651026508be11f87bb102504ce5bf8b7b0bc6123425a8135148a0a9418b836716921a246808d8d16f1005e0ac8eef10f61f9c54590d51ea604cc09580170c9a2de200bc93d12721c0c2f088a90472440421f8017169216442984187951629146989355140e2de4342929882b3117477788810ec621ec42b8845045e08d40ac8651137e270c2f1848d096a04d44ce82a5062e0d9c4d986891a0236344de415988ba08bc11a86510c9a0fa40ac8703030e2e7c1a88266830f1c0c0c38e6117460d14133cf03046e361c1ba41599dde21e43f687030db614bc98c815912a62e7c781826d1151056638181591dde21e43f686db070214b429788830eca061c133895d17463514781803d0c4e3612117c64508ba3bbc440885310f6215c3f387030ca20fd44df89c31342178c134868f1ac204d41a390d51ea6440430c8617063e086c023852f0a8a0d641ff822e87eb3bbc43c87ed0e061a6c0c3895307ea2a4a0c3c1591dde220c3b288810ec6214c38185e304d2123425a868f02c6186413382a70f9a061c0c4876f0076431a34dc159152e49c45dc445d95be2a9c32286510c9a2bbc34d85e30c9a2aa439088810ec6214c43d884513520ee41508af30d1e058c30b850908ee117425749a993522cc44d3469b95f22cc457d43b992420ee222ec45d1b1a2bb234cc68f1ac2133435c44798bc61a6423c861684d3178c34d826887eb21ec3f3887921aa0fd47a94d8985c60bac77593149b0f049c0c34d459b82)) (q (ReplayFast.packedGroup 6 0x164e6828b8918563ecc1a94061877601845e345778b7a15da19fc299095d08a64e681c0824717e41ff82290d610186246892d06d60954122904f00c247dc489812280c31234127892d048a413c0308255067e062c8fb84c11ea915e693b85888aef0b7c771448796da16645104455890e115438e86f285bf2f0c16f87b10b3a2f2a2b1cf830ab915868b186a32245151638387730fc20c943d68ce68a63448c6fb90d68a5f37bc29a452d9166080c92144bba38a10341b8d28707350d661b8835889673a9c0c18e2e891b0eec7934471800a19da22ec3ff1e2200142fc822887ff19dc33c809b0c050b4e16983e287fb3a0c6d382c51d210fd6018802102950e364a285a113fe2cea1b8cff306e10d5637c814b06aa04647a786f287031a4425d43758436153c6204371967e2d1a1b7c1030a49085e1b7837100b6085a1accb3d16890bf638d81710ab50ba68f78722854f47d44ee426d8bc61a5c8e1853f0c2d050e3229320826704cc2cc89de8267276c2c98a3c808f16bc6b485330285005e0238acd002e07f40994141846e17d2099c8f1008f011c099801703fa46ea099c0471af1044604c809505d1011e0888047002e07f43df40478222005c02381fd0c920bf2023c359008e005c088870302660504153872310f23bdc1368637177a2d648da8b5086b304cc3df426d82fa341413691f0828335a42d78140854f46f4099c1330221050e8b191808223413c0c5904f002e1d4400b817d02861c7c088414382862b2c1368b9282872b2c1368b4e82231a2437b8de30c921d32023c017054e07f402386490f7d011e0888047002e050c0fe82fd87821c0c4fd8d0482871c0c1c685e11e0a08dc0a1904e82230d6402382fd02210d6609982a68687095c42142a79576413c00b8751008f0a9c1a18047002e07f438f864d22dd0d0e1a182a7854e1efa1a5c4a70bb50d0e099904f03162b2c1fc80470d120a9c22f82370c762a1c69e8343236e27621a1cd3d026a2a1a153c649008f005c02382a723e207f45458563151d0a9e0be826d071a07f468240478222005c1ba91f102fa3414381872310f61f9c7a9845f008e21e43f683472632215c2f088a921da0d0c6a38239220216641a5859306b214b46e0875507fa1f3440d82a7078a49d4871437582660dd44f18375002e05f44f38f3906850dd64fc81b5002e05f456583438e063c0c454804b0e4621ec42b90ed0bc221e43f687e7068e3d4c11c910126320e04296852f20bd099e1ff815d06fd06a606380d30685044608891bc826707f400b4111802e07f4041d07115d5005e00b8ac3002e2bc469684011769005e04180170e3e04cc43f8aa713462abc4f585af0a662b248ec8111158104ce00b80830e3e2a9c43f89a31592044456087170ac2481a088cfc710f23bdc43d88570d2e42e48e187f3096215dc6b491a281070444041811103521c0c099872310f23bdc0c5826706ea0fb42fb42678352044409987030e4622143ff887b10ae21144ce89bd04da275469789a1091a26ca099c9a50223044409981878e061c8c44287ff1aaa0d4a099d1bd022306a43818723110a1ffc08881330c92249a099c26703521c0c39188791dee062c0888133030e26d41a88d7f230a1a5c31c9200830f1c0c39188790fda21ec3f38017136a0fd4238413382221bdc0d4801704ce062c3818723110a1ffc2b38133148a1c7c3368b490b2243246a083fb0c8e107c18d8d668267159c52287030e4622143ff887b0fce061c75a8d668223005c38181a90ace099c099818b08ba1c0c39188850ffe21e477b887b10ae2114088935513aa34bc238848d16b2461434b89b5046a4802246c59109a2438c160841f07f635048d14471950616444da8a8c88bb4c144da8d2082671c8c440876310f6215c422871f0cda2914502935502662a2a133c0170ad21c7c8888aeb045f26d490141a9845e06a4041422f88ba08bc0d487030e4621e477b91bd046a19243268b23164e39d4595422f8e061c8c44287ff04ce08bc6aa8b2a845f005c13387030e4622143ff856708ba06a41178d55117d08be39188810ec6214c1b082bf141a17844ea8f05046a1944507822f1425099e238845d04ce2bb2238c0170ad206a45058599253911760d4845d010509b6381872310f61f9c7a9845f008e21e43f683472632215c2f090ed13aa08e413688730696166421f852888bb06a400b845d0e061c8c44287ff08e2355454d44718e061c8c43c87ed10f61f9c1a38f631a6206049388a1688bb1c0c53989ef068e1a4a0d4c96b03521174381872310f23bdc3288375938e35744e141a988ba1c0c39188791dee06a4324864d164e357459541a98e0606a422e84710e4621e477b86f906260dd45d18d5d174d0dd622e870313aa1c8c43d88570bc206a423888791dee22043b186f907f20d44189823506ea2ebc8b9918488e30d4400b85690e4621e477b887b10ae0fe411a8b9519e62e7222ec9a5002e06a456f856915d6099c3268aec84cf1c0c39186f9062620ac57941a98352268400b81a90e061c8c43d87e71ea606d41a390d510f21fb498c826d137a1bdc1338ef70626360c4da89b884db011c391887b10ae178487689d5047221cc086843f20ba376a133c9b30b2a26ea0d4c2670dee005c0d487030e4621ec3f388790fda09b477b83131b06) (ReplayFast.packedGroup 6 0x47da00fc0e11e4d0046096800d069e038437c801f0e3209ec11a85f30d6600446be898a802308d413d87190df217cc359834f073a1c7c5c2892d1e4e23b432290b722de18d43528010803f04b4006834f01c21c7c03086f9003e04f40a3871b125a0fa47938bc71e8a2f0467c815b04aa0c740d38417205e42dc0c583ef0ca905ce7d992fb1e69051e6a18146803f04b4006834f01c2018437c892d1e4e08dc1228255027a051c11485f906ee007a0a3c71f161e281488893031ace17dc4ac4145925a0eec1bb413d801a35b400fc0e11e4e08dc00f412d801a0d3c070812d1ada0fdc858813d0e3209ec8f2839d03d62f744968172827b00341a780e1025a42c4122823710de051c09f80610df224b420c8145068204f4440876317462bb4525820b2461051630183bb03821a7c390887b170e211489a9200827b3d6c7b38be4825b00341a780e1025a04f413d91e507d2085a09ec12d001a0d3c07083e91e4e2f1c50e8237022a13241ef413384ca177c30c412d801a0d3c07086f9028a24b41f48f27178e11fc122813d025a1c648d4827b234208d41d690b7123200641fd86350d1a3bec3ed412d80c203840068145178e3c9c1228237125a11fc1f4834f0df204b431e80dd054a17e40e0869f0e4221ec3ea883502660b24501423f8a0a14d2096c00d028a24b40708f27178e04f411b834f0df208fc38d82fd025a21944f38a010dfe3c0a11fc69f1a0a1c8443d8845226a30aa0b1c695246103861d4800c803f34148f58c2a80070f54001400d81720f0c00f866900c2005c4968627003e093c00683e902c61a1c19a82eb00aa19a414082671f1a37cc17b401f82c619240b1801f0df203840c5806101720f0c31c88b506a20f04328866d2072018407080170d35038603086f9003e0fa40b1867f222a08fa00fc28100c202e41e081630786192414b825d04ce1d1c006835107d21be41fa801f16ce038406e85fd098a35a4366871d1ade176a133c0b9078601840b1825d06a903765b380dd061109761f486f905ca413a06ec0dd057a164a11fc69323ed058e13380b907860184331801702c62c245fb8ad90ad6275a0b1c1630c9a0184331801701720f0c5dd866300c2005c05c83c304ba24b4313806101720f0c331823f04ce005c2b582690b42018400b83c3052109a600b8ad50b1e29942008e2284bb09743318061002e02e41e18bba84bb0974326816284bb198c030801701720f0c11f83ff02c6095c00680b907820fa433180610786099c11f8351053a09a412e805512f248bc8944269802e15ac1348291a2b622543b19231146d09a600b848684cf18ec0b1423f80c202e4331801707862bd20b1c28100c2198c00b80b9078615ac3518291054a058c5f98bef17d22c2456c8bf70e0a354a0b1c06101720f0c14086630d460a4415282bf002e15ac1b082e117ea2fc44cb8beb13262c2c56d85e3078a4644386885910ae211c3f8885110d244d413486170c32058c35d804b0876138410d831f047e1ed44058d1310b60f2c1a6826685c3018405c83c30502198c3518291054a0afc1a883e9125a005c2b5840905c21974313886707ff10041ff465d95aa2fb43848d5285c32f9c5f18ad30bc649647ba865c8523093c006835107d2018414883e3019a0c9c17081c3204d102600b8b07160a2c0c555890d121e10244488895108a215c3b191352466058c36dcb9b0d751026679915b22ea215c204840710d2058c42a86ba8d47005c2b586a316122b644eb8bf68d47005c2b586a3002e036c52946a3802e2bd2337cc2b0d2a2e22331c0610cc61a4c33780610d261a6e05c83c30be11a4e1a883e9035e35943f4466f850219a403091ff15ae1c8c44287ff10f23bdc6dd9207240634d473a831b1a9a2902334c35100c2093c15b8f51064e0a42331c28101720f0c0308353237e196656b872310f23bdc6158b89237a39d45664639802e2e92313c94b0be1164e1ee81e707c512166b38bb6850319141404455978a2dba070c0e10686426a1ffc9ed0b322ada140c0b900c20f0c14040b987d202e2091c5fb0c06048c04c83fe88a7124c2f843ef916e0cfa05cc3ef017201841a88d95178d0fbe05c892d06a20ddc897818b23ee0eee0d78539098216321a1c0e1232d082e5cf8ba70d2a2e8a0b7c0cd019e1ac2091c6a90c0619bc33180d3024502e649683ef08fe0d4437c88b30ca6114c1f7904f1166194c0438343125a11fc45883510df205bc1dd86510e3a40bc25780b90d16176205cc3ef0b263c9c82788b30ca605bc1dd871d125a11fc018835100c21be409680b904150eee32288b282df24b423f803106a201840b7820b1ad213041dd4453890a114c22a45f786364bfa0b7c48502dd16862008ac68173078405c459384aa33f22c7c0170ad62fc4582918515a90fbe03083511e4e09541f792951e4e09545e3814b235a1f3a246ca3b17ae163c5ef43ef86a22f1c4bc91288777005c8df4355802e27f2140c9551651082e0d9912880c3082c104806081730d4405c83de84170eec5e3806104060fbc1dd8355143a00a429680610e9612341b582170502104c20a88b70416038c12b8d570ece0cfa140c43705020e6a1aac06104060d52264c3fb0b250d56246825500c2052c08c811506d6095c29686f90c8a194c3e7929b0e3a13241aa86690de5))) (q (q (ReplayFast.packedGroup 6 0x93e1fd83170ec10496006859923e20d4c9aa8fc7054e21ec440884510ae1d8c09291bb0bc2363406b89f30ca22e22092cfc711021d8c1f5865719e23d445c48125062e122a0c3c10d159a061c8de410d821a413a11ec9a10ad22a3a0a9c0191a09043600c8d05021a093c0a9823c849f0ebc3a5840d12bd08f6086928523e10436104810c82a74d54153410d8032054c1278d05001a47c42fa8239047a2b348dd8703068e17843918e690f9e275443d888110f215d442b88730ec61fb4876810d087e4c643aa881b262e1a441a9424f8032341411a9355001a2b343818e69049e35420a9c1531711093e1988f5082a71f3c320824f0ca208243438d970dbe095c24c855b0b5e2efc0a9426d8de22462134c00d20a109460ea825084cf033c33e425d81ee229212bc6511656093c34383f101c21b8c394869d04ae1a34187924f03f2166c2c384ff1185095e127868707e203843948eeb067a1a7481182bf0d6a0bdc7c6803704ae093c3948eeb067a1a7481182a3078e00348f88acd1856399434b860084af30646528b6b1909093e00680190ca22cac5198d05179e47c2059c6831ea20a543c88095015202cc20886d30dde180c0d5910c824b28445098a0f056e049210fc703159107ae94a85c482b71654499413f806204fc14540b3856e02cc4a7898909fe0ca20a3c683056e43cc62c86a708e104f6346898881af1a4467b4057835e472c783859b0dca22341fd92d0803318ec005c71f0016006402b864901ae1d346a4818a81af1c7c02b86490d020064005825c818b0d5c4fb83de8017193402b80c501ae002c1ab8019003622841fc81af26123cdc0af82b304aa345c48940d7803219240628b2515be2c9c59592191465031602b80d7018a00346888201218619347a38bd10c4a228206bc1fd00af04f434f8723110221e44298ef700ae035c44c91bb185609b41a94057827a1a7c00c86490e4621e477b88810ec6214c43d88570fce015c15f800d01ae22648de91f123762e24615835304ae1a6489589d90a6e11e418f8925080a088468f40d781ae015a09ed04f0016015c0ad80d783d6031202bc01900ae087c06b864d028d035e10f80d70e3e04f4323866c827b087c06b8057001646ec61587cf0e4e21ec440887906a6215c4298ef706ae1a5c29b90b90e723bec13284b10b360fec09e858b0dd227da10fc0570016413c0adca1f0f9d035e326904f00ae00640058649028e1c6c0b880d70f9d051e34f8adf164a28cc5958b270d22111a02bc64d0016006402b8649018a17b434086f70e3e051c336815a828f0d5c6cc891f0a5d015e2f686810032015c94686491e25015e00580c5001a1fbc02b80190c920ed456f8a33164e0c6c6ff81471b55056e34f872111021d8c8de8b8906a619bc91882a6825b1c6c09640198c9a0062036c3b1043d006600c871f00da080c0ad406da09e002c00c806d04121c7c3368a1f11450066127864900da006418b8203150e35e4694910884af46ec5c48d2906a508ae1ab83e7081a36e4115812c849f0064198824e84ab163491a8588849f0064036800b06ae10346dc91c5244608ac01783af232a07941df8fdc8033002c12783f300321a2417581bf2389006600c806d0316093a10fc21f0545093e82780198016006420683af0445087e0c7919480db002c036821f056247da10fc06d209d056e0fd8b1e80db1a0400cc6f707a5002e00588f102b6093c00588f100160064903400b84aa47dc005815b04ae005c12a86890f220fe40d7806d2612057c68b846f089a1faa005c00d04aa095c0ad863b002e002c381872310f622043f388570ec62b2c86a8a871af234f409a84b5043e0b04241421f826a12d434c821e84af1a0412a871f02b6192412b825d8e9a1bdc6f1425784ae09548fb425782b61bdc34083f3018a06bc1dd8d17084e0ef212ac6f704ba1a2412b825504bb056c127870302b61bdc3408d3f0c921c8c44287ff0c9a249a12bcd97002d0956688815a849f080c00b40198d02056c37b884b018a34fc1f681af0776345c00c82cf10ed01b63568a51035e4c240af846b08d223ac036852b0dba0acc0f7840f1f69056e324815a848b014c254846e842f1334286415ba09e2e2410b815b06a646ec3488fc7249e22042cd8763230508d600691f0843f0b0451f4217a09e1a0437b83d302b5082e27c8505222d07ae41980590529056e31d86490cb20d4a0a3c1b913e5051630f855f21ad04f67ad88791dee1f3c8dd89f5185503863a58734817317bc48b40619ee23ec410f40118dda19d2006c6f901c2004449683511e4e2f1c1bb912f24ce091412a813f001a02e40308d2519d1003600680e106a244bc79382450022114c00880e1001a05142f840dd8c9e43f2030c715050a49e2008c0e107d23c9c00880b9209e49cc38a834f042e2d7a00fc6770cf217e42614011a37e00360088283001900460088257003d008e01e90c68023004432080e100c2008c030800d07d2038409e871b178e3c9c1a78f45022a24b412a8245006a1be46ea80dd1ad2413a09ec06101c2008c070800d002201841a783e91e4e09145e38f45022a24b412a80350df225e406e89130ca211b482786cd1e8a1d1c2ed84970b0616c422d86e71782081c5f0412d86e20f7a030c06104ba0042030c0e1002219fc37c9299028a) (ReplayFast.packedGroup 6 0x244c8840d0016021478784f50512088c8be867480170ebc82781fb016a47140df81b5081a10740058ed31b620a141448e871fc63afa005c00d06ae293482781fb0056126c6dc83b3081a0aec52b8991075e00248e281ab037e02d415c81ff123644640588f4d0a06069c48e8667036a10746b182850dc6002c2188229006e059c76a8db302323b020b3c23d16c24d546fe40b1a1ae02c428384890ca902c629e81b50aa20a14144841d044633ac33a8603006e0a3c05881671dae3a347f18db682cf44c435b87dd1a563ea476e92e91db502c66a78ebb06e63af2004c009051200241cd83af06ae29348e2840d02d900261cd833b238a0d5c52683c50e963e7c1d78a57001a36e415c849b081a0ecc4808167232a44640048205123612fc058810d05be3a2c7708ec31b6a0b1c138439b85620f143a591f686770cec1d781fb050a02d219dd1c506ae29341e2874b075e00346dc82b9081a059c8ca91190012081448d84bf2409059e1e2874b0e5636e43398357057247148bd8d990b0a12fc0b38205123505b605a839b02da45ec25f833a878b0f141f383af081a10dc0fd828901690f1620683e7075e471421b8357149a077419d84bf1b7219ac8b3839e825b07fc07140b5881a0f9c1ab812d01690f0e0f788d087831c3c3f887fb08410efe1f083df0cd62f221dec38308bd0ec61298018875b10a43fa43a98d7a133432d4383846e00621bfc38307990dde3918fc70dfe2d021b8c25f049600d21b3c17711ee05d21adc0f523810d56034809309ce3eaa1a6c2f11cfd0cf602b801686730b7c02b848c866b0034565431d844a003413142f7851621747db42e181d21602145c4df0996221a105c8011f6d06c66e991aa8313266c4cf89a7179e26aa0b3c1df051505561758d50810b13e4358402b875e12ec004c0090c9a00aa039c64b21f900ae039827b0012192c336814d0056021208cd2891f2902161d782030c960ac42bb40738012193413d80090c960ebc3368e0b0056192c33683af11c6080c158815480570a14005400980120ebc25d400980120bdc0158203029900ae015820304ee194c4718289075e194c0fc8dff116e29f43288e0904162edc35b8e0c8057080c142812480130bdc32983af06f206c40b380091116053408c8113022a06d47278e7b051e0e6c20a85790b7a3b8c25292a71c41002617b81b10c8a0a7c1d782f70ca6059c7058cb1036201cc19a82810056194c0b383af082a0554042841301c606240da8081083a0a647a484a51fce002478f87c283130fec32988e3107a3bec32882e082ab16f418e402b99620a041cd802b02aa4a1c0ef8579004a16f42bb86fb1dc61c844e488830eca062219ac28f03630ebc25d8289081a06c2140c6e9050106c61d781b107360ca694391c483630ebc17b865304ee0ca40b38ed51d82356472780ed05e6075c0d8814d03fe06f473d81f101c602b404784dd269a36ca0d8ce4f1ab20de40d88e0b1b5a04246914329875e194c94381df02ee047c2bc85bd02ce0c7677189cb23f100be017801d04c50bf675084ed1d510bde1d9899114ae1952173c4bf0b0d0b86139883d0d2a0f92148c71b05210b3e3828494854f1c542f242438d0234fa0a3d28d08b903261ab90f1221a105c121814706660322121c5f90356180c12180a9052908ae724871b04550a461ad92a885174a1c2bc42818dda1bc44c5425d86ae43c211fcacb04760a0a09ec34f2166443a05ac40d208902ce11f867480af003412e91091f8e22043b1828b00ae09740c380b5016615a44b5813d03f626cc28592130c8a26fa09ec1fb1a5502ce0c38b99169a3f1c43c8ef710f621141f98949027a2e5c34180b3056e08dc17391350c0a10945ca83fb25ae4774353413d9f8e22043b1887b10ae1bf498040b585220a2c198825d1f8e21e477b82bf00ae10740c382a7059e165405a813d07f622343f9915b0b36167c3468b5325ae0a045ae413d9f8e21e477b82e116962d4c09e8e54816b3f1c43c8ef711021d8c43d88570dfa498c78190ed07a208e41b380b50f950b860d7889d25a6253c0ff86f125e608b488242cf80ae2a1a153cfc710f21fb477b887b108a1bf415f818707e6107455e834726322e641678683153202cc15b82a7046e0fec2128604859f3f1c43c8ef711021d8c4a38367172d0a9e7e3887b108a0fcc34180b3056e262411b82e707c244d40d386a717290a4612e8aca850310bc35f4257977e05d41af92d080af194412e818703f6095c140871f163e015c54d89c715921c0c1a38721110221e43f6829107f60dfc387815503fe1a1c19c83f3054e3efc346884916890a9e83491e90ab22e0a148c6870e920fcc14887e480af1d240c382810d0e015c12e91f685230a4414b86e5114d0a4634383f30fca384c14b81bf16850a2e12e8acb26aa0a0e2418a488503095c12e818b030d0976101818684af19440c38b2b040619fc3a4805723ed079e11b8256830f00340c34141828204920c3c12502a708dc2fa91f0824b054c006904f06a6079c0928187021a1bf47e3887b10f2215c77b91f1237a46ec9aa85f5054e08e41ab83eb19e630ac492864117121a44929926322560f4439f81db09d246720f3c18723e24d541538357052a20cc88690f11ea2097400e81e703661b4c2d884bf18a5095e8788f5f1ea1)) (q (ReplayFast.packedGroup 6 0x20c01386ef0dd6032c63b80fb1a76047407e8e9f018e033c06688db1d32032c4618da701f634ec01386eb0de2040c7528c770e7a1dac7de80dd099e3a8c225840b249a398c32b80e510e206dc6f8811700ba00d431582311d06451c74840e5804e031c1638e8300be1b7206ec73d0eda1de401c802701ca031c6938e930142037474181b51cc6017c0db86dd06a220dc6f840fd818e033c06688db1d32032c4618da701f634ec01386eb0de2040c75280e518ee135c07e8e63044e428469381b7057e0b1c6f88e83022e016c3158269087217fc2314227819603ec69d8083004e1bbc3758c77023b05f401284b281fb032c06680cf1186369c0818ea509ae031c46d8e9901f634ec01380dd1a4e03ce07984b281bb009c37786eb0de231dc16180fc8107040c752853d01063a7c06e80fb1a7624fc3b5880b0f3220043bf8ea10aa238bc08e829b1d3a398c5ad8df1060215d42c18fb71d45037607d853d01063a7c0818ea51a760374750803f070d03762a884b28107040c752808309ca138406e8eaa81fb0f6c74840839d4e020c01380fb1a7603f42598185072a3e0c6f840fd810603f469d4205801a054208ec53d023a009a07ec53d004e033c06580cd1186369c39e876b0f3203f4717811d85360f5c73140fd804e0e5408e9099040a340a041c53d004e040c75280cf019a031c74e80f51b4e03ec46d8d3b1d320bcc04181d303ae398c71785511d4203cc39e876b10160f2c974843908163a8a079c17d06ae2efa041cd3b007202340728fe8804f0acc07d8d3b1d4e01cc0818ea50196020c74f80f302fa12cc0c285651be23a842a8802681e7020c74f80fd018e033c03980cd11b63a6407d8d3b02063a9439e8d270ed61dd415f82c7058620044138e831d22405c8778eab0cae19c43c18ea2810703f406380cf00e6033446d8e9901f634ec0418d27057e0b1c1618e831d22017c079408381fa031c0678073019a236c07d8d3b1d4e040c75280cb18ee05f425981851be2009c08985530a9640bc315808281fb040c26c8ea481073a6474180231fb63a4a039c1031d4a3aa403985cf1d4d01ce75480831d4203d46d380fb00e6090c751407381f634ec01c807302063a942718e0102023a6407d8d3b011a01a40818ea509c6039406780cb018e31dc26b80fd1b7a3a7c748844b1bde0bbc2628657044e1f347d787d10ede1e146ee873d00460754717817d00be398c08d8366844f0b0c17780690552451c10c8e83121609c417081d503b2398c08d8e2e81fb135c567844b1d3d01ce755823f011a01a40818ea509c6039406780cb18ee0bd45bb88231042207c3b7877910b6005453380fb0046076474e8e631a76090c71780390e7a3a8c08d807302fa135c0ba92871d3e0e6493e8227121503de29f8ea681e7182c18e40239a76008c74140839d520a0c0798ea308a2020c6d380f70479020e754828301e63a8c22880831a7603f411ece9905ea0bbc11e8eaa8107040c75284e3047e020c41182718ede1c1a079c1031d4a138c13888230ede03cc11fc1011d3103ce17a80f31b4e1c1c11f40f381e634ec75581031d4a02ec05e8e9e84e3040c75280e50a1a133c2658da71d3e03dc74c82f504e10a0e14182b381ea369a041c1031d4a03942888b770d6a020c755428382063a9475484e301ca02341418e2f00ca076442d878d103e20fc28684cf1d46157c2ba85a90a823a9a141c1031d4a3aa427180e5019e033406380fb247234ec74c803900f238043ba84d7104e3a7c5bb827181763aaa121cd3b0072040c75284e313a508fe07d8d3a847b2b3c748416f863a3a4206ec0bb1d41028e6938e93057e0b0c74186291d21020e30f816e80e7028c16183d91d21002e0058083047a0034565807311e20374543831b047e38e4884423f848643f4006823d057e08fc19d4243801a2b2c03988f1047a4d5413840dd81ba0034565823d26aa19244fc4073801a2b2c005808323ee08f4827824321fa193c543831b00e627e421487f9132a107a039c0730487002c04191f7209e1c7c15988850ffe33ba005c23d057e413c005800d1596090c02b88f104e30ef44fc4243866a01cc4fc904f07e6090c89690fc848743f411e823b23ee413c1f982430cfe2a1c0d783bf07f644247d986431a79090e11e82bf157508f612182832212413c138861d150e0c546bc869106e623c438483f30e8a16b44fc841d07920fec11e4373876609c687e91f7209e0ac402b88f113f20064006823708be2b2a121d04f06e60a0c87e91f704e20acc43c8ef7079e057c88483fb1af21bf4446912b0b362a1c88290a3086a090a1c0c64516550ace87e8fc7221109c68fb837321fa0a0c827801702bf06bc15b827081730fe40d783571a220f8c3569309056602e412f8d1702bd0dce32992428677192c4fc4131935e27cc0988a7885a723bc1d142bb802a412a138c89f20e904fe12d835107da06ac94982d3027d090e80a9074847b44ac44a87630fae457c36d838084531bdc12140dba222036c9814199a04607f46fd416d801a2a520b3c43d09a60e2493d80a0823313dc55840b18dfe34dc30340858f4e0662005c18b00130d5c526800d075e00240058203041200ac38d8d69073d002e82782b107662d8c6dc82b9238a413c0ff891b075e07ec05a800d06ae293401582b114ae) (q (ReplayFast.packedGroup 6 0x157c2ba81bd1cc607440ab423f80463cb414d81bd1cc508ce976802d1d4a08962ea8ea884231cf4073909c83f31ad436786c71d323aac17a8f92833f0034385418d9a76008c03d41818a0a038a0bac80b0f3211ec009816082cf009c81340cd8226013c0c680cc8293009c26b813da04e369a09dc36b0e1504c63278f148253003466d40f38a7a150424885011d5102de011893f0eea209c3b8882d0ada0a2c29e80b6817f43646d340b79e4a3a8a05ac93f099610f4719876c8157008c2de89c91d5101be1b1856e80d7150c028c1290e79008e013817d00de34ec75384b3030a077c6f88f830156008c10a83b3163d008e00680231d4a01bc69d84b31d4e06146f88dd11f0602ac013817d03be044c05a81b500d64a6c2ea8ea91cc601446d3803901ce463c5e88e9f02ce0e4c75140b58a5a0832035c0b500d502ae0378d3b09663a9c0c28df11f06008c75280270156144c05f80b7012e2f8205bc0b71d3201bc69d84b303be008c75280ab0a26009c05f88d11d220bbc2ea8ea90b923a9c0c28df11ba214f47c180511b4e039c031817d18ee398c94d82511d461aac1c940bf80463a9405585d51d52172405b8e9900de34ec2598ea7030a37c46e8853d1f06044c0ef80511b4e039c031817d1d3a15244e789d105e602fa055cc77004e05f40118ea500a2369c0378d3b0966077c75381851be202dc74c80f31ba23e0c38d80ab00de34ec75381851be2009c0be84b303be083c0de8e63036a08546e88f830e36044c0288da70072039c0118ea518ee104c1ca842712223f647518f0f1d52059c74f805d17a23604306813c81e7039c35a85190a2a0854715841d0e921cd421b86c311a2151205bc06f1a7612cc0ef80231d4a05f40138c77016e146436586d1041e3c1c10a40b780de34ec25981df00463a940be8027016e144c46f80f3085a231c59b820d001a0fe478440f380463a942ea8ea90b9201bc69d84b31d4e06146f88dd10a7a3e0c08981df00a2369c073806302fa3a742a489cf13a20be405fc0f30b12157c73182511d4502de0378d3b09663a9c0c28df11ba23e0c38d80231d4a05f486080ab939e23fc1b74083801a00ac0bc406f80463a94256806f00463a940be8c2f1be20034098406f80463a940be806f0baa080c0418df10156009c75381811c5e07cc044801d02ee05d469280b709ea0084868901e816f27441fd8b2b15be210459440ab804612b47524083836a008c752806f0baa3aa4753817d0f123a7c61781bd094600347318ea103aa00b4406888b231e1ea40839343072604ec0d0406f80463a940be806f1be212b46174073861e3a42037c17d024e3a9c0c08e2f1e36009c0ef8e2b0dae01440e680b5177d014602881c71be2008c752817d1d4e061469d84ad1bf501468118148804701bc02883d502fa009c037808300e6083405580b7017e1d2c20e8c7700a2408c15f8ecd05ba0b6c74c8f81004501ce0378051204601ca055c06f00a20f5463b802702fa0144037808303f2408c69d80ef0e9610741128ea109c201a416e8ecd1d060b5416d8232810701bc1128ea100d201440be8027041e08440e781dd03c6078420e8e631d523a7404780830156425415f819f1d31020e013817d00de083c039c1df1c5e014469d817f00e501be02881c71be201bc04142339d324ca4748406f80a2071c6f8823300de38bc0c08ea68467080c119423da27210c2119c17d00a237ec0e38df1037e398c085808f036a089475086531d4e3bb406d406f80a205f40e38df1037e398c085808f036a0894750806f0a7a036a09dc57d1d45036e03480271d9e0a6474f8e83087601243bf880d100a3dec3a98465047204ea037cea700a205f46fd86d70ca606fc73181cb044a3a840138c7722223b3c14f86450ca23a7c74c8485063e1adc18c8eab01b61d6c75485d700de1aa2118c7df11b90896028817d044a12946fd422580a205260418073815a37c2028c07300a23a7c0be802709663b3c69d407380a23a7c0398dd1044901ce0a4807303be05f45df817500620074013823104ae18cc106423183be05d4014842d0686231a0a4c0511d3e0524112cdf102fa009c7678083810634ea0a4c2910a7a077c03980511d3e369c0be802718ee01747678227044a026404d8e911d4608c40da820d029210b41a78548846334ec01c80eb19ea34cc3bd8eab1f5202ec9748ea0844f34ec01c805d0a7a1134227844b08921a847518ea10eba3cf2112c05d05221c6c0ef803505a60c1c216800d041a01ac68e8233210d01ce0288e9f02fa009c7678072823b34ac5db411781d632ec050407380a23a7c0068da701d605f463b8d3b054600e4863805f0c161db43bc8ea7096606146f88dd11f063cf468e871b036a4b6c13440519b4e135c0228051022e01cc08e809b1d4610f4230411d9a76135c02280fd017a38043b687790b2e41ca039c0511a76369c4048072822f014469d8e991b4e09c426b877b1036208c4318e930f3e0afc1618e831d563a441128629061e0af475186571e7501466d382270042014474184d7023a0a7c74c8e930f02209c3cf8eab1f5a045a113cda702fa009c044811d894a045e75385651d4103f627284e31d5623ec75440e59b9a3aa206ec4d70885033e006814c819b00340a740738eea1c1a013c02700e5020e0c28ea6804f) (ReplayFast.packedGroup 6 0x3acc1f583d481bb0a7c74c40539d4e3a8c04d804f1be234ec01d80630046009c06e8ea50b9e138c03b876b0ee2202c3cc8817105a1b1471780fd01ee3a7c016856d1d4214f48b193210cae184430f81df1d56038c176931b0b4a014c4a3885a81fb173c751802309f63a8429f856c81ef3a9c06e8ea50b9e34ec2718023009e37c401d80770eea209c286876b0f321b147178771105a334c35a809b00c6009c6f7857503be038c1768a671cc6046c07b846d248a05444858ea1003214fc2b840f79a763a9c752804f1be2008c01d80770ed620e440585cf09c6334c24e8ea10a7e0f2c24085a90b4e11140ed82ce81bb013c6f88d3b0076008c01384f301ba148403b876b1016129c0138ea71d3e00b41c88ea081bb1724753804f1be234ec01d802300ee1dac3b8880b105a037474f802d0ada3a8429e830a81bb015401387ae80ab34ec02f8e830046009c35a86cf0d8e3a6475580ed05ea4d443b987e11f260154191405f8c16129c236401381fa3a6407b8d3b01ba004c02f80230c1621c415f82c302dd03f61498013802603de0278df101fa042471780dd004e063c7674013802634ec0118870802704a469d804f1be203f40848e2f0216398c0f280131d4a03ac020809d0046009c1fe88df00ee1dac3b6880b0ef233d475184fb09fa3a8475480f7079503f6752804f1be2010401180fd027634ea0a8cb27223e11b4792850b00be14f400c85708293127c88f40fd81ba03f475280eb009e37c402080231d46133c72340dd9d4a3a7c011804f1be241cc3bd879301d6376c00980dc8087026c011873d0abe102c2ba80431cc503f625580fc827b138426b81168277136410841299a763a0c0118ec91d31044e89080590896193423940fd88964542079c08d009e37c401180270212076440782ed1235010e0278df1036e042c3b5876d0f4e1de40d0804f1be206dc01381d503a63aa474e84fd11d2231c02140cf8abe3a8205fc44b048902de0278df1021613b4011853f107615d47858e9f014700b49308dda814315f40d040559b4e0afc861405380aa11240508053093e11ba050c02500a90216267846f00b2369a012c449093a12442808ea909ba037c7928ea3112e3a9469d80ef009e37c401d85c90046009c63b8ea700ee2c6c3ba8541104e38bc311861b0a1a009426781fd017d01ce49f8fe50515015674f8ea51d4e17240118055094a3a7c7528f251d4601762658b0c80ab34ec49f80b70eea209c14581431d45013e042805d1d3e013c71780731d4a05247f58d3b0146369c02a8f1880e701cc0278e2f010a3fac0948d3a80e7055c75084f51d4e002c2e480230ee220b40398161092214f42b88085009e38bc0ab8ea1092215340898c77111e04ec092407382ae1284750404f80ba3a7c753800b0046013c08a8e6300e634ec01f80a11d4a06343b5879914860892050c0731a76013c08a8e6302ae3a8402e8e9f004631dc050893f09ca1dac75587990c5a14f414d4073809e0214067808702ae3a840138085006203cc09e404f80ba3a7c042800b004e01cc75485d51d4a05240278d3b014604f2039c0731cc63a9c042802314863cb43b880fd02530214011812880e7019402e8e9f1d4e02140b38ea90a8207640a581951a7601cc75284e3014101ce04283010296065469d800b0aea055c75085c90046009c63b84f512360bb4039815107d246cc2ec8da7011a1cf4073876b1a1248a475184f108a21994755407385da002c2e4802300aa016c6d38e83011a1cf4073876b24523ef4278914f00e63aaa0b3c08503d23ae41848ea30aea059c0a5404f809e08120b3c05d1d3e002c2e485d5032a3a9417b8d3a829705340a5805b1e4d055e0138085204e369c0ab8ea508ee002c0cf8e2f02ce175417e419f82ae3a94753805d1d3e021400580231fd634ec39e876b101600b41124167810a3a9c02e8e9f00161724011854320fe2044796882d053615c47318125022a067a0abcea700ba3a7c042800b0b9213840a480eb0142143469d8823019a3ea49768e2e81fb34ec0ca80ce80bb03f475081611d4e0174042800b0b92008c0b38d3b02ae369c39e84730ee220b430581250ae214f42a18dd11c5d059e0b08085019e021c95c4161810a003441b41298e7a059c6d340fd82c2021409440a380461cf43ba88270eda1de4073800b0b92143427284df1d563a8c04d80a301fa3a620b0c085004e04f4224849d01e7044c71781151cc607440838ea7004603cc0b08f2d0ee23cc439e8d3a82af009c04290268143021400585c90046052449f8fe5110d021604281c71b4d010e74880431d3102160ab8d3b0072028474f805d036a002c01181fd037a072473180851c5e044c7c18dd10a7a4a6c1198ea5044e08442678ea30136157c99c9043029e09845e6423383fa039c03185c9004617547858ea91d460144128857d1d420bb445684f5118102160428d3b00461dac39e415781423a7c005802703fa3b3a087ceab05ea3a62050c00b014203ac0738ea51a76013c0fe8f4881433a9c0da80a11c5e06f4087800b004642844c38ea51d4613cc2ea8f831ba21c6c93e929b0abe155a087c0cd1a7502860ab85431d4206f4731810f03a201140da84db01421ddc3d381a10aea157c2bd8ea282af002c02281b5004608fc408877d0466028475084d31d46))))) (q (q (q (ReplayFast.packedGroup 6 0x369c04a81bf251e398c752810b01de010403b8e9f0ed611343a782190069014e75381b5004e45bc09885bd002602fc2bc404d9d423a9c29f8ea9005614f400081df18ee013402981fb02f24a1c14085790155014e29e802b1d423a9c29f8ea9009a00040ef803700a64cbc8a1858d1d4e14fc754853d0b79014e00081df004e14f40158ea11d4e14fc754804d042a34ec0278df1007606d401b8ea3088201a4049802302d2014c0358da7012a06fc731810b251e3a9425780ef089a01dc304803480d700040ef806a80a73a84753853f1d5206d429e800103be014c6d3806ba51e004a029cea11d4e14fc754853d006e06fc2c685bc809b06d400081df03fa17542eb8177002612bc0188da70fbe11ca015c1b50a7a00040ef8ea1009e009c0c7817902ee4504014801d0062022401586d70ca63a9c29f8ea90bae1e8402680130462369a026cea70002077c0bb8107006e3a8c750844100d2024c0278df100463a7c0248ddb0f2a0cfc4e289a10eae19347418239140900067508e2f0e22000471780371d463a84974804f1be2042401b8ea30882139c0118027101a204440c8f2d09723adc14d8b5b1d52398c74e809711720f646a5404183c600dc75184e7004624fc077876b0eea38dc40088270f063edc66b868f0aea16fc7554001809e37c47178109006e3a8c75084e70046000475280531d3e134c6d3804d1a76010475481e30baa01ac29e928e80d7012483f8811102a3cb43ba841b250501360278df1021200dc75184e700460134811862f036a398c75381d10a86376c0ba878e80a738bc0008ea51d42009c0518da700d634ec25480af1d52076402980e901b902be2ea91e880a701ac69d8ea70a8612a40278df1021200dc75184e700d2024c01180272506203c3ce829f00a63a642918de509f23aaa035c0371d46008c0358ea6814738bc0008ea5006e3a8c75084e7009e37c40118c7721b606fc73181d101463a640578d3b007603b4753854300ee05d43b540afa1b6072c25481990d9a147a051d0db0396016485684312126176428f92690952066a000c04f1be2042401b8ea31d42110403480930046009c26784cb1b4e3a7c02c8631218618bc0da8e6303a2028c0788e9905a20b5c7538e911d06150c000821d20d5028e0e8804f1be2042475080371d46028c3cd879d0f520d540d082ed0afa3aa40f188c30a0a3aac17a82fb1d320b4474840a383a2013c6f88ea100461c44941407f89ea01fc68d906880ff0594057406fa046369a029c6cf0d8e043a021c8191f6e15d42de40419d6e151c3d1881520fd00de0208da700a60134037803702923a7a01bc07f036a01bc22884fb0086398c01b8ea903aa013c6f8810b0046376c13c878e80ff01046d38053009a009c7c6406f8082369c029804d004e3e3401b8ea91d4e3a840278df10086398c08580411b4e008c0da80a302263a7a029c0371d52010c73180411b4e3a9c258802718ee34ec02980e501da3a9474c84f300fe422c750806f036a072c05b90930b6901be29f802321b6049474f806f005900de06080cf0afe010c0208da7009e37c4013803700923a7c86192350fd6227a060c04f1be2010c731810b0082369c011802701821eac3b7879301e604dc74f81b521b103ce0f1802709fa013c6f880431cc6042c0208da70136008c6ed81b5204634ec49f8ea501f21754847832f0a4903060f18027045a033c2ba804f1be2010c731810b0082369c04d8023034a068c06081d103a606d47178e9d11720c1c2078eab1d3203e479082131d4a34ec2e486b719a5033e27e8027045a131c32b804f1be201046d384fd1bde3a7c0248bc70086398c085809b0046009c17682b91d22033c09b878f1f7a423407e82ab1d3a086410e82bf11723a0c96f90d2819f01046d38027036a3e340109306808701046d3802701e63aa402181b51d7200747c6404380863a9475380f31d5213f42c18def1d3e013c6f8802301ee38bc0848ddb0f1e202c97680ce81fb195c17682b9055a3a4207bc0f31d5201046d381bf25cd03ce0208da7037e01046d384b100863a9481180e59a7603bc02940438082369c258802718ee13cc0218ea901ca06d48118f8d202234ec029802101da131474c868308620b642ec913681cb31dc01380411b4e010c75484f3096203948118f8d2022470469d80530042049407684c5142a3a641f58683231a11d468a40e5808202fe0df8da68087160c0f4840b0ebe4b8401085f9038a3e4434190f30ba63f0a020cea7009e37c40208d3b01ce010c73181b7071d010e0208d3b00463a9c0218ea10e7a1dc4416876d100a1dac40584b101fa3aa40278df10b0604a47858f1d1d3e14f421d907f203a15bc23284ef0161010e258804101fa3aa469d8451008501060138c77008203dc02084fb1d4e013c6f88ea5002606d40db8e63023638bc07280eb09c61504079404180823a7c05f812880833a84753815102ae38bc2a1804f1be2008c21d813b008204a4754907f1e2e13bc3638eaa82af008c0c789ae82a312b40944041808220344088805105a174209dc6c51e5e00b2094c04f1be206e4009411ba5ce3c8488b8f1a81ef128c07b40fd9a76039c02940f788a213ec79991231e4a458c2af85230a4233942f9856107b64a6a03fc02718ee128422884fb00fe14843a38e45222a) (ReplayFast.packedGroup 6 0x2d42c881fd136502d60fe90c8809b02d44b480b5016e1784595804d22a502de05a800d00161c7c3368a79016e082400b40b786f2015205ac0b50c9a341205ac12523760d4c11b91ce815f04540de814a8157003454940a58716029445740a388521fe475a4097801a0f32044c401234a4962042c23700a101967e3869124c622042cb87f3249e0bcc2cc876300ca1ae2014c029027d01fe0758cf480ef002411540738dc609b2038c5f3024501be022813c80db14cc3a185aa804f0d5c013833680ab2abc590864b00aa01bc1ab86f711660fb494b806d162e01c42c88b35035e095437480b880e32c5c1ab924509262412036c357116600641d8824700d901be5908aaf00aa192c037807104a6006449140718c9218ec3548359124600641bb8237052e472443d8ed91b6e1f9c26d8369037227c2037cb2100de091c00c8b2880df01bc1d88b2880df0d5c036c493114101ae01e8305069901563258b290032094c12c8247003208dc42585ed0dee0d5c0e08649164e2c6c38080091466015456f406581e2138c15d40598e1a1a5402c405d90a204ca02cc40114c50156391887b11021f543b18053859201c4918405186620fc420e83b3238a264452b840d075e088c21b8b430e9606fc07a81dd041e01b4086817d1ea21aa415f856b1d1a3b1476b82f311120a3c6ad404f91c6061c6d4404d846e0492021c00900ad01062088be1002d00de0d7869107a21cfc15284b111360f8a018c6850dee396a015c6a725ad009e2f681050496097c42784c1006900961f382af081e0f82011c0091529007637f82e90c31004e0769147007a40ca000c001003a004c24e8e9e8027013c6f88023002634ec01b8ea30002007401d80b509423a9200ec025003a3a7c0098001006e3a8c0278023004e26bc0cd85550056134c6d38031099641a475240318bca07f4594835b024900ae0128023009e00746f88e9f135e004c0cd816b1b3a00dc751802b1d5213a421e8d3b00761184401880910021dd425b83890e7a15d47318e971b4d00ae01280130002013c0118551033626ba012c02b1d4a009475481e30baa4a3a012c04f1be2004c69d803b004601ec58d80371d4613a40208001004a1244018801d1d3e10f4011876b100212dc1c485750b46398c0ee81b3071a07f44d8404180563a9400080250922008400e8e9f006e3a8c0138c7709a601fc6d3402b806e3a8c00e8e9f002634ec011893f00e61dac3b685c91002010c7db89ff1d51009600e8e9f002634ec00080371d46008c27a85011d4a3aa449f807316361dac2ce820a803b013c6f880131a7600ec00080371d46008c224801d0a7a3f042488ea509ba14040778ea91d4e173c03b8775104e0214286401d804a007475280371d4600042248ea700563aa42e78085162100ae00e8ea500262c6c0008449006e3a8c02780230aa2066c04289ac804b17240098d3b003a3a9401b8ea3000202ec75584eb009e37c401d8023004a1ad466940258056007400080bb1d56004c01284491a4a123c40e846d0a6200642b5402b803a3a9400080bb1d56112401b8ea30922343c6b48d25010a20742368019028a18dc22a8b70803b004c000802709ea015429140138002338c00084a51d3e00dc751801300ba3a92009c0010946315400084a309ea00dc0278df10046004c00e8e2f03be063c78d907d1bf635a46d3899922f606dc731401d80263a9c74f800109460a64741806f009e37c40848065006e3a8c21e8049012600ac3ac87530fc21e6c00e402b806e3a8c21e84d3009e37c4024804108ce0424011823902721e3c01587968083013c6f88807100600ae3f08799003b1b1475481f91e2d004e00084a3004e004c0fe906880273a7c00084a3006e3a8c0118dfb1b4e134c4d940018002004c00e84ad02ad007669d804f1be200ec00e80371d463a84011812e8027007475080371d46013c6f880231d4a4ba440a87750026375c69d4013806e3a8c00e8ea10056004c0fe804f008237c2009c02b036a004c6d381bf03963a940008c77009a03bc0788d3b1d321ef411e86d6809b0004011804f1be200dc751801d1d424ba440a87751b1e34ec0c7802b008306d40098da7037e398c0858ea50126036a015c01d1d4200dc75180230056172475383ab25d100ae00e8001006e3a8c7508023004e3c6c69d8ea700a2369c9748811105a15bc8e08124803b00040ef8ea10a7a3a9c29f8ea9005600749478ea4803b3a847538001003a00ac78d8d3b009e37c401d853f1d5214f401b8ea3004601040778e9f00ee1db43bc80532286398c5c0804c80a73a847538001003a00ac78d8d3b0046013c6f8803b01de01dc3b5876d0ef2200429f8ea90a7a010474f802703be083c0b4804d0002077c75080371d46013c6f88b81099e398c99b878a80573a84753853f1d52007429e8001006e3a8c27385c90baa3a940298d3b031e00aa029c0371d46013c6f88023007603bc03980771d3e1dd4413850d099e01363188da68057077c013820d065205e200ec02b1a7606d429e80011d423a9c29f8ea9009a00747ce81fd0002077c750806b251e369c752805900823a7a026cea11d4e14fc754802b1a7614f400081df009a014c0fe8179054e19b2029c00103be014c000811f009e37c401d81b503be00dc7518ea1088201a4049802300d6)) (q (ReplayFast.packedGroup 6 0x4d42c88b1b00da2c7209ac401078101963278b26800f00340038a78803301341a04007965200640038b21165605042fa935514661bf411b8b21067a03bc440876310f6215c4228b251b1a2c3498084d1164e24ec87140079652006400580070bfe0ef402a40078c922c9c00688d9152a01944f0800715010196101800d0762288c54a8649164e29c418d81350c7629fa029c69102650066594896b00120064594896b06ae03bc44287ff001a2c8407c8a7926aa17d40f38a3280332ca40068137027600643248b26803303bc440876310f61f540328019046e014c09c413b826e0de42ff8055165200341d88a228273002453841378c9204dc593813916522abc18d87030e4622143ff8d35165504e6594800d155e006411b825308be288a09bcb29001a2abc09b887b0fce04e400c823721aa09d209ccaaf003208dc86a8a7114ee08a46864137925e2ca2099c85911263f22098c0e9058e0c82097c28d196104a61c2826282470d7468c412181ee296a08fd1f3170e10a4690411b8c2a000208acba3173e48cc5d04113852e0492082c401206103e60828aef0c7646f40058aed15c601cc0878af501de22043b1887b10ae03e40828aef15e608bc573870102262bc49808380822703748fe815f15d103760828aef0c86044c5768a2d15ea4d5406e4113820a18ec577410582262bb40828115145a0034539811315da0194039411582262bb408a83b115e90456089864b15d9044e57b807301f22bcc0868af5021f194c56f410d8d2a177c1bc80ef003a45fc24591eb0fe622041a688530ec61f0473b921309c203c404741058c962bd2039c07315bd03f6378912880e719343298af515da2bdc039864515dd01ce07c8af3154e1c0c39188791dee22043b18903242645d48ad848b09c603c40ed8407001a01cc8f68a7281f3194456f40f784f6475c943935a81df3f1c07787230e022e0a077c7230dfe3f1c5d78fc701ee1c9c7e38b2b01de48f207bd1ff1f8e35ac59540f38e461bfc7e38bae81df05c478088aa80cb4d541bc864d00a9001e003806481d7001c29440e5800e1e1a00ac0070029038600392288127001c7f44091800e344a047c0071a0d0236003874e8117001c42d4085800e3eaa039c0071edd009e0138cb080e31414090404780722daa021caa114be4d545ea4033801a47ca018c031058a0b1c643403198ba0b0c62f4027801e30da011c61f0ca9007e7e7836d208d001e038800710f600c2003c007006201c2003c929000e1f9c3ea802300e2022c4a68019046e0214464800d11c2435401388f2800f21e477b87d5000e01c404680910066061c4798967230a1a3400f88c920ae03ba00fc023000e107434182b71312057c00f4033910a1ffc00380eb0b3233bc45e402392ae01c401190ed10b221f4018cfc712cd008e011897b006219244c6403180e2008c4bd8019000e263c7e3887b0faa023404882cb04a6234a011c0710046216443e8fc70e461c9c37f804d12a624dc2c889710b2a011c4bb40238046254c01880f70c76260a018c02312a600c431b894c806301c4003841d002e008c4a9808b012602444be89350dee17ac00c82370cc21b642c8896f06ae36648a4804d049a45e44734023812602442f18660800f01c4003802300e2241c0188057000e18ec0388fc7130500c6003890700e21c8c37f899112a5008e3038952800f241c43d8857000e008c0188071129a295c02b403180e225f40218d728047003443d88570fce008c018807111ce038447e40238012295c473898d004608dc049809123320d92003c907000e21ec039803300e2015c43c8ef7011e23e44bd89830e060adc07983fb01ca25cc2ca893081e71cec8ad868d26b2254a070c38321a9023e03883b100e500ce1f8807100ae215c04980910cbe260c2d6874b006501ce038805710f6215c049809100e6197c4c18071003208dc42b80910126197c46b87d5010b023404882cc80e701c402b8073119e415437b88c50b2a0f4c466407390f61f54048808d059a08dc0388057024a00644988595040625ca011c01900e1001e038887b10ae241c07090ed000e4d540068022800f241c43d884501c2215c87680f3000e01c40048a95010a17d2003c08b011e024c04686f9050e0e9c1a79285000e092411b91350c0a254c2ee87190de603e473c8daf038601ca07cc7190df247545c8803481e701c402188d281c303e407e80f90dee0f9c00480f320aa04140708974820b00240ad40f390f61f54038808d012203ca07ec071012212d431d895281f300244bd898301ef01c40498091229a3f1a079c3830599007e1a1801e81df0034470407181de258a019c9770b2a24da015c0a70152057c0d381ab056e3d44015803300e2051a077c653122903ae2c8894081cb476c37290f081bb003453940d7987230d435b8c3a819f053406740998132026c06980d5143500ce01986830bf60ad406b40db806a1b749a940d78cee217c33d40cf809e030661b8734817f078c0c040bb8c962c8205cc6530a5902de104800a816b080c005404d801601340fe800b016a01347e58d77161e1bf47e388791dee02dc50286491ace44ac10183fb079e005a05bcb0f1f8e22043b1887b10ae1bf438f866d1f9617844ea84d101ae42e4242863f19f502d6026800b016a2d945ba40b58ace) (q (ReplayFast.packedGroup 6 0xb463684a7094233140348041025e3202020c03d006e328496e876b1016333421d876f01da018c36f86e305e201ac06c809106f2337c083907919ba155c2769251010a41fc0ae8c44805b039c003803f0046010408084a7009601c403d8075006e1cc439782e310163e24046805f0dea310c0498c7918e640740168013058214f46418657090617540268a60811b316c7388c5c80bf326c63a8c990876017a038c023000e00fc07380410202129c025807100f7040c474407180e201d63b592dd00f501c618884a71016023403a8c8b191a4074016843b266614f4648847d191e07bc277809b116e01c4649408d98ce3194999802d18d231bc04d88ba80eb202c7de8063006e087403a8c9b193210ec80e808d0a7a150c0838c3d072e4942020c0070942002c011803f000e039c2538611009603a41fd85090dc21cbc28d80bb03de234433b8ef102320bb4020872f0dc219dc01b873105c6184437a856b194a31c464982c11b8a170453440bb800e146c073803f006e1b8436f86f50e5e1b8c2ab8ef103c223a445b8677062202ec02680ed0ad63292074c61120c5039e00384a101ce303c60a86e10dbe1bd439786e309e613e427b8c110cea305c2ab8587009a14fc39240e7800e12842538023007e19148318c19021e03961468c08812700dc64d8c4318f500fe032803e80f700dc03c807b01ce06140568c3480d3184401b8c1519423334253803d01da331403c843b0ed6202c7c4847d09de337c3108c8100bf086c701403f807e3bc4005872b0dbe008c01b86f70dea1b8c32a84a10696155c025806900be03946378ca3199e0bcc04981cf03ae074c45b8c4718ae450c4c09286812700dc65180ed00f21dbc049835509de33546708e430d5204dc64840e5806e076c0748c991986331407682f309da14fc072405f806e325c02f80ed219d03a601b81db01d2328466680ed05e613b404940e983b6018c01b80e900f21dac405802d1936319c17981351a1233446648e430d52323409bc657002503a601b80ed01ce326c056853f001e30d2034c037180e30346058c15181e305c179853f00d213b401681db001e3ea40428bfb01d202b45fc413583b613c4049410f981a303c60080d91805039e01b80ed01ce309205dc6a900461b7c37a86e3094e1284025855700f21dac40580bb0ad601346668f6d190102ee6688cdf198e00b4670405f996e32e465e802d197d012e05d8c0d0096300201fc5d50015008e14b802300be32a2011cc0900460a14000803f02031284003403f806e32540768cb51eda32aa011c037050a008c36f86e5192a30240008cab01da00fc21d800725ba19143b5876d1962202c0168cb320f20e7465381011c86322472c8e9b06f6041c61f81ed02f614f47c18026820332c46048037192a03b43718cad12c214f42a18c3f2286163478e40238dee1bd42508022806f00dc00340bb807e00f463240379de202ec087817d006e1b7c3728731053a1944043864505120a4c604800118c2086c01e807b0ed63e240808ca7200a064c61f914307bd040608086e1118e184c85d83790da639fc35482ff196902ee087820903ea1b7c216843302fa00dc37286e3194e049c6048289052640140008c61043600f403d876b1f12064c61f91430af216f405d8cb2824f063c2528195187e32ac6588543004d043e01b83170dea0a7c14e86510c8a3024658810f090a25644e2848b161d043e398872b0e5e060c0c28c3f1ba20302067c6e305cd02ee37b86f50671028e37b87310e561bd439786f9019d00de01b80658c8a001a01bc065006e002a036c6a90ad632d2032c6e50e620c1c18183dc806f1bd437b80590526019401b865526c601b478940658dea1bdc02c829d0caa14f439886f906560194013814d00163c241be406580ca0a4c0fd812480cb0164149829d06560cc405b86f70dea1954398872b0e5e1be463088d500ca14f4093802680cb0304032814c80db0ccc193832c80cb0df4005405d819a009a02cc651000d01566018c0f0c2a306201bc7310e5e04440d44007806e190c003403796462cac02a8a33006e001c1f5918d0015015602c8065164e1a5402e806d006e001c85e805d00ca2c9c02c8aa506ae001c38a8055076e08ec0b9406d875a015202ec037000e42f40068a710e0a01640328b270d2a0c6c90e83fb14d60d5c02e80a3164101760038715164e1a543829231076e21ac02e839c80b301640518b21001a001c92f806c80cb193c0034059800e0164032406d817229c201bc00700ca00340368037000e0edc1538274806f14b40368a710e5a29ac01b8a950d06288c5408a770636389453d85990b361afc4f0403780da29ac2968a710e661cb401b8b210b5a288c18d91e700da2a0201bc06d14d614b40368a711502496444888570e6629dc53d8599006e2782051c64b000d01b600380bb000e0194036810f147214b40518ae0821f14b40878add000e0194087806d14620eb40878695000e190c589410f800e0194044859500da001c08783b70c8604d409b8695075904de00382a7167104d600382a71469043e0368a33063608ec71c8aae811314b456f406d801601b45c7800680db1ccc0038475164e1a0c296806d155a2c6458a808915b901b603681fd116501b659589af0e66001c23a8aaf0a5a001c0878347000e) (ReplayFast.packedGroup 6 0xf401b8023007e16dc0038041000a1bdc36f86e50df20a8c322804b195e000435b82f1196a016c01d876b0eda1e643bc8055196641e41ce80a3036a01347d281c7005e309c15f933c809b1cc4395872f0182017c026892080ab138c02a405f80021b7c3728c3f074204240bf90c5194e07847fe403b804600fc01b85b70e621cac397870700f2309c01d80ad0181016e01b87310e561cbc20e843720f232cc27180550ed61f6438380790642309c01d82bf10da030202ac06314ce022c62881d9015e30fc943804d8a7a009a025c0370b6e018c37b87310e561be4371817d00fa1dac3b987e10096107421b81fb03ea32bc00086b705e232d4190907900aa0afc6598587005e138c0d98a6718a1012e07c876b1f7a0c6c18c8caf00021adc65a800b040e07dc676891d22aa3222023c6f9029a3e0c0e38c1d032630a2022c6f91842017c619403d806e008c01f85b7008200140228047007201e45b58dc50eea31fc06188271ffd00e601d8039007a30c40568c1e808f1fdc37c8a970dee011a022c2970089012601c8d910e0d011637c8a97006e008c01f85b7000e010400282a3046e191400082f1008a05f403e876b1f121fdc22f826b01e63d8411040458df22a5c37b87310e561cbc02280c100761fdc5b5804797722f3c5d140458dee1be402d814f029a00bc0e382bf008e309a01fc04b17f601940258bfb007e30340118c130df205340228c1909ca013426b8060808b008c6098005007e3034024804b17f61be40a68045182e302400386df0dca1bd40338c15090a04743228551040641e41d2886080cf008c609803f181a01240258bfb0df205340da8c0f00de01860e38bf8809b30240258bfb009201040028c0305e2008c60980f10dee1f8c28782bf1046209400f87c10fc23004192834d083a0de44304045836a138c0e38bf909ae011408b404b800e008c026864500950136676800a8097012401f800700461b8437a872f182a12bc0078bb70a7a013499080b2809300fc606806917f6012402580231826018460884cb087a0014601806718120a5c0c88c0117fa086c08480ea80d3012c032c1971811012e0118c13007e30340308c11099610f40028c0318120a5c0258c0100d201945fd40698436019c37c8a83136604ac07540658046304c01f8c0d1822132c21e804101e21be40a680ad036a110c5fc4061800e008c3228b01006e0014151803f00c2305425793210a7a01a2030c06d000e01040118c130c8a1adc60c8e43180a2c0460082c1006e0014151803f180621841bc806500c101b65808c01000e01040118c130c8a1adc60c8e43180a00fc078841d0f92019632b9163095d015601b87310e5620bc21b403f9602145c0208005000e1bd424e8c15181e00fc02a806500da01ec29e854300ea12145fe831b03be020c888407b982a003c0568bfa80eb00dc39886f50e5e14f42a1853f26062ff460b80f503be01c648e82e280db305401b80051802300c02086df0e621bd439786e305d62fe4163854f26060d3429e83790ac6332a032c005000e00dc24e8c0f054630540328069801e065c5fd4065982a150c0c88bfc807f001c002849d181e300c600821b008231041ba87c717f2205401f4041804600dc64f8c070b6e01043b58f89000a31d437b87310dea1cbc37c806500d201b464a8197138a01c462f821b0016080c43081c706f20bac1378ff107720622038c037052e3252036c0690df2053401b8197192901a60118037193e301c0028c750b6e019437b87310dea1cbc37c8c3500d201c40368da911c626849aa8c95052e0552038c037184a01043b687790ede1bdc39881b5039a21c4850807f1932327422585e91a72328c01884e3011e0f6464b406d80ea01c401b8c350046327c60385b700821dac3cc86f700da061c5d38abf192a06441e38ca1187a03e43628aa280db00dc0118c9f180e16dc03280410ee220b437a807a80d300dc0118c9f180e16dc003806500821dc441686f500d201b403a807b942a165c01b8573194101b6036807583fa002a038c037076a3252036c03702263252034c037186a019437a86f9138a01a4139883d091619141f24069806e30d401d80410eda3dec3b581b500d2367c61e4069806e30d403492870a7a003c6504069836a00dc64a8c350f4e313c08580f5014a422464b406580821db43bc803700ca30d40c28ca080cb05f401b86f70df2463c0a681b500ca30948398bcd193101960be86f900bf071c0a64041806e1bdc37c80bd193201e403e803b02fa30d48c78bcc800b008c002828d195d00161468285006e008c07285b700ca00147758c9518c232240208013196a007632b86a8800b099401b8277192a318485f8775104e017c00282c11912002c2e48b77196a149c36484dd042e32b2002d0bf0eea209c3b687b70ed6202c01e8037192a00146e280c31ffd001601e8037192a1b8439786b7196a001429386c90a0632b46558fef003a02c42f3824080bf1bdc37a865518c242fc3b58801101600dc64a82770dc21cac397805f0cae11c43fb86b7196a149c36485030a0a033c6568cab19661e0c9748ca90a7a0d2c16f405f8dea01b2020c03d0df21adc54b82f50dee371411d8ba2807f172c9998c10805b00dc0188c25183e0b0461140238046001c289800a8047039c003803f0046)))) (q (q (ReplayFast.packedGroup 6 0xc4a01dc0011a7d00e60008e6a806f00041724033800209f2018c001253100be00087348057000437940279f8e087c3914003801a000400a802b0dfa14b4044800b030e005c017802714da23d47358002805f00ac4a88088805700542968187002e2a6c5ac93550b2200ac52a402d801607f40c3402b82be0022001c0030be9009e0ac8a6c80470414442401f88be14743b040158a5a003400a8005157d00565768a91002e00541f6800100162afc5d38a4b05ca1c0c200923f1745005600080170036002c55f8e6b0e06000c22f4013801a2a42004c0070ca60022007c653000d00268ff85f1001e00245e78032801300243248b86801f291c000800f001239ac00540098be200541d8801f0012003454e40098be247fc37e8009003e004c00b80ef11021d8c43d88570046003455093011509008e00f801302d9007e6dd80131716002400985f1002e03bc43e800f002a0fe48ff86fd003e498c18f8b87002a17c400991ff24c61bf4004801701de21e477b912b11021d8c923921f03b6138c15f887b10ae17d411c930107a224ac68f401f95fa2bfc3488357026500562f88013002a008c013801f14ba47fc0159262803f17c4004935515fa007c5e94027804e47fc00980150be200bc0169262805f17c4004801701de22143ff887b0faa003c57f8a5d244a0b241f68357227900b62f886fd0012004c00b80ef10f61f9c011801510f23bdc42b800f00560c6c57f836522560fb41ab86d907f626141ee402b8be21bf4004801701de21e477b88810ec621ec42b800f145e232c52e8319063e44ac923921f07da0d5c1fd840509c617340708cf325a214f40904027870617c2011c0150be20024009800d14ea2a54513801f8636498c8ff4015802a003455040158be20d840218383001217c40098bdb002e03bc43c8ef710f6215c3f3800f06ca0d141f6801517b233cc8ff40158be20d8431d8042800708dc00140139b76002490185f1002600549aa91ff1f8e22043b18885001e041400f8a2b1196043452d835700461fcc35c924f0d760fec201840501e2138c2e692d101c214f407b4023800217cc38c83570de609ec3468635004e0fec011888c804f0d5c38c827b074a4b442a680f680471bf439b90f8803f007c00783f90d06044406485f123fe003c1fc801f0d06044437e800900073d441278002802b17c48ff8fc710f23bdc006800914ea008c0138a6f20da39d43468014804f47fc011800d11ca03240074023800200240068a750be23f1c44287ff11021d8c37e800f144e0c6c0b1923f246234d454f83fb0d1a29bc2f9827b06ae1c641f686f30c6a40141d2854d0189004e8ff801d12da17c40078fc7110a008c0648012804717c47e388850ffe002457e8eb514b1007e11b801d001a17c454685f5170d00763268006802b4b5c54f401395a2002457e810523fd00262f891ff002a00247e3887b108a004c02b8051046e34bc5c54015802a002600485f100ae004e0098b86802b3a140074013801e004c114800a8027003c10185f1001e0ec40c5400f969616645044005801a061c092823708be27a2001c017056e1a0c1f583e1052a00ac09240018002003c0668001000e021c00280030dbe1bd437182a1094a19141478cb519561574009400f8002001c043800500061bd4007853d05421294322828f196a32ac009c11b12b1003e00082a1004d001600082a11961000e00082a10016001c0018037192a1a3400087310e561bd439784a51666176c07d8127123a166c64480050532318417182c114a500160008cb10dbe1b8c9278b0f15ca01742ae4003800212b427c800101fe01642914001800e194400580050002000c1da80230dee07f4676859b001e061c5d38aa3157d003e020803d004600fc000800302fa00142e486f5001e1adc67681f7040e0c6c01b85b700fa1dc44168a530ae600dc398872f19be0a5c038400f806e16dc03e8771105a15cc66c40058002000c1e380f88007000401f8041000a008c37a86f9000631fc0098c39029a003c0da81c718d633fc61640138082008c002800318fe000401f86f70dea1be414b8c6b00d60de404b80b5009d003e01b85b70dee1be40a6801f036a071c15f80491859000e0038645008200f435b8001006e008c01f85b700c6001437a8297007201e43b587731f121f840018c8518e20bc410d806b06f2025c778841d085604c46608047002a3e2c06b8ce11892078c041853d001e337a001c0370b6e01e43b687790ed61e9c37c800318b6004c0228c331f9a06d40a6401398b61e9401681b51f9a308407a81bf189a042c0178c73003a004a017c30f1c8602fc63e8c8303aa0282016c6f70dea1be46d488e301620f92001c0370b6e01e43b987e10ed6018c37b86f50df20bc4017802d0006307c61880311b52238c8f583e4806303d404a8f890f4e06d40df8c4b021600c462e830f1c8602fc6348c6f03aa3422018c6f51ee242241bc8c630856025a001c2f1006e16dc37a806b06f2025c20e8321057e02d437b86f50df2013c001402d85e201e43b987e10eda1de437a802d00d604c41bc841d012d00b661881b9013a027c03f803b005900be03c876d0ef21dac7c480370dea1be40a681b5005e33fc04f803100fe00ee7218c68805f1be40a681c70dea307c10d806b06f2025c21580468003) (ReplayFast.packedGroup 5 0x14c03585ad004a13f403186f1085e0f7a012c06b0406014c01281ff22ae015402b85c2808b080c022406b80a60fb4004800d0026026c37684570d12036c1b88d170c1d0026029800880d3014403140678b22014a032c20301720122002c71b000900262c5800880c716340044061897e002202fc4c10011017625e800880b716c400440598b66002202bc5b9001101562dd800880a706bc00440518a720022027c53b001101162ba80448007000c8fd404d80062e92025c0031759012600191be808f000c2b5404580062d8a020c00315e900fe0018b56807b000c5d9402d80062b1a015c00314a5009e0018a688047000c585401f80062fda00ec00316e500660018bba802f000c5db4015a56a038a009c589001100360d68008800b0d5c015400380060ec400e400380062e9c37e800b000a007401e800d01de009a006c0031746006407c8885020a2afc01683fb079e2e1a002c0190006003407c8015003a004c6d48005141a2afc07790f91ec621ec44283fb06921ecc3f387ff1c2a0da4211819d0b321ee40dd4015803a0ec400b801d00060054011803d0015005e05b8003003a0ec45d3801315da19440118abf003e005a011c003174600b41ab8022805b03bc43c8ef700062e9c37e801d22561fcc2e38ba10d1a4b5c5cf402381de21ec42b8003003a0fec87891d718360a9408a401d803a000c5d386fd00322bb40168abf00461c8a016c0031a0a000c00c8aed174e2104077887b001a0fec1e7811e8033002c10180031a09004e11a800d1536002c0068019076228940098a97005a2a54931831b040603e2016c00d00262a5c00c83b1144a08a406e831b091618ec0554019801a000c5484013800619240094003805a00640c3800300160cf401c805700e62acc5aa8b5920da1a5434692d716a100b600c818700060cf400580390d0602640228040803300640168b5516b204345a886fd01de21f400183eb06ae014c5a9825d12b64b5a016c18701de22143ff859100120ac41e790f501f1006600680030d0e002c0188153000604941fc8687007e002a001c00300ae0ebc005820900ed000e0058187000626d40244003830e006c00c8003005a0034077887b0bfe047a016c1af079e21d420b88c08007061c00d83ed003200b42ff80030f8a012c0d78047077616cc89486f10dba3d540408d170f42050c257404b8e4621ec2ff800d023d01260068009109a4d548f94047835e21d483a82b91181007e37e8401003d01160d782b702be253c0ff82670821010e348841f243a1fe43fe86d510ae1d8c1d440418b220022003c4af000d000600081b0807f000488a403d8002)) (q (ReplayFast.packedGroup 4 0xfb400080df00b6004c00486f10962018427d84ff07be44a401e8b6707f600cc0258047241a009c00f827f004500161f6802f0002062c003800500c2002403185050021001e1f692f307c60f843778830800b00943a680050012078c81040058002062c012801d07da048c01480cb0206001c36086dd006a340c843800d009e19cc00281ea800f0fb468b87bd21a2001a014c0e3045a07844848012804b07c4096401d80a2017c03140018002000c029401586fe2e32000c0030016080c00d83ed005200540e681fd003a0024006801317a23e9444586e90de20a540009163000d0076005820300360fb401281f30402016c00e8be101fa018a012c3ed07c20f7c15786f11182016c00940158016080c00d83ed0152029c012805b0072016400a40398016080c00d80a9004a016c05383ed03de00745f0806910ed0096006801300a2036a00ec4b10016080c00d8025007201341f6889f00b6493435781ef007a458c5f083c308b2038c2f09129008a0c44375801f003a18d4023917709aa1d02014c35104b600a479b80db055e0144031805d118101161fd803d00a60fb41f186f10dd61bbc1ab8063002612c48b18045220648341888635009500960018024808b0fb41f183e103de44ea012c649004a0fb403585ad0bae1d32012c3ed008a) (q (ReplayFast.packedGroup 3 0x32002c0190092000400386850022000c020803d1512005a001c0010d02001a000c00b0036000c1f68053000a000494b83df07c60c34335800900b62302000c3ed00a6048c00e8005006e0004378835106be004c031812900b6026c335803507c21ef410181fd11822cdc00a401b80020fb40018053000a1cb4345801b0de20d440098063249a008482481fd231d006e02983ed252e0f7c1f1830d03e623043b4805b0bb50046000802a801b0fb402183fb00ce0f7a003c003000b014c002809b018e034406980d50036002401d85c2800b0fb40178005000e003437883df07c60c34460400d8bae004a003c03b0062) (ReplayFast.packedGroup 1 0x3c0008065001500060248001000e1a14001803d0022001400c801701f200b401f831b06ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33083 : (runProg 6 (evenMask 217) (s33083,get4 s33083 0) p33083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h42 h46 h64 h80 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z799 80),(R Z5008 u102 102),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1560,Z5974,Z1560,Z1560⟩,⟨Z2570,Z7122,Z2570,Z2570⟩⟩,⟨⟨(R u84 Z183 84),Z3862,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z997 84),(R (R Z5362 u36 36) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1790 u36 36),(R Z6434 u108 108),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2803 126),Z7391,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4366 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1149 7),(R Z5637 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z6738 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z550,Z4688,Z550,Z550⟩,⟨(R Z1365 u28 28),(R (R Z5759 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,Z6894,Z2334,Z2334⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z5049,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6050,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),(R Z7184 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z269,(R Z4002 u36 36),Z269,Z269⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5394,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1850 116),(R Z6518 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2851,(R Z7590 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z430 65),(R Z4506 u36 36),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5666 u36 36) u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2078 u102 102),Z6765,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z621,(R (R Z4789 u42 42) u106 106),Z621,Z621⟩,⟨Z1391,(R (R Z5775 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2407,Z6931,Z2407,Z2407⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R Z5263 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),Z6202,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7234 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4114,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R (R Z5468 u42 42) u106 106),Z1077,Z1077⟩,⟨Z1914,Z6598,Z1914,Z1914⟩,⟨(R u116 Z2905 116),(R (R Z7693 u28 28) u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z477,(R (R Z4559 u42 42) u106 106),Z477,Z477⟩,⟨Z1228,(R (R Z5701 u36 36) u127 127),Z1228,Z1228⟩,⟨Z2196,Z6817,Z2196,Z2196⟩,(R u126 Z3301 126)⟩,⟨⟨(R u80 Z681 80),(R (R Z4864 u42 42) u106 106),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u84 Z1434 84),Z5796,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2450 u127 127),Z7037,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z910,Z5296,Z910,Z910⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6362 u28 28),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7321,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4275 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,(R (R Z5597 u36 36) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1984 7),Z6706,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R Z7760 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z515,(R (R Z4582 u42 42) u106 106),Z515,Z515⟩,⟨Z1288,(R Z5729 u102 102),Z1288,Z1288⟩,⟨Z2241,Z6868,Z2241,Z2241⟩,Z3333⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4940 u36 36),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5852 u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u57 Z2512 57),Z7062,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z803 80),(R (R Z5013 u42 42) u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1572,(R Z5990 u28 28),Z1572,Z1572⟩,⟨(R u116 Z2598 116),(R Z7132 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5367 u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1796,(R Z6454 u28 28),Z1796,Z1796⟩,⟨(R u126 Z2816 126),(R (R Z7527 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4434,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z5650,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4702,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1372,(R (R Z5763 u42 42) u106 106),Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),Z6898,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R Z5212 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1637,Z6066,Z1637,Z1637⟩,⟨Z2652,(R Z7211 u108 108),Z2652,Z2652⟩⟩,⟨⟨Z290,(R (R Z4011 u42 42) u106 106),Z290,Z290⟩,⟨Z1046,Z5434,Z1046,Z1046⟩,⟨Z1857,(R Z6538 u28 28),Z1857,Z1857⟩,⟨(R Z2872 u127 127),(R Z7594 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z441,(R (R (R Z4515 u42 42) u102 102) u106 106),Z441,Z441⟩,⟨Z1210,(R (R (R Z5670 u36 36) u42 42) u106 106),Z1210,Z1210⟩,⟨(R Z2082 u102 102),Z6771,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R Z3120 u108 108)⟩,⟨⟨Z629,Z4835,Z629,Z629⟩,⟨(R u84 Z1422 84),(R (R Z5779 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2423,Z6965,Z2423,Z2423⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,(R (R Z5270 u42 42) u106 106),Z895,Z895⟩,⟨(R u65 Z1689 65),Z6230,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7243,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4215 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5472 u42 42) u106 106) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1923,Z6630,Z1923,Z1923⟩,⟨(R u116 Z2916 116),Z7718,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z487,(R (R Z4564 u42 42) u106 106),Z487,Z487⟩,⟨(R u57 Z1244 57),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2226,Z6824,Z2226,Z2226⟩,(R u126 Z3305 126)⟩,⟨⟨(R u80 Z690 80),Z4868,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u84 Z1438 84),Z5814,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2454,Z7042,Z2454,Z2454⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R Z5312 u127 127),Z935,Z935⟩,⟨Z1741,Z6378,Z1741,Z1741⟩,⟨Z2751,Z7331,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z337 7),Z4306,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,(R (R Z5609 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z6719,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7827 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z522,Z4602,Z522,Z522⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5734 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2261,Z6873,Z2261,Z2261⟩,Z3341⟩,⟨⟨(R u71 Z746 71),Z4946,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5860,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u57 Z2524 57),Z7084,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z807 80),(R (R Z5017 u42 42) u106 106),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1582 93),Z6006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2613,Z7158,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5376 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1813,Z6482,Z1813,Z1813⟩,⟨Z2827,(R Z7568 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4470 u36 36) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),(R (R Z5656 u36 36) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u36 36),Z6751,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u80 Z578 80),Z4722,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1376,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1376,Z1376⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6906,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z5247 u36 36) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u80 Z1646 80),Z6114,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2658,Z7221,Z2658,Z2658⟩⟩,⟨⟨(R Z297 u102 102),Z4030,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1053,(R (R Z5453 u36 36) u127 127),Z1053,Z1053⟩,⟨Z1871,(R (R Z6554 u28 28) u108 108),Z1871,Z1871⟩,⟨(R Z2876 u127 127),(R Z7627 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z452,(R Z4531 u102 102),Z452,Z452⟩,⟨(R u84 Z1219 84),(R (R Z5679 u36 36) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2105 u42 42),Z6778,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u93 Z644 93),(R (R Z4848 u36 36) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1426,(R (R Z5783 u42 42) u106 106),Z1426,Z1426⟩,⟨Z2429,(R Z6996 u28 28),Z2429,Z2429⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),(R (R Z5274 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),(R Z6254 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7256 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4234,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,Z5482,Z1105,Z1105⟩,⟨(R u46 Z1929 46),Z6650,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2924,(R Z7734 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4570 u42 42) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2233,Z6832,Z2233,Z2233⟩,Z3318⟩,⟨⟨(R u7 Z716 7),(R Z4882 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1475 93),Z5821,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u46 Z2465 46),Z7047,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),(R Z5340 u36 36),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1762 u106 106),Z6398,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2761,(R Z7339 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4330 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R (R Z5613 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z6727 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z529,(R Z4647 u127 127),Z529,Z529⟩,⟨Z1337,(R Z5750 u102 102),Z1337,Z1337⟩,⟨(R Z2267 u36 36),Z6885,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3355⟩,⟨⟨(R u80 Z787 80),(R (R Z4991 u36 36) u102 102),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u126 Z1541 126),(R Z5868 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R Z7097 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z5033,Z811,Z811⟩,⟨(R u93 Z1591 93),Z6026,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2635 u52 52),Z7175,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3927 u36 36),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5380 u42 42) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1817,Z6502,Z1817,Z1817⟩,⟨Z2837,(R Z7578 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z422 65),(R Z4490 u36 36),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1191,(R (R (R Z5662 u36 36) u102 102) u127 127),Z1191,Z1191⟩,⟨Z2073,Z6758,Z2073,Z2073⟩,(R u121 Z3059 121)⟩,⟨⟨(R u80 Z589 80),(R (R Z4741 u42 42) u106 106),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1386,(R (R Z5771 u42 42) u106 106),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6919,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,(R (R Z5257 u36 36) u127 127),Z873,Z873⟩,⟨Z1659,Z6150,Z1659,Z1659⟩,⟨(R u116 Z2695 116),Z7227,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4074 u36 36),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1064 93),(R (R Z5464 u42 42) u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1894,Z6574,Z1894,Z1894⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7684 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4553 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1223,(R Z5688 u36 36),Z1223,Z1223⟩,⟨(R u121 Z2126 121),Z6807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u46 Z670 46),(R (R Z4860 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1430,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1430,Z1430⟩,⟨Z2438,Z7016,Z2438,Z2438⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z5286,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),Z6290,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z7279 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R Z4265 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,Z5506,Z1116,Z1116⟩,⟨(R u46 Z1939 46),(R Z6674 u108 108),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2946 57),(R Z7747 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R (R Z4577 u42 42) u106 106),Z503,Z503⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2237 u108 108),(R (R Z6844 u28 28) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩,⟨⟨(R u7 Z723 7),(R Z4897 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1487 93),Z5829,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2500 80),Z7055,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3858,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R (R (R Z5353 u36 36) u42 42) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1782,Z6418,Z1782,Z1782⟩,⟨(R Z2769 u125 125),(R Z7356 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4347,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5619,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6734,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z544,Z4674,Z544,Z544⟩,⟨Z1341,(R (R Z5755 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u46 Z2300 46),Z6890,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3373⟩,⟨⟨(R u80 Z794 80),(R Z5000 u36 36),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u126 Z1546 126),Z5954,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2550 121),Z7111,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z800 80),(R Z5009 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1562,Z5978,Z1562,Z1562⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7123,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z184 84),Z3863,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z998 84),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,Z6438,Z1791,Z1791⟩,⟨(R u126 Z2807 126),(R Z7491 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4429 u42 42) u106 106),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1158 71),Z5641,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z6740,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z555,(R Z4691 u127 127),Z555,Z555⟩,⟨Z1368,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1368,Z1368⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z5196 u36 36),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6054,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z7187,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z270,(R Z4006 u102 102),Z270,Z270⟩,⟨(R u84 Z1017 84),(R Z5411 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1851,Z6522,Z1851,Z1851⟩,⟨Z2852,(R Z7591 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4510 u36 36) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),(R (R (R Z5667 u36 36) u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2079 u102 102),Z6766,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z624 u29 29),(R (R Z4803 u42 42) u106 106),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1392,(R (R Z5776 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2413,Z6953,Z2413,Z2413⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R Z5266 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1674 1),Z6214,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7237,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4206 u36 36),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R (R Z5469 u42 42) u106 106),Z1079,Z1079⟩,⟨(R Z1919 u102 102),Z6602,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2907,(R Z7694 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z478,(R (R Z4561 u42 42) u106 106),Z478,Z478⟩,⟨Z1232,(R Z5702 u36 36),Z1232,Z1232⟩,⟨Z2198,Z6818,Z2198,Z2198⟩,(R u126 Z3302 126)⟩,⟨⟨Z683,(R (R Z4865 u42 42) u106 106),Z683,Z683⟩,⟨(R u84 Z1435 84),Z5800,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2451 u127 127),Z7039,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,(R Z5297 u127 127),Z915,Z915⟩,⟨(R Z1735 u36 36),Z6366,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2746,(R Z7322 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4276 u42 42) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1124,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1124,Z1124⟩,⟨(R u7 Z1986 7),Z6713,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R (R Z7763 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z517,(R (R Z4583 u42 42) u106 106),Z517,Z517⟩,⟨Z1296,(R Z5730 u102 102),Z1296,Z1296⟩,⟨Z2248,Z6869,Z2248,Z2248⟩,Z3335⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4941 u102 102),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5855,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2518 57),(R Z7064 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z804 80),(R (R Z5014 u42 42) u106 106),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1579 u29 29),Z5994,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 Z2602 116),(R (R Z7133 u28 28) u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u84 Z1004 84),(R (R Z5373 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1799,Z6462,Z1799,Z1799⟩,⟨(R Z2821 u102 102),(R Z7528 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5652 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,Z6747,Z2044,Z2044⟩,(R u57 Z3032 57)⟩,⟨⟨(R u80 Z573 80),(R Z4706 u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1373,(R (R Z5764 u42 42) u106 106),Z1373,Z1373⟩,⟨(R (R Z2345 u110 110) u125 125),Z6900,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z5214,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1638 80),Z6074,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2655,Z7215,Z2655,Z2655⟩⟩,⟨⟨Z294,(R (R Z4012 u42 42) u106 106),Z294,Z294⟩,⟨(R Z1047 u29 29),Z5441,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u116 Z1860 116),(R Z6542 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2873 u127 127),(R Z7596 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z443,(R Z4521 u102 102),Z443,Z443⟩,⟨(R u84 Z1213 84),(R (R (R (R Z5671 u36 36) u42 42) u106 106) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,(R u126 Z3200 126)⟩,⟨⟨(R u93 Z631 93),(R Z4837 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1423,(R (R Z5780 u42 42) u106 106),Z1423,Z1423⟩,⟨Z2426,(R Z6982 u28 28),Z2426,Z2426⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R (R Z5271 u42 42) u106 106),Z897,Z897⟩,⟨(R u65 Z1692 65),Z6238,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7244 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4221,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5473,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,Z6634,Z1925,Z1925⟩,⟨Z2920,(R Z7719 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4566 u42 42) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u57 Z1245 57),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2228,(R Z6825 u108 108),Z2228,Z2228⟩,(R u126 Z3306 126)⟩,⟨⟨(R u80 Z692 80),Z4869,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u84 Z1440 84),(R Z5816 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u46 Z2455 46),(R Z7043 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R Z5315 u36 36),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1754,Z6382,Z1754,Z1754⟩,⟨Z2755,Z7332,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z338 7),Z4308,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1128,(R (R Z5610 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z6720,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z523,(R Z4618 u127 127),Z523,Z523⟩,⟨Z1322,(R Z5736 u102 102),Z1322,Z1322⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6878 u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3351⟩,⟨⟨(R u71 Z748 71),(R (R Z4956 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5862 u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2535 121),Z7088,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z808 80),(R (R Z5018 u42 42) u106 106),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1584,Z6010,Z1584,Z1584⟩,⟨Z2626,(R Z7159 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5377 u42 42) u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1814,Z6490,Z1814,Z1814⟩,⟨Z2828,Z7571,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4474 u36 36) u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5658 u36 36) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z6752,Z2061,Z2061⟩,(R u121 Z3047 121)⟩,⟨⟨Z580,(R Z4729 u127 127),Z580,Z580⟩,⟨Z1377,(R (R Z5768 u42 42) u106 106),Z1377,Z1377⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6911,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5248 u36 36) u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u80 Z1649 80),Z6118,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2659,Z7222,Z2659,Z2659⟩⟩,⟨⟨(R Z298 u102 102),Z4038,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1054 93),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1879,(R Z6558 u28 28),Z1879,Z1879⟩,⟨(R Z2877 u127 127),(R Z7629 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z454,(R Z4539 u102 102),Z454,Z454⟩,⟨(R u84 Z1220 84),(R Z5680 u36 36),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2121 121),Z6800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3208 126)⟩,⟨⟨Z647,(R (R (R Z4849 u42 42) u102 102) u106 106),Z647,Z647⟩,⟨Z1427,(R (R Z5784 u42 42) u106 106),Z1427,Z1427⟩,⟨Z2431,(R (R Z6997 u28 28) u108 108),Z2431,Z2431⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),(R (R Z5275 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),Z6266,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7258,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4239,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,Z5497,Z1108,Z1108⟩,⟨Z1931,Z6654,Z1931,Z1931⟩,⟨Z2928,(R Z7736 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4571 u42 42) u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1270 121),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z6833,Z2234,Z2234⟩,Z3319⟩,⟨⟨(R u7 Z719 7),(R Z4888 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1476 93),Z5824,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2488,Z7048,Z2488,Z2488⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z943,(R (R Z5342 u42 42) u106 106),Z943,Z943⟩,⟨(R (R Z1763 u102 102) u106 106),Z6402,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2764,Z7345,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4331 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R (R Z5614 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6730,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z535,Z4651,Z535,Z535⟩,⟨Z1338,(R (R Z5752 u102 102) u127 127),Z1338,Z1338⟩,⟨(R (R Z2268 u36 36) u42 42),Z6887,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3357⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4992 u36 36) u42 42) u106 106),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u126 Z1542 126),Z5869,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2544 121),Z7101,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z5036,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1604 u127 127),Z6030,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2642 116),Z7176,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3974,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1845,Z6506,Z1845,Z1845⟩,⟨Z2838,(R Z7584 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z424 65),(R Z4494 u36 36),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,(R (R (R Z5663 u36 36) u42 42) u106 106),Z1197,Z1197⟩,⟨Z2074,Z6759,Z2074,Z2074⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z596 u108 108),Z4771,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1388,(R (R Z5772 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R (R (R Z5258 u42 42) u102 102) u106 106),Z882,Z882⟩,⟨(R u1 Z1663 1),Z6166,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7230,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4082 u42 42) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1067 93),(R (R Z5465 u42 42) u106 106),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1897,Z6578,Z1897,Z1897⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7690 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z4554 u42 42) u106 106),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1225 84),(R (R Z5692 u36 36) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),(R Z6808 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4861 u42 42) u106 106),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u84 Z1431 84),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2440,Z7022,Z2440,Z2440⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z5287,Z907,Z907⟩,⟨Z1706,Z6350,Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7289 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4270 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R Z5508 u127 127),Z1118,Z1118⟩,⟨(R u46 Z1942 46),Z6686,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2947 57),(R (R Z7750 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z505,(R (R Z4578 u42 42) u106 106),Z505,Z505⟩,⟨(R u121 Z1277 121),(R Z5723 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u108 108),(R Z6847 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3326⟩,⟨⟨(R u7 Z725 7),(R Z4926 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1490 93),Z5832,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7056,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3859,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R Z5355 u36 36),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1787 u36 36),Z6422,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2770 u125 125),(R (R Z7358 u28 28) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4350,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1145 7),Z5622,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6735,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3018⟩,⟨⟨Z545,Z4679,Z545,Z545⟩,⟨Z1358,(R (R Z5756 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u46 Z2304 46),(R Z6891 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3375⟩,⟨⟨(R u80 Z796 80),(R (R (R Z5002 u42 42) u102 102) u106 106),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨(R u121 Z2551 121),(R Z7114 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z801 80),(R Z5010 u102 102),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1563,Z5982,Z1563,Z1563⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7124 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z186 84),Z3864,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5365 u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1793,Z6446,Z1793,Z1793⟩,⟨(R u126 Z2809 126),Z7516,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4430 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z5645,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6741,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z561,Z4694,Z561,Z561⟩,⟨Z1369,(R (R Z5761 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2339,Z6896,Z2339,Z2339⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z5198 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1633,Z6058,Z1633,Z1633⟩,⟨(R u116 Z2649 116),Z7202,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z271,(R (R Z4009 u42 42) u106 106),Z271,Z271⟩,⟨Z1023,(R Z5431 u36 36),Z1023,Z1023⟩,⟨(R u116 Z1854 116),Z6530,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2863,(R Z7592 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z436,(R (R (R Z4513 u42 42) u102 102) u106 106),Z436,Z436⟩,⟨(R Z1207 u20 20),(R (R (R Z5668 u36 36) u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2080 u102 102),Z6767,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z625 u29 29),(R (R Z4828 u42 42) u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1393,(R (R Z5777 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2420,Z6959,Z2420,Z2420⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R (R Z5268 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1675 1),(R Z6218 u108 108),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7240,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4211 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z5470 u42 42) u106 106),Z1082,Z1082⟩,⟨(R Z1920 u102 102),(R Z6614 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2909 116),(R Z7696 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z480,(R (R Z4562 u42 42) u106 106),Z480,Z480⟩,⟨Z1235,(R (R Z5704 u36 36) u127 127),Z1235,Z1235⟩,⟨Z2204,Z6822,Z2204,Z2204⟩,(R u126 Z3303 126)⟩,⟨⟨Z686,(R (R Z4866 u42 42) u106 106),Z686,Z686⟩,⟨Z1436,(R Z5810 u127 127),Z1436,Z1436⟩,⟨(R Z2452 u127 127),Z7040,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z5305,Z917,Z917⟩,⟨(R (R Z1736 u36 36) u42 42),Z6370,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2748,Z7326,Z2748,Z2748⟩⟩,⟨⟨Z334,Z4284,Z334,Z334⟩,⟨Z1125,(R Z5600 u102 102),Z1125,Z1125⟩,⟨(R u7 Z1987 7),Z6714,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z518,(R (R (R Z4586 u42 42) u106 106) u127 127),Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5731 u102 102) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2249,(R Z6870 u108 108),Z2249,Z2249⟩,Z3337⟩,⟨⟨(R u71 Z742 71),(R (R Z4942 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5856 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2521 57),Z7067,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z805 80),(R (R Z5015 u42 42) u106 106),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1580 93),Z5998,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2605,(R Z7136 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5374 u42 42) u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1805,Z6466,Z1805,Z1805⟩,⟨Z2825,(R Z7530 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z396 1),Z4461,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5653 u36 36) u42 42) u102 102) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u36 36),Z6748,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3033 57)⟩,⟨⟨Z574,Z4711,Z574,Z574⟩,⟨Z1374,(R (R Z5765 u42 42) u106 106),Z1374,Z1374⟩,⟨(R (R Z2346 u110 110) u125 125),Z6904,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R (R Z5237 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1640 80),Z6082,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2656,Z7216,Z2656,Z2656⟩⟩,⟨⟨(R Z295 u102 102),Z4020,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1049 u29 29),(R (R Z5443 u36 36) u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u116 Z1863 116),(R Z6546 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2874,(R Z7614 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z446,(R Z4524 u102 102),Z446,Z446⟩,⟨(R u84 Z1215 84),(R Z5672 u36 36),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2097 57),Z6774,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3201 126)⟩,⟨⟨Z632,(R (R Z4838 u36 36) u102 102),Z632,Z632⟩,⟨Z1424,(R (R Z5781 u42 42) u106 106),Z1424,Z1424⟩,⟨Z2427,Z6987,Z2427,Z2427⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z899,(R (R Z5272 u42 42) u106 106),Z899,Z899⟩,⟨(R u65 Z1694 65),Z6242,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7248 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5476,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z1926 46),(R Z6638 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u116 Z2921 116),(R Z7723 u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4567 u42 42) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u57 Z1251 57),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2230,Z6828,Z2230,Z2230⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z703 u110 110),(R Z4875 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1443,Z5817,Z1443,Z1443⟩,⟨(R u46 Z2456 46),Z7045,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5317 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6386 u108 108),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2757,Z7337,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),(R Z4322 u36 36),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R (R Z5611 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z525,Z4628,Z525,Z525⟩,⟨Z1328,(R Z5745 u102 102),Z1328,Z1328⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6880 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3352⟩,⟨⟨(R u71 Z749 71),Z4964,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5864,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2538 121),(R Z7091 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z809 80),(R (R Z5019 u42 42) u106 106),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1585,(R Z6014 u108 108),Z1585,Z1585⟩,⟨Z2632,Z7166,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5378 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1815,(R Z6494 u28 28),Z1815,Z1815⟩,⟨Z2830,Z7572,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4475 u36 36) u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R (R Z5659 u36 36) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2062,Z6753,Z2062,Z2062⟩,(R u121 Z3048 121)⟩,⟨⟨(R u80 Z583 80),(R Z4730 u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1379,(R (R Z5769 u42 42) u106 106),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6913 u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R Z5251 u36 36),Z859,Z859⟩,⟨(R u80 Z1652 80),Z6126,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2665,(R Z7223 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z303 7),Z4042,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1056,(R Z5458 u102 102),Z1056,Z1056⟩,⟨Z1885,(R Z6566 u28 28),Z1885,Z1885⟩,⟨Z2878,(R Z7639 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z457,(R Z4543 u102 102),Z457,Z457⟩,⟨(R u84 Z1221 84),(R Z5685 u36 36),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2123 121),(R Z6802 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z652,(R Z4854 u102 102),Z652,Z652⟩,⟨(R u84 Z1428 84),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2432,(R Z6998 u28 28),Z2432,Z2432⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),Z6270,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2713 116),Z7271,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1112,Z5501,Z1112,Z1112⟩,⟨(R u46 Z1935 46),Z6662,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2939 57),(R (R Z7737 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R (R Z4574 u42 42) u106 106),Z493,Z493⟩,⟨(R u121 Z1271 121),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z6835 u108 108),Z2235,Z2235⟩,Z3321⟩,⟨⟨(R u7 Z720 7),Z4894,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1484 93),Z5825,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2489 80),Z7052,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3528⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3841,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),Z5344,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6406,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2766 u125 125),Z7347,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4332 u42 42) u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1139 7),(R (R Z5615 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z6731,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z540,Z4659,Z540,Z540⟩,⟨Z1339,(R (R Z5753 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2295,Z6888,Z2295,Z2295⟩,Z3359⟩,⟨⟨(R u80 Z790 80),(R Z4994 u36 36),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u126 Z1544 126),(R Z5871 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),(R Z7103 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z5038,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z6034,Z1606,Z1606⟩,⟨(R u116 Z2643 116),Z7177,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z247,Z3982,Z247,Z247⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5391,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1847 116),Z6510,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2839,(R Z7588 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z427 65),(R Z4498 u36 36),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1198,(R (R (R Z5664 u36 36) u42 42) u106 106),Z1198,Z1198⟩,⟨Z2076,(R Z6760 u108 108),Z2076,Z2076⟩,(R Z3069 u127 127)⟩,⟨⟨Z599,(R (R Z4774 u42 42) u106 106),Z599,Z599⟩,⟨Z1389,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1389,Z1389⟩,⟨Z2402,Z6921,Z2402,Z2402⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,(R Z5260 u102 102),Z884,Z884⟩,⟨(R u1 Z1666 1),Z6190,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2697 116),Z7232,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4083 u42 42) u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1072,(R (R Z5466 u42 42) u106 106),Z1072,Z1072⟩,⟨Z1908,(R Z6586 u108 108),Z1908,Z1908⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7691 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z469,(R (R Z4555 u42 42) u106 106),Z469,Z469⟩,⟨(R u84 Z1226 84),(R Z5698 u36 36),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2189,Z6812,Z2189,Z2189⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u80 Z679 80),(R (R Z4862 u42 42) u106 106),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1432,Z5790,Z1432,Z1432⟩,⟨(R Z2448 u127 127),Z7026,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,Z5288,Z908,Z908⟩,⟨Z1712,Z6354,Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),Z7307,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4273 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R (R Z5587 u36 36) u102 102),Z1119,Z1119⟩,⟨Z1977,(R Z6690 u108 108),Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7755 u28 28) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z512,(R (R Z4579 u42 42) u106 106),Z512,Z512⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5727 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2239 u108 108),Z6863,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3327⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4927 u42 42) u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5837 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2507,Z7057,Z2507,Z2507⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3860,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z958,(R Z5356 u36 36),Z958,Z958⟩,⟨(R Z1788 u36 36),Z6426,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2771 u125 125),Z7383,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4359,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5626,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6736,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3019 57)⟩,⟨⟨Z546,Z4683,Z546,Z546⟩,⟨(R Z1363 u28 28),(R (R Z5757 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6892,Z2310,Z2310⟩,Z3376⟩,⟨⟨(R u80 Z797 80),(R Z5006 u102 102),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1558,Z5962,Z1558,Z1558⟩,⟨Z2556,Z7117,Z2556,Z2556⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z802 80),(R (R Z5012 u42 42) u106 106),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1571,Z5986,Z1571,Z1571⟩,⟨(R (R Z2585 u54 54) u58 58),Z7127,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z187 84),Z3866,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1001 84),(R Z5366 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1794,Z6450,Z1794,Z1794⟩,⟨(R u126 Z2813 126),(R Z7526 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z387,(R (R Z4431 u42 42) u106 106),Z387,Z387⟩,⟨(R u71 Z1163 71),Z5648,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2024,Z6742,Z2024,Z2024⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4698,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1370,(R (R Z5762 u42 42) u106 106),Z1370,Z1370⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6897 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z5200,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1635 80),(R Z6062 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2651,Z7209,Z2651,Z2651⟩⟩,⟨⟨Z287,(R (R Z4010 u42 42) u106 106),Z287,Z287⟩,⟨(R Z1044 u29 29),(R (R Z5433 u42 42) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u116 Z1856 116),(R Z6534 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2864,(R (R Z7593 u28 28) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z440,(R (R (R Z4514 u42 42) u102 102) u106 106),Z440,Z440⟩,⟨(R u84 Z1209 84),(R (R (R Z5669 u36 36) u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2081,Z6768,Z2081,Z2081⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u93 Z628 93),Z4832,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1421,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1421,Z1421⟩,⟨Z2422,(R Z6961 u28 28),Z2422,Z2422⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R (R Z5269 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1677 1),Z6222,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2704 116),Z7242,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4214 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R (R Z5471 u42 42) u106 106),Z1088,Z1088⟩,⟨(R Z1921 u102 102),Z6626,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u116 Z2910 116),(R Z7714 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z483,(R (R Z4563 u42 42) u106 106),Z483,Z483⟩,⟨(R u57 Z1239 57),(R (R Z5706 u36 36) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6823,Z2207,Z2207⟩,(R u126 Z3304 126)⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u84 Z1437 84),Z5812,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2453 u127 127),Z7041,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,Z5310,Z932,Z932⟩,⟨(R Z1737 u42 42),Z6374,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2749,Z7327,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z335 7),Z4303,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R (R Z5608 u42 42) u106 106),Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z6715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z7823 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R (R (R Z4587 u42 42) u106 106) u127 127),Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5732 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2252,Z6871,Z2252,Z2252⟩,Z3339⟩,⟨⟨(R u71 Z745 71),Z4945,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5858,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u57 Z2522 57),Z7082,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z806 80),(R (R Z5016 u42 42) u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1581 93),Z6002,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2611,(R Z7154 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5375 u42 42) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1808,Z6470,Z1808,Z1808⟩,⟨Z2826,(R Z7548 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z398 1),Z4463,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R (R Z5655 u36 36) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u36 36),Z6750,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u80 Z577 80),(R Z4719 u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1375,(R (R Z5766 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6905,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z5239,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u80 Z1642 80),Z6098,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2657,(R Z7217 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R Z296 u102 102),Z4026,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1051 93),(R (R (R Z5444 u36 36) u42 42) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1866 u108 108),(R Z6550 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2875 u127 127),(R Z7623 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z451,(R Z4530 u102 102),Z451,Z451⟩,⟨Z1217,(R Z5673 u36 36),Z1217,Z1217⟩,⟨(R u57 Z2099 57),(R Z6775 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4839 u36 36) u42 42) u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1425 84),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2428,(R Z6995 u28 28),Z2428,Z2428⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),(R (R Z5273 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),Z6250,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7253 u28 28) u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4231,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R Z5480 u127 127),Z1103,Z1103⟩,⟨Z1928,Z6642,Z1928,Z1928⟩,⟨(R u116 Z2923 116),(R Z7729 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4569 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1265 121),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2232,(R Z6829 u28 28),Z2232,Z2232⟩,Z3317⟩,⟨⟨Z705,Z4876,Z705,Z705⟩,⟨(R u93 Z1474 93),Z5819,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2459,Z7046,Z2459,Z2459⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),Z5319,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6390,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2758,Z7338,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),(R Z4326 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5612 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6726,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z526,Z4639,Z526,Z526⟩,⟨Z1336,(R Z5748 u102 102),Z1336,Z1336⟩,⟨(R (R Z2266 u36 36) u42 42),Z6884,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3353⟩,⟨⟨(R u71 Z751 71),(R (R Z4981 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1539 126),Z5866,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),Z7094,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z810 80),(R (R (R Z5020 u42 42) u106 106) u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u93 Z1590 93),Z6018,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2634 u52 52),(R Z7169 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5379 u42 42) u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1816,Z6498,Z1816,Z1816⟩,⟨Z2836,Z7577,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),(R Z4478 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R Z5661 u36 36) u102 102),Z1182,Z1182⟩,⟨Z2064,(R Z6754 u28 28),Z2064,Z2064⟩,(R u121 Z3058 121)⟩,⟨⟨(R u80 Z584 80),(R Z4731 u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1384,(R (R Z5770 u42 42) u106 106),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6916,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3418⟩⟩,⟨⟨⟨Z35,Z3732,Z35,Z35⟩,⟨Z864,(R Z5256 u36 36),Z864,Z864⟩,⟨Z1654,(R Z6130 u28 28),Z1654,Z1654⟩,⟨(R u116 Z2693 116),Z7226,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4058,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1058 93),(R Z5462 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1893,Z6570,Z1893,Z1893⟩,⟨Z2888,(R Z7669 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4551 u102 102) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1222,(R (R Z5686 u36 36) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2125 121),Z6806,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3231⟩,⟨⟨Z657,(R (R Z4859 u42 42) u106 106),Z657,Z657⟩,⟨(R u84 Z1429 84),(R (R Z5786 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2434,(R Z7000 u28 28),Z2434,Z2434⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z5281,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),Z6282,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,(R Z7274 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),(R Z4251 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R Z5502 u127 127),Z1114,Z1114⟩,⟨Z1937,Z6670,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z7740 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z499,(R (R Z4575 u42 42) u106 106),Z499,Z499⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2236 u108 108),Z6838,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3323⟩,⟨⟨(R u7 Z722 7),Z4895,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1485 93),(R Z5827 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2490 80),Z7054,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3534⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z948 84),(R (R Z5352 u36 36) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1765,(R Z6410 u28 28),Z1765,Z1765⟩,⟨(R Z2767 u125 125),Z7348,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4334,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6732,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z541,(R Z4671 u127 127),Z541,Z541⟩,⟨Z1340,(R (R Z5754 u42 42) u106 106),Z1340,Z1340⟩,⟨(R u46 Z2297 46),Z6889,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3372⟩,⟨⟨(R u80 Z791 80),(R Z4998 u36 36),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u126 Z1545 126),(R Z5872 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),Z7107,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5040,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6046,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),Z7182,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z268,Z3986,Z268,Z268⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5392,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1848,Z6514,Z1848,Z1848⟩,⟨Z2848,(R Z7589 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z428 65),(R Z4502 u36 36),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1202,(R (R (R Z5665 u36 36) u42 42) u106 106),Z1202,Z1202⟩,⟨(R Z2077 u102 102),Z6763,(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3071⟩,⟨⟨(R Z620 u29 29),Z4786,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,(R (R Z5774 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R Z5261 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1668 1),(R Z6194 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2698 116),Z7233,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4084 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R (R Z5467 u42 42) u106 106),Z1076,Z1076⟩,⟨Z1911,Z6590,Z1911,Z1911⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7692 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4556 u42 42) u106 106),Z472,Z472⟩,⟨(R u84 Z1227 84),(R Z5699 u36 36),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2194,(R Z6814 u108 108),Z2194,Z2194⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u80 Z680 80),(R (R Z4863 u42 42) u106 106),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1433,Z5794,Z1433,Z1433⟩,⟨Z2449,(R Z7033 u108 108),Z2449,Z2449⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z5289,Z909,Z909⟩,⟨Z1718,Z6358,Z1718,Z1718⟩,⟨(R (R Z2743 u54 54) u61 61),Z7320,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4274 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,(R (R (R Z5588 u36 36) u42 42) u106 106),Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z6698 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R (R Z7759 u28 28) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z514,(R (R Z4581 u42 42) u106 106),Z514,Z514⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5728 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2240 u108 108),(R Z6865 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3328⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4929,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5842 u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u57 Z2509 57),Z7060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3548⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3861,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z969,(R Z5358 u36 36),Z969,Z969⟩,⟨(R Z1789 u36 36),Z6430,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2800 126),Z7387,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4362,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5628,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6737,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z548,Z4686,Z548,Z548⟩,⟨(R Z1364 u28 28),(R (R Z5758 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,Z6893,Z2332,Z2332⟩,Z3378⟩,⟨⟨(R u80 Z798 80),(R Z5007 u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1559,Z5966,Z1559,Z1559⟩,⟨Z2560,(R Z7118 u28 28),Z2560,Z2560⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33083 ok33083)
