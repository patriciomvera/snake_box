import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s23051 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16442064904) (lf 155653) (lf 155653)) (node (lf 65425170161703) (lf 2550431752) (lf 65425170161703) (lf 65425170161703)) (lf 140752589668560) (lf 12080734260)) (node (node (lf 2211918) (lf 1130496975025029142) (lf 2211918) (lf 2211918)) (node (lf 55530505150531) (lf 76970511876108) (lf 55530505150531) (lf 55530505150531)) (lf 69826572574823) (lf 8486484144393913319452)) (node (node (lf 152835740327954) (lf 134704133701668) (lf 152835740327954) (lf 152835740327954)) (node (lf 43985633099844) (lf 8191291199919214952470) (lf 43985633099844) (lf 43985633099844)) (lf 69826975096895) (lf 109963377180726)) (node (node (lf 10773132750418740527108) (lf 134703730999366) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1728659) (lf 3309863) (lf 13422641224))) (node (node (node (lf 1204363) (lf 1103463281961631756) (lf 1204363) (lf 1204363)) (node (lf 1482905) (lf 882798990016725000) (lf 1482905) (lf 1482905)) (lf 55531914428452) (lf 1026937272333533268)) (node (node (lf 13959831692) (lf 137999044313114) (lf 13959831692) (lf 13959831692)) (node (lf 117111478853765) (lf 81367081943060) (lf 117111478853765) (lf 117111478853765)) (lf 7584202800) (lf 819749698637578284)) (node (node (lf 1270046982634954770) (lf 134704133701670) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 5436465227) (lf 882809985133166624) (lf 5436465227) (lf 5436465227)) (lf 3285391) (lf 105561572507706)) (node (node (lf 94569476931722) (lf 666609712007053320) (lf 94569476931722) (lf 94569476931722)) (lf 1826967) (lf 3178821) (lf 131955623329876))) (node (node (node (lf 4630814725) (lf 1130514566540247052) (lf 4630814725) (lf 4630814725)) (node (lf 1432179870104240182) (lf 999906875724562440) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 495452590436827174) (lf 7379517368183718068248)) (node (node (lf 1220629) (lf 16441983008) (lf 1220629) (lf 1220629)) (node (lf 1468229558850871362) (lf 8191237155624174780436) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 2007267) (lf 123156845821996)) (node (node (lf 17594132414484) (lf 1130525563669954602) (lf 17594132414484) (lf 17594132414484)) (node (lf 1712209) (lf 1071961172301299748) (lf 1712209) (lf 1712209)) (lf 3162383) (lf 1080990361923141690)) (node (node (lf 12819226795) (lf 81367081844744) (lf 12819226795) (lf 12819226795)) (lf 52232909840411) (lf 3277151) (lf 15033253984))) (node (node (node (lf 1206988891270258692) (lf 1130507970007253012) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (lf 58830516477995) (lf 1080947481909264408)) (node (node (lf 117110136283283) (lf 138003608223776) (lf 117110136283283) (lf 117110136283283)) (node (lf 12175328513094859710530) (lf 82468070014998) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 8523800679) (lf 112162266251316)) (node (node (lf 53330676293657) (lf 134702925660222) (lf 53330676293657) (lf 53330676293657)) (node (lf 123709085556881) (lf 999892582073237546) (lf 123709085556881) (lf 123709085556881)) (lf 3195163) (lf 1035933474525855808)) (node (node (lf 12282405043) (lf 1071939182068416520) (lf 12282405043) (lf 12282405043)) (lf 1576312652513886286) (lf 1026904286984699928) (lf 134699569741832)))) (node (node (node (node (lf 548883) (lf 134703328296968) (lf 548883) (lf 548883)) (node (lf 531454995955236886) (lf 111055640756232) (lf 531454995955236886) (lf 531454995955236886)) (lf 6778806339) (lf 119855827861562)) (node (node (lf 1695889) (lf 1103489670912180246) (lf 1695889) (lf 1695889)) (node (lf 55531042054213) (lf 7674755338759085572108) (lf 55531042054213) (lf 55531042054213)) (lf 69826438324303) (lf 1035913683316555804)) (node (node (lf 1253401) (lf 134706147213348) (lf 1253401) (lf 1253401)) (node (lf 130306155323595) (lf 1071941381091885082) (lf 130306155323595) (lf 130306155323595)) (lf 69826907979838) (lf 981884782781349942)) (node (node (lf 161631833481250) (lf 134705073340486) (lf 161631833481250) (lf 161631833481250)) (lf 46734814781461) (lf 3244331) (lf 119860458373196))) (node (node (node (lf 1597603) (lf 134699569938444) (lf 1597603) (lf 1597603)) (node (lf 34638576115739) (lf 107756703318024) (lf 34638576115739) (lf 34638576115739)) (lf 15906676933) (lf 1080987064931844192)) (node (node (lf 3422724115) (lf 137999044444186) (lf 3422724115) (lf 3422724115)) (node (lf 8412670172896167502018) (lf 81367081975828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175194321) (lf 94565114003500)) (node (node (lf 120407194837147) (lf 134706147213350) (lf 120407194837147) (lf 120407194837147)) (node (lf 5302214727) (lf 936856480001851424) (lf 5302214727) (lf 5302214727)) (lf 3350935) (lf 112158642372666)) (node (node (lf 26941055131661) (lf 76968364179464) (lf 26941055131661) (lf 26941055131661)) (lf 1745097) (lf 3211591) (lf 1035947768177016922))) (node (node (node (lf 1237127) (lf 1130534357749841932) (lf 1237127) (lf 1237127)) (node (lf 105565935550638) (lf 122052099489800) (lf 105565935550638) (lf 105565935550638)) (lf 135255904018658) (lf 83571339903000)) (node (node (lf 29139004497941) (lf 16442064928) (lf 29139004497941) (lf 29139004497941)) (node (lf 44535120453641) (lf 1071938082557181972) (lf 44535120453641) (lf 44535120453641)) (lf 2023651) (lf 126455380754476)) (node (node (lf 10537353356) (lf 138001460478000) (lf 10537353356) (lf 10537353356)) (node (lf 53331750395977) (lf 111055641034788) (lf 53331750395977) (lf 53331750395977)) (lf 3293455) (lf 868410)) (node (node (lf 62126769446957) (lf 936830091722391560) (lf 62126769446957) (lf 62126769446957)) (lf 50033282596890) (lf 3211631) (lf 126459138850916))) (node (node (node (lf 95118293082253) (lf 1130514567077117972) (lf 95118293082253) (lf 95118293082253)) (node (lf 5033746499) (lf 7453151215494289850380) (lf 5033746499) (lf 5033746499)) (lf 58830449360938) (lf 8486276978811053899804)) (node (node (lf 117110136348821) (lf 16844636196) (lf 117110136348821) (lf 117110136348821)) (node (lf 120410416439491) (lf 82468070096918) (lf 120410416439491) (lf 120410416439491)) (lf 2023655) (lf 125356405981236)) (node (node (lf 1297089473536073752) (lf 1130517868430622782) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 8855446076609906966728) (lf 107756837699632) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3211553) (lf 12885770304)) (node (node (lf 12282388627) (lf 84667093172232) (lf 12282388627) (lf 12282388627)) (lf 123710025195727) (lf 1026906486007955484) (lf 134700240912392)))) (node (node (node (node (lf 1138821) (lf 134703730999304) (lf 1138821) (lf 1138821)) (node (lf 12819292311) (lf 3221536776) (lf 12819292311) (lf 12819292311)) (lf 15369789635) (lf 12886007872)) (node (node (lf 1302663) (lf 1103492969447112726) (lf 1302663) (lf 1302663)) (node (lf 97926681079912863791333380) (lf 7231799298206673846292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131957436235950) (lf 10469851164)) (node (node (lf 18143619751945) (lf 16844718118) (lf 18143619751945) (lf 18143619751945)) (node (lf 130306155323589) (lf 7674755346455666966554) (lf 130306155323589) (lf 130306155323589)) (lf 17248821441) (lf 12214681654)) (node (node (lf 58827831877675) (lf 1103496271471706186) (lf 58827831877675) (lf 58827831877675)) (lf 5704810516) (lf 3244337) (lf 13691076684))) (node (node (node (lf 1409359877) (lf 1130496974353940492) (lf 1409359877) (lf 1409359877)) (node (lf 34088820293658) (lf 882809985133166600) (lf 34088820293658) (lf 34088820293658)) (lf 61029808365607) (lf 15436144742)) (node (node (lf 5570224147) (lf 137999044624410) (lf 5570224147) (lf 5570224147)) (node (lf 8412670172895966150788) (lf 81368558387220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974947) (lf 864785693569187884)) (node (node (lf 981871590655615114) (lf 1130507971483648042) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 7449731143) (lf 114354578571296) (lf 7449731143) (lf 7449731143)) (lf 3260681) (lf 119853881704506)) (node (node (lf 26391299309580) (lf 936825693675814920) (lf 26391299309580) (lf 26391299309580)) (lf 1646745) (lf 3342663) (lf 1080983764853407834))) (node (node (node (lf 145140366778372) (lf 137998641659924) (lf 145140366778372) (lf 145140366778372)) (node (lf 105015575691422) (lf 999913472794427400) (lf 105015575691422) (lf 105015575691422)) (lf 1974503) (lf 112160387203096)) (node (node (lf 46732801187861) (lf 138001863180320) (lf 46732801187861) (lf 46732801187861)) (node (lf 14027399365) (lf 82465922482198) (lf 14027399365) (lf 14027399365)) (lf 2056371) (lf 131952938975276)) (node (node (lf 12819095707) (lf 16844898352) (lf 12819095707) (lf 12819095707)) (node (lf 12396644407632502292552) (lf 4698013734) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3277077) (lf 1032250)) (node (node (lf 1466419) (lf 82465519747080) (lf 1466419) (lf 1466419)) (lf 1126021967331803290) (lf 3252619) (lf 1080990361923174502))) (node (node (node (lf 112710479093893) (lf 1103512760522489876) (lf 112710479093893) (lf 112710479093893)) (node (lf 13624713411) (lf 7231799293808627335180) (lf 13624713411) (lf 13624713411)) (lf 15906676941) (lf 1080949679992553500)) (node (node (lf 7822230220957885309074) (lf 134702925594660) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 981897982156300426) (lf 882787995034877974) (lf 981897982156300426) (lf 981897982156300426)) (lf 2105595) (lf 12080627764)) (node (node (lf 2886000675) (lf 134703328313412) (lf 2886000675) (lf 2886000675)) (node (lf 8855446076609772716176) (lf 882809985267433534) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3195173) (lf 12885934144)) (node (node (lf 3557179412) (lf 3221487624) (lf 3557179412) (lf 3557179412)) (lf 1843297) (lf 918828891043889196) (lf 16441933832)))) (node (node (node (node (lf 1138823) (lf 134705073340424) (lf 1138823) (lf 1138823)) (node (lf 1581239) (lf 111055640772616) (lf 1581239) (lf 1581239)) (lf 1035953273856082082) (lf 954875280248963148)) (node (node (lf 1695903) (lf 1103503964563554326) (lf 1695903) (lf 1695903)) (node (lf 125907840311491) (lf 6272586620770541846548) (lf 125907840311491) (lf 125907840311491)) (lf 131407076245678) (lf 10470015004)) (node (node (lf 1253525) (lf 138001863180326) (lf 1253525) (lf 1253525)) (node (lf 1062963875027697804) (lf 4697931808) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3195139) (lf 918839882200645690)) (node (node (lf 1342130966965346338) (lf 1130534361910591562) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 1098995421161226388) (lf 3162431) (lf 123159530176596))) (node (node (node (lf 2483134469) (lf 1130511268005314572) (lf 2483134469) (lf 2483134469)) (node (lf 35738356244535) (lf 1071961172301299720) (lf 35738356244535) (lf 35738356244535)) (lf 61029808136231) (lf 1138814)) (node (node (lf 10403111059) (lf 1130517866014703642) (lf 10403111059) (lf 10403111059)) (node (lf 1468216364308684866) (lf 855765297758978068) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 811059) (lf 112161729380396)) (node (node (lf 18143888236565) (lf 1130514568553513002) (lf 18143888236565) (lf 18143888236565)) (node (lf 16040730831) (lf 4697931812) (lf 16040730831) (lf 16040730831)) (lf 3195149) (lf 15033172026)) (node (node (lf 15839109290) (lf 693635708220506120) (lf 15839109290) (lf 15839109290)) (lf 123159531028632) (lf 3178833) (lf 1080983765792981082))) (node (node (node (lf 1400971) (lf 1130496974890811412) (lf 1400971) (lf 1400971)) (node (lf 4362584096) (lf 5682263784414951669772) (lf 4362584096) (lf 4362584096)) (lf 1974473) (lf 125354526933016)) (node (node (lf 83418980840616371656237060) (lf 138002265882656) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 58829979623499) (lf 882787994900398102) (lf 58829979623499) (lf 58829979623499)) (lf 9224480056518695862450) (lf 12080070708)) (node (node (lf 14966841503) (lf 138003608223792) (lf 14966841503) (lf 14966841503)) (node (lf 123709085573325) (lf 1071961172301299750) (lf 123709085573325) (lf 123709085573325)) (lf 3277079) (lf 119859653066816)) (node (node (lf 3557187603) (lf 882787994900283400) (lf 3557187603) (lf 3557187603)) (lf 53332690034767) (lf 918817895927611416) (lf 15436071014))) (node (node (node (lf 7526974222789667537028) (lf 134700241027094) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1017928978064244931) (lf 7674539165976971395084) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1957999) (lf 105563585773596)) (node (node (lf 1237015) (lf 16442245156) (lf 1237015) (lf 1237015)) (node (lf 44535388921925) (lf 936831191234428950) (lf 44535388921925) (lf 44535388921925)) (lf 2007277) (lf 12214288438)) (node (node (lf 12013887651) (lf 1103503967650562116) (lf 12013887651) (lf 12013887651)) (node (lf 14698586323) (lf 999906875724578884) (lf 14698586323) (lf 14698586323)) (lf 3162407) (lf 123158724870216)) (node (node (lf 134152566751380) (lf 111055640723464) (lf 134152566751380) (lf 134152566751380)) (lf 6510215200) (lf 94567328989228) (lf 16441982984))))) (node (node (node (node (node (lf 286725) (lf 16844718088) (lf 286725) (lf 286725)) (node (lf 279253416822489110) (lf 3221520392) (lf 279253416822489110) (lf 279253416822489110)) (lf 1859683) (lf 1035927978913873974)) (node (node (lf 1187975) (lf 134700241125398) (lf 1187975) (lf 1187975)) (node (lf 55531042021443) (lf 882782497476739084) (lf 55531042021443) (lf 55531042021443)) (lf 69826572574799) (lf 119857237147676)) (node (node (lf 12282159251) (lf 138002668584996) (lf 12282159251) (lf 12282159251)) (node (lf 42336164282380) (lf 84667093221402) (lf 42336164282380) (lf 42336164282380)) (lf 69826438225983) (lf 112162400469046)) (node (node (lf 10773348923200854310916) (lf 138002265882694) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14698569923) (lf 3326247) (lf 131954818023496))) (node (node (node (lf 1597579) (lf 1130484879725854732) (lf 1597579) (lf 1597579)) (node (lf 1581209) (lf 93463186325512) (lf 1581209) (lf 1581209)) (lf 6778552356) (lf 14228185172)) (node (node (lf 1204243) (lf 137999044345882) (lf 1204243) (lf 1204243)) (node (lf 125908377247941) (lf 882786895388737556) (lf 125908377247941) (lf 125908377247941)) (lf 62129789599792) (lf 864785690750566444)) (node (node (lf 1270064574820999186) (lf 138002668584998) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 5436465223) (lf 104458302767136) (lf 5436465223) (lf 5436465223)) (lf 3293443) (lf 981894675969933370)) (node (node (lf 95668988559498) (lf 675616911396012040) (lf 95668988559498) (lf 95668988559498)) (lf 2023575) (lf 3195205) (lf 14228111444))) (node (node (node (lf 10000375941) (lf 1103496267310956556) (lf 10000375941) (lf 10000375941)) (node (lf 1432213955031851066) (lf 1071964470836232200) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 531485236082032678) (lf 100065759117336)) (node (node (lf 46730922074131) (lf 16844636192) (lf 46730922074131) (lf 46730922074131)) (node (lf 1646665) (lf 909808493555925012) (lf 1646665) (lf 1646665)) (lf 2007251) (lf 125355869110316)) (node (node (lf 15944663597068) (lf 1103512761998884906) (lf 15944663597068) (lf 15944663597068)) (node (lf 53331750412361) (lf 107756837699620) (lf 53331750412361) (lf 53331750412361)) (lf 3211535) (lf 15435874362)) (node (node (lf 16040452267) (lf 855765297221763080) (lf 16040452267) (lf 16040452267)) (lf 50033349713947) (lf 3318163) (lf 131956428636256))) (node (node (node (lf 1207006483456303108) (lf 1103489670777962516) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 4765294659) (lf 666609713886167052) (lf 4765294659) (lf 4765294659)) (lf 60480320979018) (lf 10201579544)) (node (node (lf 117108257235077) (lf 134706147213344) (lf 117108257235077) (lf 117108257235077)) (node (lf 12175328519692063694914) (lf 936831191234166806) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8523800631) (lf 116560312827956)) (node (node (lf 1297071879269613592) (lf 138001460543550) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 132505178579089) (lf 8781505956480817807402) (lf 132505178579089) (lf 132505178579089)) (lf 3244315) (lf 8855473088855513284672)) (node (node (lf 12148170915) (lf 84664543035400) (lf 12148170915) (lf 12148170915)) (lf 1576329145255452750) (lf 10201653272) (lf 137998104625160)))) (node (node (node (node (lf 548899) (lf 138001863180296) (lf 548899) (lf 548899)) (node (lf 531458844581478422) (lf 114354578292744) (lf 531458844581478422) (lf 531458844581478422)) (lf 7181492323) (lf 119856096297018)) (node (node (lf 1302667) (lf 1130511268676403222) (lf 1302667) (lf 1302667)) (node (lf 55531042086981) (lf 675621310382129172) (lf 55531042086981) (lf 55531042086981)) (lf 69826438291535) (lf 8855473069064303984668)) (node (node (lf 18143619768341) (lf 138004682096676) (lf 18143619768341) (lf 18143619768341)) (node (lf 114912724082829) (lf 882790194058133530) (lf 114912724082829) (lf 114912724082829)) (lf 69826371108926) (lf 123157516910646)) (node (node (lf 161635054706722) (lf 138003608223814) (lf 161635054706722) (lf 161635054706722)) (lf 5704925252) (lf 3309867) (lf 123158993305676))) (node (node (node (lf 7158066364012550996100) (lf 137998104821772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638576050203) (lf 4698013704) (lf 34638576050203) (lf 34638576050203)) (lf 1099008066820260036) (lf 15033491552)) (node (node (lf 5570207763) (lf 1130507970409906202) (lf 5570207763) (lf 5570207763)) (node (lf 7822338331541218279556) (lf 81368558370836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175177937) (lf 11543199788)) (node (node (lf 120407060603027) (lf 138004682096678) (lf 120407060603027) (lf 120407060603027)) (node (lf 6375989323) (lf 999906875724562464) (lf 6375989323) (lf 6375989323)) (lf 3178761) (lf 14227767354)) (node (node (lf 24741897609229) (lf 882782497342062600) (lf 24741897609229) (lf 24741897609229)) (lf 1745049) (lf 3227975) (lf 8855473103149164445786))) (node (node (node (lf 40133852209157) (lf 1103464382010146836) (lf 40133852209157) (lf 40133852209157)) (node (lf 105565935550622) (lf 936859778536783880) (lf 105565935550622) (lf 105565935550622)) (lf 16175128805) (lf 105563317338136)) (node (node (lf 46731190542357) (lf 16844718112) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535120437257) (lf 7674755343157132083220) (lf 44535120437257) (lf 44535120437257)) (lf 2023603) (lf 1035922480751755308)) (node (node (lf 86321998758028) (lf 134703328297008) (lf 86321998758028) (lf 86321998758028)) (node (lf 62127843418185) (lf 114354578571300) (lf 62127843418185) (lf 62127843418185)) (lf 3326223) (lf 8456585274)) (node (node (lf 167130062790700) (lf 999880487445102600) (lf 167130062790700) (lf 167130062790700)) (lf 122610245001371) (lf 3244399) (lf 15301689444))) (node (node (node (lf 112710479126669) (lf 1103496267847827476) (lf 112710479126669) (lf 112710479126669)) (node (lf 5570617411) (lf 7674512144379207122956) (lf 5570617411) (lf 5570617411)) (lf 16175177957) (lf 94568469331996)) (node (node (lf 117110136283269) (lf 138000118136868) (lf 117110136283269) (lf 117110136283269)) (node (lf 981897982156300482) (lf 936831191234248726) (lf 981897982156300482) (lf 981897982156300482)) (lf 16577781943) (lf 126455917625396)) (node (node (lf 1335331) (lf 1130525565012131902) (lf 1335331) (lf 1335331)) (node (lf 8265082710607389065360) (lf 936856480001851440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3244321) (lf 105561572851776)) (node (node (lf 819754100241744018) (lf 936833390257324040) (lf 819754100241744018) (lf 819754100241744018)) (lf 15101321423) (lf 10470088732) (lf 137998775795720)))) (node (node (node (node (lf 1204357) (lf 138002265882632) (lf 1204357) (lf 1204357)) (node (lf 1107989974220161174) (lf 104457765699592) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15369789603) (lf 918844284206678088)) (node (node (lf 1433735) (lf 1130514567211335702) (lf 1433735) (lf 1433735)) (node (lf 97926681115941660810297348) (lf 675621312663830548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1080995317645164718) (lf 85770363551772)) (node (node (lf 10268893333) (lf 134702925594662) (lf 10268893333) (lf 10268893333)) (node (lf 114912724033677) (lf 4697915424) (lf 114912724033677) (lf 114912724033677)) (lf 141303352131776) (lf 100064014712886)) (node (node (lf 58827831861283) (lf 1130517869235929162) (lf 58827831861283) (lf 58827831861283)) (lf 14295916741) (lf 3260721) (lf 131955086458956))) (node (node (node (lf 2483101701) (lf 134699570036748) (lf 2483101701) (lf 2483101701)) (node (lf 34088820228122) (lf 104458302767112) (lf 34088820228122) (lf 34088820228122)) (lf 56631493189671) (lf 1138794)) (node (node (lf 10134659219) (lf 1103492969715548186) (lf 10134659219) (lf 10134659219)) (node (lf 8412670172896167501956) (lf 936830091722539028) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 974931) (lf 105564659515436)) (node (node (lf 981870491076804746) (lf 1130511270018580522) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7449862223) (lf 122052099489824) (lf 7449862223) (lf 7449862223)) (lf 3293449) (lf 1080983764853276730)) (node (node (lf 24741830492172) (lf 999876089398525960) (lf 24741830492172) (lf 24741830492172)) (lf 15101239497) (lf 3162443) (lf 14630600794))) (node (node (node (lf 145140366901257) (lf 134700106809364) (lf 145140366901257) (lf 145140366901257)) (node (lf 1581121) (lf 1071971067906097160) (lf 1581121) (lf 1581121)) (lf 1892553) (lf 116558433779736)) (node (node (lf 83417800140907063963435012) (lf 16442245152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1646789) (lf 882787994900365334) (lf 1646789) (lf 1646789)) (lf 1859795) (lf 11543756844)) (node (node (lf 14966579355) (lf 138002265882672) (lf 14966579355) (lf 14966579355)) (node (lf 12396716465226540220488) (lf 130849266073638) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 3162391) (lf 109964048269376)) (node (node (lf 3691421747) (lf 82465788182536) (lf 3691421747) (lf 3691421747)) (lf 1126020317460381850) (lf 3187075) (lf 15435907174))) (node (node (node (lf 112711552835717) (lf 1130534358286712852) (lf 112711552835717) (lf 112711552835717)) (node (lf 14161584323) (lf 675616914617319436) (lf 14161584323) (lf 14161584323)) (lf 15906676909) (lf 10469457948)) (node (node (lf 7822230218758660702340) (lf 138001460477988) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 981896882577490058) (lf 7674728322658879438870) (lf 981896882577490058) (lf 981896882577490058)) (lf 2056429) (lf 981884780365168694)) (node (node (lf 6644097059) (lf 138001863196740) (lf 6644097059) (lf 6644097059)) (node (lf 6107603027) (lf 7674728344649111994430) (lf 6107603027) (lf 6107603027)) (lf 3227941) (lf 112163608428616)) (node (node (lf 29140413874196) (lf 104457765650440) (lf 29140413874196) (lf 29140413874196)) (lf 53332689952801) (lf 954857688062918700) (lf 16844587016)))) (node (node (node (node (lf 1204359) (lf 138003608223752) (lf 1204359) (lf 1204359)) (node (lf 12953510041) (lf 114354578309128) (lf 12953510041) (lf 12953510041)) (lf 1876069) (lf 1026932874287022156)) (node (node (lf 1695919) (lf 1130525562327777302) (lf 1695919) (lf 1695919)) (node (lf 125908377182403) (lf 7674539170375017906196) (lf 125908377182403) (lf 125908377182403)) (lf 1974385) (lf 98967589650476)) (node (node (lf 1269787) (lf 16442245158) (lf 1269787) (lf 1269787)) (node (lf 1062962225558880396) (lf 114354578309152) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3219847) (lf 981890277923356730)) (node (node (lf 783720904639398026) (lf 1130525566220091472) (lf 783720904639398026) (lf 783720904639398026)) (lf 1827027) (lf 3244351) (lf 125358553464916))) (node (node (node (lf 4630618117) (lf 134699570216972) (lf 4630618117) (lf 4630618117)) (node (lf 69823350956091) (lf 107756837699592) (lf 69823350956091) (lf 69823350956091)) (lf 65427854647335) (lf 85772107743256)) (node (node (lf 12013723795) (lf 1130525562596212762) (lf 12013723795) (lf 12013723795)) (node (lf 12027736546106405347394) (lf 7674701299961603538964) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 679987) (lf 116559775957036)) (node (node (lf 18143888236557) (lf 1103496269324222506) (lf 18143888236557) (lf 18143888236557)) (node (lf 14966972619) (lf 93463186325540) (lf 14966972619) (lf 14966972619)) (lf 3244301) (lf 123153758814266)) (node (node (lf 129753983303820) (lf 81366008102920) (lf 129753983303820) (lf 129753983303820)) (lf 1794139) (lf 3244369) (lf 14630764634))) (node (node (node (lf 1663115) (lf 134700106907668) (lf 1663115) (lf 1663115)) (node (lf 4362469408) (lf 666609712812425228) (lf 4362469408) (lf 4362469408)) (lf 131956832239816) (lf 126454038577176)) (node (node (lf 117108257235091) (lf 134704133701664) (lf 117108257235091) (lf 117108257235091)) (node (lf 58829979639883) (lf 82468069998614) (lf 58829979639883) (lf 58829979639883)) (lf 2007269) (lf 864790091615698996)) (node (node (lf 35736342732825) (lf 138004682096688) (lf 35736342732825) (lf 35736342732825)) (node (lf 123709085556937) (lf 107756837699622) (lf 123709085556937) (lf 123709085556937)) (lf 3293463) (lf 981890280339488832)) (node (node (lf 3959873587) (lf 82468069883912) (lf 3959873587) (lf 3959873587)) (lf 69825498701915) (lf 954846692946640920) (lf 16107044970))) (node (node (node (lf 7527046280383705464964) (lf 137998775910422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1613893) (lf 76970511826956) (lf 1613893) (lf 1613893)) (lf 62129856929895) (lf 109961632350236)) (node (node (lf 1252030384833749010) (lf 16844898340) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 44535388921869) (lf 999881586957139990) (lf 44535388921869) (lf 44535388921869)) (lf 140754267570412) (lf 8043645207327418089526)) (node (node (lf 15235113123) (lf 1130525565414785092) (lf 15235113123) (lf 15235113123)) (node (lf 14295916739) (lf 8191291225207982391364) (lf 14295916739) (lf 14295916739)) (lf 3211559) (lf 125357748158536)) (node (node (lf 1499191) (lf 114354578259976) (lf 1499191) (lf 1499191)) (lf 15101321425) (lf 11543830572) (lf 16844636168))))) (node (node (node (node (node (lf 548869) (lf 134702925594632) (lf 548869) (lf 548869)) (node (lf 531458844581576742) (lf 107756703219720) (lf 531458844581576742) (lf 531458844581576742)) (lf 6913040483) (lf 12214919222)) (node (node (lf 1302673) (lf 137998776008726) (lf 1302673) (lf 1302673)) (node (lf 46734412161093) (lf 8191237151226128269324) (lf 46734412161093) (lf 46734412161093)) (lf 69826438324327) (lf 123155772080156)) (node (node (lf 12282224791) (lf 134705073340452) (lf 12282224791) (lf 12282224791)) (node (lf 43985633050636) (lf 936833390257373210) (lf 43985633050636) (lf 43985633050636)) (lf 69826908110942) (lf 116560447045686)) (node (node (lf 10773348927598900822020) (lf 134704133701702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14698569875) (lf 3162411) (lf 13422805064))) (node (node (node (lf 1335443) (lf 1130488178260787212) (lf 1335443) (lf 1335443)) (node (lf 105565331554456) (lf 936842186350477320) (lf 105565331554456) (lf 105565331554456)) (lf 15906676963) (lf 14630871130)) (node (node (lf 1543675923) (lf 137999044362266) (lf 1543675923) (lf 1543675923)) (node (lf 117111747289221) (lf 81368558338068) (lf 117111747289221) (lf 117111747289221)) (lf 16175194349) (lf 981879282807029804)) (node (node (lf 1270064576834273307) (lf 134705073340454) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 6376005711) (lf 107756837699616) (lf 6376005711) (lf 6376005711)) (lf 3318163) (lf 13422362682)) (node (node (lf 1417261) (lf 693631310173929480) (lf 1417261) (lf 1417261)) (lf 135254830104726) (lf 3227973) (lf 123159932829786))) (node (node (node (lf 13221601413) (lf 1130517865075179532) (lf 13221601413) (lf 13221601413)) (node (lf 1432213954964701238) (lf 111055641034760) (lf 1432213954964701238) (lf 1432213954964701238)) (lf 16040911075) (lf 900803493190123544)) (node (node (lf 29139004465171) (lf 134701583253536) (lf 29139004465171) (lf 29139004465171)) (node (lf 44535120453701) (lf 936830091722801172) (lf 44535120453701) (lf 44535120453701)) (lf 2007219) (lf 1035922479409578028)) (node (node (lf 86322065875085) (lf 1130534359763107882) (lf 86322065875085) (lf 86322065875085)) (node (lf 62127843434569) (lf 936856480001851428) (lf 62127843434569) (lf 62127843434569)) (lf 3244303) (lf 126452293746746)) (node (node (lf 16040583343) (lf 882786895388639240) (lf 16040583343) (lf 16040583343)) (lf 51683154083914) (lf 3342687) (lf 15033417824))) (node (node (node (lf 1207006484530044932) (lf 134700107087892) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 5033730115) (lf 7010429357724455305228) (lf 5033730115) (lf 5033730115)) (lf 60480320978986) (lf 774704901707366428)) (node (node (lf 99516339626117) (lf 138004682096672) (lf 99516339626117) (lf 99516339626117)) (node (lf 120410416455883) (lf 7674611229068567592982) (lf 120410416455883) (lf 120410416455883)) (lf 7986798647) (lf 119858847760436)) (node (node (lf 1297089471455658008) (lf 1130514569895690302) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 132506252353737) (lf 909820588183830570) (lf 132506252353737) (lf 132506252353737)) (lf 3277083) (lf 126456722931776)) (node (node (lf 12148170899) (lf 84664945688584) (lf 12148170899) (lf 12148170899)) (lf 1576329145188302926) (lf 10201686040) (lf 134700106678280)))) (node (node (node (node (lf 1161964990027153412) (lf 16442245128) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12819292339) (lf 122052099211272) (lf 12819292339) (lf 12819292339)) (lf 106993846205060452603936802) (lf 1138746)) (node (node (lf 1433739) (lf 134700241305622) (lf 1433739) (lf 1433739)) (node (lf 55531042021381) (lf 675621310516346900) (lf 55531042021381) (lf 55531042021381)) (lf 13503521126143666995278) (lf 126454307012636)) (node (node (lf 13745439023113) (lf 138000118136870) (lf 13745439023113) (lf 13745439023113)) (node (lf 130305886871749) (lf 909811792090808346) (lf 130305886871749) (lf 130305886871749)) (lf 17248952545) (lf 125356540198966)) (node (node (lf 161635054829607) (lf 134706147213382) (lf 161635054829607) (lf 161635054829607)) (lf 5704925204) (lf 3178801) (lf 125358016593996))) (node (node (node (lf 1089541) (lf 134699569954828) (lf 1089541) (lf 1089541)) (node (lf 32439015923739) (lf 114354578391048) (lf 32439015923739) (lf 32439015923739)) (lf 1892455) (lf 15301927012)) (node (node (lf 1812127763) (lf 1130511268944838682) (lf 1812127763) (lf 1812127763)) (node (lf 8412634141899923931268) (lf 909808493555646484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17248952529) (lf 94566456180780)) (node (node (lf 711654513434574986) (lf 138000118186026) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7449731147) (lf 1071964470836232224) (lf 7449731147) (lf 7449731147)) (lf 3211529) (lf 1008926169741606970)) (node (node (lf 26941055082509) (lf 76970511663112) (lf 26941055082509) (lf 26941055082509)) (lf 1843401) (lf 3260743) (lf 126458467762266))) (node (node (node (lf 145137145552900) (lf 1130485979774369812) (lf 145137145552900) (lf 145137145552900)) (node (lf 105565935485086) (lf 999910174259494920) (lf 105565935485086) (lf 105565935485086)) (lf 15504023753) (lf 109961363914776)) (node (node (lf 46730922074117) (lf 138001460477984) (lf 46730922074117) (lf 46730922074117)) (node (lf 43985364631620) (lf 8191291198819703324692) (lf 43985364631620) (lf 43985364631620)) (lf 2056419) (lf 11543593004)) (node (node (lf 10537304204) (lf 138001863180336) (lf 10537304204) (lf 10537304204)) (node (lf 62128917192781) (lf 122052099489828) (lf 62128917192781) (lf 62128917192781)) (lf 3195157) (lf 16107044922)) (node (node (lf 167133284016172) (lf 1071938082556772360) (lf 167133284016172) (lf 167133284016172)) (lf 1126021967331868874) (lf 3285391) (lf 131956697071716))) (node (node (node (lf 112711552868493) (lf 1130517865612050452) (lf 112711552868493) (lf 112711552868493)) (node (lf 5570650179) (lf 8191020978444014092300) (lf 5570650179) (lf 5570650179)) (lf 16175177933) (lf 98966515908636)) (node (node (lf 6641530511650192507012) (lf 16442064932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8043708269824413548682) (lf 7231979443291280621590) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023607) (lf 12080463924)) (node (node (lf 2617548835) (lf 1103512763341062206) (lf 2617548835) (lf 2617548835)) (node (lf 8855378520966094717072) (lf 111055641034800) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3277089) (lf 131954281152576)) (node (node (lf 1482805) (lf 2416181256) (lf 1482805) (lf 1482805)) (lf 14967070879) (lf 10470121500) (lf 134700509380616)))) (node (node (node (node (lf 1335429) (lf 134704133701640) (lf 1335429) (lf 1335429)) (node (lf 12953510069) (lf 107756703236104) (lf 12953510069) (lf 12953510069)) (lf 15504007363) (lf 1026930675263766600)) (node (node (lf 1695879) (lf 1103496267982045206) (lf 1695879) (lf 1695879)) (node (lf 117111478853827) (lf 7674521155976508391444) (lf 117111478853827) (lf 117111478853827)) (lf 131957436039342) (lf 131951865233436)) (node (node (lf 10268893333) (lf 138001460477990) (lf 10268893333) (lf 10268893333)) (node (lf 130306155323533) (lf 114354578292768) (lf 130306155323533) (lf 130306155323533)) (lf 3162371) (lf 131953610063926)) (node (node (lf 1342104577746755618) (lf 1130525565817438282) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 14295916693) (lf 3309873) (lf 13691240524))) (node (node (node (lf 4630585349) (lf 1130507969470382092) (lf 4630585349) (lf 4630585349)) (node (lf 32438948806682) (lf 936853181466918920) (lf 32438948806682) (lf 32438948806682)) (lf 65428391780423) (lf 16107233392)) (node (node (lf 10403094675) (lf 1130514567479771162) (lf 10403094675) (lf 10403094675)) (node (lf 56629748359235) (lf 7453250299084138692628) (lf 56629748359235) (lf 56629748359235)) (lf 974899) (lf 864785694911365164)) (node (node (lf 981871590588432522) (lf 134701583482922) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14027448523) (lf 936859778536783904) (lf 14027448523) (lf 14027448523)) (lf 3326217) (lf 14630469690)) (node (node (lf 130303739125901) (lf 1071933684510195720) (lf 130303739125901) (lf 130303739125901)) (lf 15101239449) (lf 3195211) (lf 119855224012890))) (node (node (node (lf 1155211) (lf 134700106825748) (lf 1155211) (lf 1155211)) (node (lf 35738356162593) (lf 1071978764487606280) (lf 35738356162593) (lf 35738356162593)) (lf 1974501) (lf 119856968712216)) (node (node (lf 83418980732527781374738436) (lf 16844898336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1712329) (lf 82468069965846) (lf 1712329) (lf 1712329)) (lf 1859763) (lf 819754095341912116)) (node (node (lf 12819095703) (lf 134704133701680) (lf 12819095703) (lf 12819095703)) (node (lf 12396716473473078771788) (lf 882809985133166630) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 3211543) (lf 112163071557696)) (node (node (lf 3959857203) (lf 82465922400264) (lf 3959857203) (lf 3959857203)) (lf 9224371956382669815962) (lf 3219847) (lf 126452293779558))) (node (node (node (lf 112711552966797) (lf 1130488178931875862) (lf 112711552966797) (lf 112711552966797)) (node (lf 15235326147) (lf 7674521151578461880332) (lf 15235326147) (lf 15235326147)) (lf 15906480301) (lf 85770363158556)) (node (node (lf 7822230220957683957892) (lf 134703328296996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 981897982089117834) (lf 8191237156723686408214) (lf 981897982089117834) (lf 981897982089117834)) (lf 2105589) (lf 100062672142390)) (node (node (lf 3422904355) (lf 1103496271069052996) (lf 3422904355) (lf 3422904355)) (node (lf 6107586579) (lf 936853181466984510) (lf 6107586579) (lf 6107586579)) (lf 3260709) (lf 116561655005256)) (node (node (lf 3557064724) (lf 107756703186952) (lf 3557064724) (lf 3557064724)) (lf 6510329936) (lf 1008900883591462956) (lf 16441966600)))) (node (node (node (node (lf 1335431) (lf 134706147213320) (lf 1335431) (lf 1335431)) (node (lf 1499289) (lf 122052099227656) (lf 1499289) (lf 1499289)) (lf 6778798148) (lf 1080976069815566412)) (node (node (lf 7600842271574581133446) (lf 1103512760656707606) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 125907840344261) (lf 81366276636692) (lf 125907840344261) (lf 125907840344261)) (lf 62129856716849) (lf 819749694074175532)) (node (node (lf 50031738724379) (lf 16844898342) (lf 50031738724379) (lf 50031738724379)) (node (lf 1062963875027648652) (lf 93463186325536) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3252619) (lf 105560230330426)) (node (node (lf 783720904639398026) (lf 1130534362313244752) (lf 783720904639398026) (lf 783720904639398026)) (lf 1728663) (lf 3277119) (lf 126458065109076))) (node (node (node (lf 2483200005) (lf 137998105100300) (lf 2483200005) (lf 2483200005)) (node (lf 69823350956087) (lf 909834881834975240) (lf 69823350956087) (lf 69823350956087)) (lf 531485236082262086) (lf 94568200896536)) (node (node (lf 14161207443) (lf 1130534358689366042) (lf 14161207443) (lf 14161207443)) (node (lf 1468229558448218178) (lf 882786895523250196) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 64877763379250) (lf 8486484153190006341676)) (node (node (lf 15944730714125) (lf 1130517867088445482) (lf 15944730714125) (lf 15944730714125)) (node (lf 16040714443) (lf 882809985133166628) (lf 16040714443) (lf 16040714443)) (lf 3260685) (lf 15301640250)) (node (node (lf 129753983303820) (lf 81366276538376) (lf 129753983303820) (lf 129753983303820)) (lf 52232909905995) (lf 3293521) (lf 125359358771296))) (node (node (node (lf 1155085) (lf 137998641790996) (lf 1155085) (lf 1155085)) (node (lf 17248559295) (lf 666609713080860684) (lf 17248559295) (lf 17248559295)) (lf 61030076801067) (lf 10201415704)) (node (node (lf 99516339626131) (lf 138002668584992) (lf 99516339626131) (lf 99516339626131)) (node (lf 58829979607107) (lf 936831191234150422) (lf 58829979607107) (lf 58829979607107)) (lf 2007253) (lf 105565196386356)) (node (node (lf 53328528777241) (lf 1103489673596534846) (lf 53328528777241) (lf 53328528777241)) (node (lf 132505178579145) (lf 936856480001851430) (lf 132505178579145) (lf 132505178579145)) (lf 3326231) (lf 123158187999296)) (node (node (lf 3959840803) (lf 936831191234035720) (lf 3959840803) (lf 3959840803)) (lf 69825498701903) (lf 981868290710913048) (lf 1032298))) (node (node (node (lf 7527046286980976582794) (lf 134700241043478) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 46734143692867) (lf 936825693675978764) (lf 46734143692867) (lf 46734143692867)) (lf 69826572574827) (lf 112160655638556)) (node (node (lf 152833727062034) (lf 134703730999332) (lf 152833727062034) (lf 152833727062034)) (node (lf 42336231399437) (lf 1071939182068809750) (lf 42336231399437) (lf 42336231399437)) (lf 69826975227999) (lf 864791191127326774)) (node (node (lf 29140078338083) (lf 1103512763743715396) (lf 29140078338083) (lf 29140078338083)) (lf 1794259) (lf 3227943) (lf 1035937872572366920)) (node (node (lf 34638307680295) (lf 122052099178504) (lf 34638307680295) (lf 34638307680295)) (lf 17248821471) (lf 11543863340) (lf 134701583253512))))) (node (node (node (node (node (lf 286739) (lf 138001460477960) (lf 286739) (lf 286739)) (node (lf 531458844581576726) (lf 4697915400) (lf 531458844581576726) (lf 531458844581576726)) (lf 7181475939) (lf 12214951990)) (node (node (lf 1433745) (lf 1130507970141470742) (lf 1433745) (lf 1433745)) (node (lf 55530505183301) (lf 909804095509413900) (lf 55530505183301) (lf 55530505183301)) (lf 61030076833871) (lf 125354795368476)) (node (node (lf 6715326495144419672198) (lf 138003608223780) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 114912724082885) (lf 84667093352474) (lf 114912724082885) (lf 114912724082885)) (lf 69826908110910) (lf 119858981978166)) (node (node (lf 56628540137507) (lf 138002668585030) (lf 56628540137507) (lf 56628540137507)) (lf 1744981) (lf 3195179) (lf 116561923440716))) (node (node (node (lf 1597587) (lf 137998104789004) (lf 1597587) (lf 1597587)) (node (lf 34638576115755) (lf 999892582073188360) (lf 34638576115755) (lf 34638576115755)) (lf 15369789637) (lf 1035951068658057312)) (node (node (lf 1812111379) (lf 1130496975293464602) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182341) (lf 936830091722489876) (lf 125908377182341) (lf 125908377182341)) (lf 17248952559) (lf 1035922479140782124)) (node (node (lf 1270064576834265106) (lf 138003608223782) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 7449747535) (lf 909834881834975264) (lf 7449747535) (lf 7449747535)) (lf 3326211) (lf 13690830906)) (node (node (lf 26941055131685) (lf 76967961526280) (lf 26941055131685) (lf 26941055131685)) (lf 1843413) (lf 3162439) (lf 125358956118106))) (node (node (node (lf 13221666949) (lf 1130525561656688652) (lf 13221666949) (lf 13221666949)) (node (lf 864796144030826654) (lf 114354578571272) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577847527) (lf 10201022488)) (node (node (lf 46732801122323) (lf 138000118136864) (lf 46732801122323) (lf 46732801122323)) (node (lf 40136939708425) (lf 999880487445512212) (lf 40136939708425) (lf 40136939708425)) (lf 2056439) (lf 8855473077860397006892)) (node (node (lf 10537353364) (lf 134702925594672) (lf 10537353364) (lf 10537353364)) (node (lf 62128917192783) (lf 999906875724562468) (lf 62128917192783) (lf 62128917192783)) (lf 3260687) (lf 131948912394298)) (node (node (lf 130854635823274) (lf 81368558239752) (lf 130854635823274) (lf 130854635823274)) (lf 51683154083866) (lf 3162467) (lf 1035953265735155812))) (node (node (node (lf 1207006484530167821) (lf 137998641971220) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 5570601027) (lf 666609715362562060) (lf 5570601027) (lf 5570601027)) (lf 60480320782378) (lf 7379472334386467536924)) (node (node (lf 117108525670533) (lf 16441983012) (lf 117108525670533) (lf 117108525670533)) (node (lf 120410282221763) (lf 882787994900496406) (lf 120410282221763) (lf 120410282221763)) (lf 1684415537855905846) (lf 123157382692916)) (node (node (lf 1297089473536073756) (lf 1103496270666399806) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 132506252353681) (lf 936842186350706730) (lf 132506252353681) (lf 132506252353681)) (lf 3178785) (lf 1080969471202246720)) (node (node (lf 12282388643) (lf 882790193923571720) (lf 12282388643) (lf 12282388643)) (lf 15101321435) (lf 83571944439832) (lf 137998641561608)))) (node (node (node (node (lf 1106053) (lf 16844898312) (lf 1106053) (lf 1106053)) (node (lf 12282388631) (lf 130849265975304) (lf 12282388631) (lf 12282388631)) (lf 15504023779) (lf 918839886160166976)) (node (node (lf 1695883) (lf 137998776188950) (lf 1695883) (lf 1695883)) (node (lf 97926090784102505085681668) (lf 675621311187435540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131957436235982) (lf 1035913684658733084)) (node (node (lf 18143619768329) (lf 16442064934) (lf 18143619768329) (lf 18143619768329)) (node (lf 112713566560397) (lf 936833390257684506) (lf 112713566560397) (lf 112713566560397)) (lf 17248952513) (lf 126456051843126)) (node (node (lf 1400875) (lf 138004682096710) (lf 1400875) (lf 1400875)) (lf 46734747664404) (lf 3211569) (lf 126457528238156))) (node (node (node (lf 872488965) (lf 137998104838156) (lf 872488965) (lf 872488965)) (node (lf 34088820293674) (lf 122052099309576) (lf 34088820293674) (lf 34088820293674)) (lf 61029808365639) (lf 1080990363466727526)) (node (node (lf 3422740499) (lf 134700509741082) (lf 3422740499) (lf 3422740499)) (node (lf 8412670170696942895236) (lf 936830091722522644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1153054011731837136) (lf 8043645201829859950636)) (node (node (lf 8043492070650799079562) (lf 1103486373719425066) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6375989319) (lf 111055641034784) (lf 6375989319) (lf 6375989319)) (lf 3227913) (lf 1035947767908483130)) (node (node (lf 26391299309604) (lf 909804095508938760) (lf 26391299309604) (lf 26391299309604)) (lf 1843353) (lf 3293511) (lf 1035947769519194202))) (node (node (node (lf 1188989885655097348) (lf 1130488178797658132) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 864796144030826654) (lf 1071967769371164680) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892581) (lf 900803496814116888)) (node (node (lf 46732801155093) (lf 134703328296992) (lf 46732801155093) (lf 46732801155093)) (node (lf 43985364615176) (lf 8781587009179482718228) (lf 43985364615176) (lf 43985364615176)) (lf 2056403) (lf 94566456573996)) (node (node (lf 10671579287) (lf 16442245168) (lf 10671579287) (lf 10671579287)) (node (lf 62128917192777) (lf 999913472794427428) (lf 62128917192777) (lf 62128917192777)) (lf 3227925) (lf 131949851967546)) (node (node (lf 167133284139057) (lf 693636807732150280) (lf 167133284139057) (lf 167133284139057)) (lf 1126021967331868826) (lf 3162487) (lf 15301853284))) (node (node (node (lf 95118293049477) (lf 1103503964429336596) (lf 95118293049477) (lf 95118293049477)) (node (lf 6644392003) (lf 8781316788803793485836) (lf 6644392003) (lf 6644392003)) (lf 16175177901) (lf 100066027552796)) (node (node (lf 7822122132367603810436) (lf 16844718116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 927853687049044106) (lf 7674701301061115166742) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056411) (lf 131953475846196)) (node (node (lf 2885984291) (lf 1130534361105285182) (lf 2885984291) (lf 2885984291)) (node (lf 8855446076609906933904) (lf 114354578571312) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3178789) (lf 1080969472141819968)) (node (node (lf 3557179428) (lf 2550398984) (lf 3557179428) (lf 3557179428)) (lf 1008928926708908190) (lf 94567328596012) (lf 137999044263944)))) (node (node (node (node (lf 1597573) (lf 138002668584968) (lf 1597573) (lf 1597573)) (node (lf 1499317) (lf 4697931784) (lf 1499317) (lf 1499317)) (lf 15504007331) (lf 13422878792)) (node (node (lf 1433759) (lf 1130517865746268182) (lf 1433759) (lf 1433759)) (node (lf 117111747289283) (lf 693635708891643924) (lf 117111747289283) (lf 117111747289283)) (lf 1080995317645164718) (lf 1080949680932519964)) (node (node (lf 1253527) (lf 134703328296998) (lf 1253527) (lf 1253527)) (node (lf 1062963875027697860) (lf 107756703236128) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3187075) (lf 12214845494)) (node (node (lf 1342130966025822242) (lf 1103512764146368586) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 14295802005) (lf 3326257) (lf 119860995244116))) (node (node (node (lf 1409392645) (lf 1103489670241091596) (lf 1409392645) (lf 1409392645)) (node (lf 1564735) (lf 999903577189629960) (lf 1564735) (lf 1564735)) (lf 65428391780391) (lf 16107266160)) (node (node (lf 12013707411) (lf 1103496268250480666) (lf 12013707411) (lf 12013707411)) (node (lf 56630151028807) (lf 909808493555744788) (lf 56630151028807) (lf 56630151028807)) (lf 811091) (lf 109962706092076)) (node (node (lf 1286173) (lf 138000118366250) (lf 1286173) (lf 1286173)) (node (lf 14966989007) (lf 999913472794427424) (lf 14966989007) (lf 14966989007)) (lf 3178765) (lf 119855223881786)) (node (node (lf 11611226252) (lf 675621309442588680) (lf 11611226252) (lf 11611226252)) (lf 15101141145) (lf 3244363) (lf 131956025983066))) (node (node (node (lf 1269899) (lf 137998641709076) (lf 1269899) (lf 1269899)) (node (lf 4362584112) (lf 5534689831825006821388) (lf 4362584112) (lf 4362584112)) (lf 1876169) (lf 123155503644696)) (node (node (lf 83418980840616371454885892) (lf 134703730999328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1663051) (lf 936831191234117654) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 100067638165556)) (node (node (lf 14966579351) (lf 138002668585008) (lf 14966579351) (lf 14966579351)) (node (lf 12396716473473078771784) (lf 936853181466918950) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 3227927) (lf 116561118134336)) (node (node (lf 3557187619) (lf 82466593488904) (lf 3557187619) (lf 3557187619)) (lf 1826911) (lf 774702707851493400) (lf 131956831289446))) (node (node (node (lf 6346382602072256233604) (lf 137998775877654) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15235375299) (lf 693631313126834188) (lf 15235375299) (lf 15235375299)) (lf 1080994217999302828) (lf 7379562406379015110684)) (node (node (lf 7822230220957885309060) (lf 138001863180324) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1679437) (lf 8781532967083465801750) (lf 1679437) (lf 1679437)) (lf 2105581) (lf 1080963973643714614)) (node (node (lf 6644129827) (lf 1130517868833275972) (lf 6644129827) (lf 6644129827)) (node (lf 1745107) (lf 7674755366246876266558) (lf 1745107) (lf 1745107)) (lf 3309861) (lf 119860189937736)) (node (node (lf 12148170901) (lf 4697882632) (lf 12148170901) (lf 12148170901)) (lf 6510329888) (lf 1026915282100977708) (lf 16844619784)))) (node (node (node (node (lf 1597575) (lf 138004682096648) (lf 1597575) (lf 1597575)) (node (lf 1581237) (lf 130849265991688) (lf 1581237) (lf 1581237)) (lf 6778798116) (lf 13691314252)) (node (node (lf 14026940557) (lf 1130534358420930582) (lf 14026940557) (lf 14026940557)) (node (lf 112713432342661) (lf 81366410854420) (lf 112713432342661) (lf 112713432342661)) (lf 7584202832) (lf 100067101294636)) (node (node (lf 50031738707987) (lf 138002265882662) (lf 50031738707987) (lf 50031738707987)) (node (lf 1695823) (lf 4698013728) (lf 1695823) (lf 1695823)) (lf 3260675) (lf 12885426234)) (node (node (lf 95669055742090) (lf 1130534363252768862) (lf 95669055742090) (lf 95669055742090)) (lf 2023647) (lf 3350935) (lf 14227947604))) (node (node (node (lf 4630683653) (lf 1103492968776024076) (lf 4630683653) (lf 4630683653)) (node (lf 69823216705591) (lf 936856480001851400) (lf 69823216705591) (lf 69823216705591)) (lf 531485236082262054) (lf 98966247473176)) (node (node (lf 12013756563) (lf 16441966624) (lf 12013756563) (lf 12013756563)) (node (lf 1468229558850879559) (lf 7674728321559367811092) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 2023669) (lf 119858310889516)) (node (node (lf 18143888187405) (lf 1103503965905731626) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040845519) (lf 936853181466918948) (lf 16040845519) (lf 16040845519)) (lf 3293453) (lf 126450951569466)) (node (node (lf 15839109260) (lf 81366410756104) (lf 15839109260) (lf 15839109260)) (lf 52232909905947) (lf 3342673) (lf 126458870415456))) (node (node (node (lf 42334217805837) (lf 1103486372243030036) (lf 42334217805837) (lf 42334217805837)) (node (lf 17181450430) (lf 666609713215078412) (lf 17181450430) (lf 17181450430)) (lf 61030076604459) (lf 131951596797976)) (node (node (lf 117108525670547) (lf 134705073340448) (lf 117108525670547) (lf 117108525670547)) (node (lf 12175256455500821782594) (lf 882787994900414486) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 2007221) (lf 109963242962996)) (node (node (lf 53330676293661) (lf 1130511271360757822) (lf 53330676293661) (lf 53330676293661)) (node (lf 132506252353741) (lf 114354578571302) (lf 132506252353741) (lf 132506252353741)) (lf 3162395) (lf 125357211287616)) (node (node (lf 3959840787) (lf 999881586956746760) (lf 3959840787) (lf 3959840787)) (lf 69825364451407) (lf 1008889888475185176) (lf 16107159664))) (node (node (node (lf 7527046286980775231620) (lf 137998775926806) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 46734412128323) (lf 76970511859724) (lf 46734412128323) (lf 46734412128323)) (lf 62129856929871) (lf 116558702215196)) (node (node (lf 152835740336151) (lf 138002265882660) (lf 152835740336151) (lf 152835740336151)) (node (lf 44535388872717) (lf 7674755344256643710998) (lf 44535388872717) (lf 44535388872717)) (lf 69826975227967) (lf 105565330604086)) (node (node (lf 55528894341157) (lf 1130534361507938372) (lf 55528894341157) (lf 55528894341157)) (lf 1728707) (lf 3260711) (lf 126457259802696)) (node (node (lf 34638307581975) (lf 130849265942536) (lf 34638307581975) (lf 34638307581975)) (lf 17248821457) (lf 12080701492) (lf 138000118136840))))))
set_option maxRecDepth 524288 in
private def p23051 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f12217c1551786064c0b3842f0cd3229421c88b0885f059c2e58193046e19a422f86c5123a10d4217845f0d011b1619683c1123a09a417186bd976e16d2334c1670b96117c0c98237086e10c433486818d020f0c28484bd045a1d2a340c4ef0f6519a60b385cb08be13bc1e087b28b97064c0b3890d0b9310e449b448d82e230b4241c1970af617542c3435d982615f20c9c167183e13cc27884cd098e11241ae86810cd2064c0d384830d7a12bc22a8bcb091a117c47f448d98a21df424687c70b92172c28d851d0b6a15f4616891d123e09a417082870845120e0d3874103221f5424180810a8a14742be8c2d11d11af661387d0832713cc340818f0372064a353c47d0f5d064e3348681098e13342248c1f02ce13cc27886a70d8a1b2c363819308be12242578bcb180e247a334c681098e133422481551786059c60f84ef17fa05246258c5f03521af435386c50cd2064c08e8c071149317e615882e989713bc18f832706660cc4628883d130e262c02d82f103520fbc1af86c68d03131c266844902aa2f0c0b384ef188e243449b87ff0662312c418802f0a4a0b24163893d12662e2449c8831114e13bc0a488c70276317434482d90d01317609d8c5b8102018c62cc5410ba614da625cc59188e1ffc49b805518960b24163893d1266027c189804500f5316662384f30371315e1cb814698ab06b40e64c5382da30fe5e6818a8e831d1423e873e8d1713bc3d58741023a1a2a1aec1670586314c5fe8ba906ba20c4486893706621ffc292c02f181e01440c5852b0016145c2d382ba86bb314c5fe82c3098e13342248167183e13bc61f852500b60cd4178835d18aa06a4363c6c50d9611f43634c55905e20f43f18c2d0662303a629c2c3183e059c6258c3f0a4a2f2e19a8bca8a4b1494628c32d0662260a292c525189f2474615cbcd185914966278c2d0b02303c29288130b5e30aa627c91f04d20aec626c5b10a530204294854a981f15e42c085170a4a14ac2d78c0e9897311c622816698932f340c64c4782aa07045ee4c45926e1ffc1988c43810215042a285170a3a14ac2d58c0f981e0142620c5d10b5530fe26384cd089213cc27884af186530f63e8874103220732619cc33064e12743e887411877064461ccbbf039930de28b8c358a820202619c923130e30b419885810a4a16bc15f4c31831630be0b581a2985b05c40c54c2b84d20aea614c43918412f2e02a84ef1795309e0c88740984309a41604c1f82ce30846138155183d309e4888167184e24b40b88c29031610e44a84c2998422f32613c1c11805309621c82ba984707040d14c21866225425e1c0571785307e46588ef1006302c4424c1d8662262a5f2c0a3015a2f944534c1b809a000407d4c1980c2072c60bc539182317542c7476f982202023b3c5d10aad1d8e3b78767090a1d8a60ac557182717442a24c118a8e2e6c07d45958a4a1652607c005057530362e98552981700cc604c10f180301345ddc081177614aa2b2c5cd0ac923de47b87f7058e23ea290cb9d0395059e4ad890b125605b40b381a509e606e460381c1180201540d1801d0a420c7c5d7809d02b2267a603c08117821514129851d049215f40fd8188980b174c2bc4c0384a208641264c0197fa059a5ffc5d50ac12ff627981be8a43059c27981bf02ce0214043824d12b6094c0d2809f0a4226725fdc30f0616263c4bf899d04c60b145fb4bf98ba6169a5fbc32317eb02042a2851d0b560ae25f9c5d50a852fc60408bbb0acd2fbe2778bed80ae04c25d9cbb302760154424416792b62ea44a28167034e242a5f5c0ad17d302042a28be78a3a155c07e4be582a22e8a5f1c00100992f8608780fb03122f7e2ac85cd0afd2f2607d804d0aa6174c295454d8baa15325d4c0591791059e0b38ba897bb08441284bdb82e22f665e6818897af14745e7c54501012f2e18582f097532f2c5e7889f02ce09340e0894517ae028c0568ba882cf2f3c1298bd9010e023404d816697b32f3c5ec4b9980b62e625ecc21904a1059e4ad816711c92f5e12481fb020224ac5eac55b02e206245e9c5250b012f462038462979f133c263815902aa0e925e6c581010214942a44bcb842209225e1c4ef17852f260e0819e978f015c5e14bc582e206225e1c0b902692f060e58bbf81022ef62c68bbb8ba61502290c1cb0b1a145c2a080810646263a0b3c4ef039616342c985170a4215042b68081175e267c1f783f102ce04dc5d9813111792ee60918561176f146c5dac54301012ece09b8139027621cc4248bb1808601da5d7c32f131d2eb6042808704a12eae1cb80f297532e8c45e4ba789c2141a5d2c341062d2e8e277824b80ae04d2124c24b012e09225d0c1c5093202641264141823a05025cfc4e30a1116860b08258896703040f8443f82be09621b8c4a509f5066e0e0819a84cf0f1420e841f0966099c020843f02da0dc21bac47105460c5a1b8c37306ea0a3c00685a10ba614521b4c36901120dc25cec5790ba616322ccc5d30b312e6e2e6855897330cec17a4b97867e02725cac32106a92e4e19b836e9723169c5c7c5d30b712e3640983c110352e2e28884fa9713016c1388307066a0bb25c3c4cf098613ea5c2c1c3033d2e0e23a84fa87930b641e4447f88fe02025c0c1db047208ba5bfc1c9035d2df61a5834f0f15) (q (ReplayFast.packedGroup 6 0x4c627781dd176e17e42418bc30916252444388cd0262025c04c815312d61bf449881a300520bd4479896506561bd237ec6fd12de125424d8c390ed70cbc4b146fd866631b2098cbc3091623342fc84ef026a04c40128027016a053437e89310ed61f1c4b78c6d063e0cb417a896498db02042a185d50b0e065c0b889148f8f131c2678ba9067e0e923b5c9491262026c0e38915091a05c42168197091e161c24d87c68dfb2f0c44384ef0daa068c03a809b038623cc178896f12ca0cb437acc0b100d1b3e0d1893089172f0c27886cf18da122a367c4d1098e084c37a4483976e22ac24186cf0deb094c37e86f50e951b3e2788bb71156120c245c25f0e25120e24588a9176e22ac0ee81fb114a120c0e188bd114209545e0833111611ac60ea82348d531aa4367823b0d61120e453817109062f12389c6fd0e39122e5db84f104be122a2fcc4f300b201540dd85f8891722845db88a5115222ac0ee82550e3a1dac0e58bc1047e164418f85d10afa06345d4848b11791bf637e8239047e1daa37ec71304761bf237ac23d0de907760ee87488a5f1744297804c98df13c42798c6b86be12ba2c7c1990b12161c2e885d50afa163c5e28c2d047a10b45e6c1cf0936123a36ac0570da920e663286db82a2094236ac1a1033e009404b8ba283bb20e411b8c6f046a07740ed81d5179a2f0c635823b0daa1b6c10b86fc979b069427788a700b206840cf80290136070c17a88a5117a22d40c4832d179931c62a4808098df31bc45181a7115131be11b8c6f047e08e43b584f104bd31be11b8bc30e2231b626884c7042531ae26884c704261c4a41cc2310466077c0ed81d51072201c63187ee907320e445588cd1786221c0878c6a9787053c5e14c6b98d2013429585d30af22f1448a4c6780ae13bc6334c6980ae13bc0178031106a2184633c0b5028a04ca41ccc6518c61b54126809902aa056443a88bb1142043c07d85530ab2174c2e6852b0a8e0204197832b064a20e445a46d58432087c36a4c65838a064a631c15118c3064c0e28c0298bf076c11f82309897043c086885098930714623c339187b12a424a4c3b914e117c45a4b8d971a1fba60fc3390139303e19f83ee97cb2f940804bdd84d200325d8c32f1239213e0aa8bdc904f02140458bb0904b209c427882302722092427c13f0276213a413c851114204f44134bb7976e064a5fec251043609325dbc1c5180602645d4c49908a2125247bc04902aa084408348eb83aa07ba445c5d30b0920e62e5888f005e043c026482b89de0bc42e582f70ec700bc03145c9978a17240c6435d86ba2f12362c5d10af9198644088590ffe149608680fa8a3b15ac28dc5d10a5d145e22f891e890f043c0b14193890e059c0c9851c890f1b140b38c1f09e613c426684c70892121c47f88fb066210e428b84af120612743eb45178fee23ec2778bcb171220ac47b8524890f059c0c986c50ec605b42438813085e00cc0c585790a2e14ac026810f11b1121e0b68167183e064c3628763176e146c27984f1107210e423d8485101e19842578341066a172c0d684868cc3222c330483982da131c2668449031615e428b852b1072203c019804d1117043c46a483982ce0cc42bc85170b1a14dc02d8c1f09de20e44758bcb066a2e243f182f1101606b401d888a91d7059c60f84f309e212bc40b849d039a30f40d28ba90ffd20e62bc85170a6e14ac0198c0f009a0b24163810f11ba016c2778bcb066a2e2441c82f1035a222e17b80648ec713bc449887b0fd6223c0b683310872062c60782c9058e225c5c4888a8a371d8c0c9851b049207ec0b388eb0382243449b833108723122475c4cf098e23ac12647638a361b140c98c1f02ce13bc3b1805b17fa24340e081a300520bd410c8c35813209425fec4ef00b608645fe809b03820bd449b8261066210e4603cc4d05812ff626784c704a223ae0ac83a48ec724e448f80590382067c0d181a502d608641288159180e0ccc4ca45cb89de016c178883d0616261a28dc19302ce146c28ec87f1186172c198891c8a37307c0b3851b034e23ec198851c8d8b059c475845f0d8a0cb428e8c1e8ec31d843b184810ed5146e0b8851a976f088c10e82488a3b02042a085450a2e14742c6857d185a2f140fd824904a6073c24087dc91d72edc0b3832d17fa2ea446387ff181623aa609c0810a8a14742ab810097fb13cc0dc8bfd00aa06943628167065a307c0e08c1303452ede3628167065a064c60f8bb71102309e02c81c1033e068c0d28c1382d6301a5dbc4f3031e117c0b8887b0372069c24681970d9e12042c387c798220732365c03100991b164618167032621fc19685cb8ff6302c4744193988e064a217c91f0872260a0c9c19302ce307c27984f109de172c21786c5123e016c48e83310d9611ec24287c7095e2f2c19a8b89105e0bc448c81a900760bdc0e687d5982e01923e8c5d50a711f1e61d874e8d97307c0b386cb02ce24741988c1f18721df60d388e88d971274240892317962ff441781a90d9d1b160c9842f0d8a172a363c1a711fd1b160b3843902e2307c4c186c5090e146e0cb85850b0e145c28d858d0af62f140fd824904a6072a243c167090e301c60f46c582ce10e460f81a9107a2f2c4c38327093a30d428b80810b1a15140e7851d04a615f4124868183f6) (ReplayFast.packedGroup 6 0x15642fc88d9078214e237dc333012e022c4b2893112920f040cf81a5039a12041f245598a0617e412a85590a7117e619984ef0eb61d842acc3c112a51526278802d02aa097c199848b012e022c45288ab114222a44538255034605ac3b0422d89e200b40aa825f0666122c11688a511562284454817104aa1d8223fc4ef126224e428183c10f5d09b604c8097011613bc17a802904c209c40d18933121a117449b422d866602042a385cd0b3a15142e8857d0b56150c2ea85b50a82174c29b802d02aa026404584ef099a131c11682f105ea112417b826104da09c41a08bcb08fe152427e883d027620aa2a4c919105e00d409d806289fb10e4616447f91862354468845d88722142136c08b013213bc0168155066602042a185d50b6a151c2e6859d045a0bd413085450ba216ac13688c311ba23541648c2484db090401684f10802022c277809902aa0ccc04085430baa16d42a385cd0b3a08b417882f70a82174c2dc853704da140c11582430e8a1cec0af83f3105610e4491426d92d2258c1f982c906a108b619984ef08ba25941e0845f0e621ed4171822d09fa09b222ec4ef0a0608ac39b82450e960f041df845d123e07f610081fd097900b6120802d10fe226c23f8c690ab2227c2a48c3e8ab300b4120889b0132025c43f8c6908fe1264137c42d187d09b6136826f09790906016815702b2221c43b824104aa2212120c02d02ae21fc23f8099012e09040c5842d0932227c2a4c439111d11fe04b808b02d605c40d18880848300b40ab8159110e122c43a887f0482134426382130132025c27885810af2170c2e985490b1a31f412f81cf0e26126c23f8495113d090604b808b0bf215e42be85d30ba216342cd8241045622040cf81a503962212016c02d0df61c842ac47098e1206322acc559005a23323b0c0810a8215142e985d10b1a15f40e7818b093611ec2168760904f026404b8499092a10b424d818b0e132e740e74559805a156437d8099012e022c465882711ca126424a842d0936073c2c885d10afa062c61687089897068c463482788f2064a2acc02d09162284016882704a6233437d802d049207ec2ac48278df600b4390c48b114207fc2acc0ad020215642e6857f0e411bee01688c28a7313bc29c8239047a1cda324c4ef0df61d6c11f871a81f3151c040402d805a056407c853d898e133c1d2402d8c922f24324848b005a043c4528915015a14f437e8827105d23ce11582408c93122c016810f0c92229448a853d105e23cc413c1370272215c41381a5122223a401981cb009a146c2c848f389162294016810f012e022c0b188f30ada08ac2e6890d0b26067c0d281cb122114f624588a5005a043c04b808b0276058c479856d04561734486853d033e0694017806091e702b464446498916043c0ff88ab015a19243b1c137191a058a324c1ff0ec6324c01988f2805b043c042808b04a6312c0fd82490c9207fc6458763191e25a4649802d005e00d441a895f00f20c3c4b28321192b2eec0294c93891622ac056810f1925323e3b1848b115602b40878c8f1927013c648c52b0ba6154c07e4c8f810a022c016802f006a20d4647895e8d9f025c045816b02e21b3a3b1c2c3192225a43b1895f058e258a648c2c912c51d8e24588ab015a043c04c808501fa154c2e985370ace32440b283f106d60bdc189876310693246042808b027204ec43088350086323e18980789917122c0fd824903fe22ac056810f026e322c0b28c8d97ce15aa645c48b029207ec12481ff115602b40878099010a0fc407e85530ba614ac64282c312c60b1c164895f12d20c4c1b54c85821e014a324c253189607ec124810f0916229448a80ad047208f43248c85026e32260908be70ac5321624588a50cea04e408c88569897043c2458bc9114a312c2ac85cd0a8e32140404c8780660132642cbb1124e056448a82551221320e21684989793043c2ad448b82a6122c5e48926981309545e04bc9891630bc5d88bc91812230a617c02f006220bc6338856983709540e74bc989162f0c43f4851858e0aea29fc3f306ad122e0a98bc3091614fc44d8c69010215142e8857d0bf3025c0458bc5031230bc440453f8916054c5e18099011613bc2ad85f9021e214447080b5026604dc39085810b8614fa390c09701162f140c48709985e231a2adc55b0b8616040c4800700062f222adc5330ab6306a379c333175d14e6277870904761bca07fc10f01fd122e29c811b026205445e184f104be31f45e1887702a2221c12a8153113631a404b8081178215040d285d30daa163444081cf0322126c245872098ff00c4088804c98d30cbc447453982a207fc63488cd021e0134295852d0ba617542a085530a720544466810f18fe2184640c0a501f931fe0a8815312d6026404584ef016a04cc09b808106560c94197882b12c931f64a481ff110931ee3b3856297e700340408bf30a31162e2e1858a8b4b17442d24c79816623da63bc59f0b61316662c8080971f02041ab8b8f0a8131d6496822b129117e608685f898e714740b14c6d8a3614ea625c0ad01f51f1e11d82568a7f152429f8081064a0cac197882b11b11bf60b180fb0ece15aa37acba3016a2f0c625884d0bf3044443b45298a5216fa245cbc30132054c24a889b0a06227a241c8ab1786221a0eec1d503e1))) (q (ReplayFast.packedGroup 6 0x163c3a546fb86720aee2f78c3e8483311c0fec08b132a266c045898b05920c843b08906811713bc1e0808b011a026c0e281c303fa0904498896312ca0bc418382f504c20aec2f7c42d07bf12a4247424183fa0d0404581c3013602341e0801909de0f7c178830705ea09842cd84a9091e10b415d891d0482254215dc32f17ae16ac2be82bb058e30b448c459b910e24dc499802f065e226a1efc1c3013624e44a9891f095209060b8848f085a062c61f857d07be17443a785890b3606540e4824283fb022c0e2809b011a0f0427781fd12c625944b482f504c2230a0fec08b013602341df83c1003213bc12081fd05e20bd417b826104e217bc216848f093621044c38977065e1bea44dc2c70f69210619288c3010225cc2a082cb0ba616e41a945ef8bde261c4bb832f104f0b1c62145ef864a230c62741fd9326247c1928171010230fc2a185450baa17442c3857d0332062420581fc8483022c0e18240845b13bc116408b81162ea21b1c02d04a207ec48f817117c22362045c08b0782131c267833d175e0e92045cc47011508b602d82f5003e0d8a08fc0590346007447f408b977a047c04583c10032209c4c980ad064a02042a085430a8a174c2ea85d10a5616e42b085870b5604845c78993011e02244c182c9045a226c0ca408b8782006401684f30092238419c849511fe0d8c49c89530116027402a8841037606a42f7408b92a624e411b84f109e6027c46c825f108206ec0d4808a86c713bc02d836305e123fe279805911fe067a470c019023e2ef41e08993064a02042a285d10b5623845c7c499085a260c19288e585920afa470c3c113260c9404085450ba216ac2a185d50b0e15842a085d30b7214ac047808913060b24116819511360484465c0090571226e09b84f3034a226c03b807d008a0c5a44dc993064a13cc18c884100be1ca41ed8350823f0f0408f88ef0483232c49b411f93260c9445d89828033047408f8b8f0482006404981c5176625aa00cc89b005a00644b58251049a07ec129848b11c11dae24d81ce803308ac5d98941003a00640d14241823a23945d8834117ba07140e1824112621dac4a4802f035231640304bb191ca13bc2798bb100b60cf417882f504c209c418e805d17ba071412088c312c52f765d88bbd867a2ea25d8c8e507822e3c08f811d005a209c4b281c504a209340fd8253091623625c7c11f00922ec45d98b8f12d52ece01684f30456250402c81c3033e23bc0d1899502d6241c0198bb313360ce447f4bb3864202042a185d50a322f744c54bb191ca2ec45c78962976323941e0811d09de0cbc5d88341067231241208965005e016c17882f718b52ec61e088e509de13cc5d7805b067a0bc417a826104e20c7402e8bb1038a230c1204bb187822ebc02d84ef067a0bd413088c3109e25a25d7c965171f0714427436386c60272472c3c10456239449b88ef130523fe04e809f037d23be02c81c3034600a4277833d05e9239611588cb865e0f0427788cb06820ce44688939118e221c02d82f1005e0bdc62e48d18672070c61e48cb865e0f0427784f31176016c19e82f105ea00a41308271063a017446188870386068a461c2c917ed22ee4c982c911fe1d8604080330ec122864248bcb133909064b58969106a0f041204887928220c449e83c1179624e243ac89f12de02b4115812690a3263c46a826d064e04ec2e5454b8a96020227fc22b08be0f0c3a584ff0331209e44d83c111250f9628183e48f6b02043b0c5410ba61d6e29580508e770bdc1784721821a03f22a4c10f01f913fe27f85488e2704c461d88bc8dfb117c17146fb810215042e9852b0d9f00d416380508bf30fcc5c742dd84560024005812705ba06622a4c17702ea12f2245c10f0df909b6628898f06522662120cbcb12c908b600180508117095411586a2805b026404b8241005a055411684950936022c4618915124e2ec404085410ba6163460d89108117025c1168241011609b424588e112b20954413816b02e2068c4a0448b8132025c1168499085a122c2a48c3f065e23522a4c097011605ac0b88c4a891709b404c8097045a125424d8549091615660408255177a073a2a4c09701160cbc4a88255104e05ac0b881a3126d122e46585290132025c1168495093612a44a8895707e60b241ab426d8132025c1168499085a00b40aa82410d9e25ac3b58c3e845b00b40aa82410916026404b808b09de13c4116892b117a23944b7899f175e02042a285d10afa09b44a281a3005205ac17a8999078206240fd853904be1922136c48b117a2ebc04085430baa161c2b08099010a022c277822b02e206540d28bb30242049400480010782266417882f5131e0bdc1388c5d12fe21241638bcb17ee2672116c02d02aa0904245822d124e25ac45d826d128208ac60e826d128205c404c808b09de02042a185450baa17442c385ab0332117c4ca82f513160984138843910a225ea136c099012e022c27781a3005205ac17a8995065a30fc21c898a845b00b40aa84ef09e20ccc12f822d0a9202042a285d10b5609b42ac88c3122a247c48885030bf115662ac84f102aa097c04b808b09de05ac0b686cf034623bc28188c7127217e612a83c10eb5156619980810a8e17342e085450ba215f42a085d30b1a13c40aa825f187e06240fd86fb0a06) (q (ReplayFast.packedGroup 6 0x264a0bbc00500a105d60e382410102150c2ea858702ea247c2178c2a82eb11e426384cd089208ac1e1845f03321cfc0bb81750869071e12080810a8617542c3822b038e247c4a981710d8e06520e3c241010215142e885ab0a8617542c385610a82174c2c6818f046e006416e87450d161a3c0e382c1085a123c24d84a912ae306c46e468f805a13bc34583ef058210b424c83fb13391a2e19b833f1339090600c84ef0482016c19d82f105ea0bdc01482710d1619dc47781a1034a1a3c4c7895112e60c9c01a85cb0faa20ba347c331064625fc450858f006a31b4032467780b613bc19d82f504e200b41f782f1046e046c278893712660c8c163893d17960d6c4188149118e097c09d892d04aa19da345c4ef0676016c17a827104c2007c34588ef010215042a285d30ba214ac2d5858f0d1e20f448e468f85720b04163843912311a2e277833b00b60bd41308937189a1a2a120c0190d1e09b4120474585920ae2345c02d09de0fbc15c82c90d1509063a280190e8e209c4c1891d078602041208841812620f602c85450ba215f42a085d30b1a14ac0168951105e06940d0802502d6062447d81fb03fe321c4478109020d20be0e5882b84aa2352120c059033e068c0d2816b0a8a17442be85410ba615bc47d80330302062c0c481d30481209e04085450ba215f42d58761123e10bc412c18b00160b023b0c0810a8a17442d5802d09de09a4218874b01360fbc15c82c90e9f0fec491474b80b2150c2ea85190a82174c2b7852b033e068c0d28015004a05ac4748033001a01340c08051014e04240f682c710ae2eac48c4747810215142e885ab1272243461489368e8b0064347899904da02042a285d10b56263c01684ef04d20ae4164899d066e1d061fd83ee8d1f1bec347473b83fe156a37dc6cf130624dc19088d1130d1b3e1948323127223444c9468f867e02042a285d10b5615f43478697926e1a4c0e18c828d27247449b8059038630c2347c4ef005a0cfc1f7868904d20b0415c842d059212640e1868b87f624f2344c93911a222ea2cdc0ad03fe304a21bc17102e710e461f40678456267c2cd84ef13160cc402d80810a82174c29b89591886019c4cd8bcb066a05cc423406789e213cc1a0849d095e1d3c242874680330064033899f086e262c19889270872166c621898a8b3713bc4c582c7059225ec5c4899a886f019c4ca8067124e00644cf8437131511760058c3e886f0cb4218c0810a8a17442d58c2882e706a439d868081170b2462140678032022c03381730862016c277809b05ea09c413086f3010215142e885ab032600641008963122a11744af4431831e08dc0e3417380ce00640b983bf0de6080404085450ba215f427e819312290efe0c98962848707ec12841738032022c033822b02e6140c3a584c7099a11243a2847b0e9e13c4279802d095e0cd41164173925605c4277805b0de602042a085430ba617542958587032a256c2c781a904e2212418782f280cf006403382010116016c37984ef02e6090c04d81c105ea258c48a82710872209c4af424382e600640338201011613bc02d81a300520bcc17b82f5066a067c0d284c7099a112437984f109e602042a085d30a6e16e43408431061e01d4257843707b608a43458355124610e44c3422988fa12043a0811d0d1108060b3896e82e7019c00c86f3126208045eb8172840324dc045805b09de026c17a826104e2230c2cd41738aae00b412881fb17ca213c44040678116016c277820101360bd40148093048606840d28019098e13bc04584cd0892016c17a8271004e0bc41df86f3023600b426780810a82151c2e985cd0a5616742c78503086e0d045e58067048a07ec1d28107022a0524412867480cf02042a085d30a6e016c27782f105ee04741148067105620bc21c8172886f13c4279831d095e01d421b811d0e961d1423d874e8b1f263c367897e848700641218944886b10d425e42018032131c277808b099a112402d86f309e213cc04085410ba614dc10085030486067c0d1802905ea0bcc19a858f023a1d2c3a2847b095e1d3a340c02f00c9163e17b81a5010215042e98537098e133422484f109e6019c2188075095e10de34b869308f61a3a218c845105e20f416484391885090e28180190de602042a285d10b5615042e98537098e13bc04584cd0892016c49b890d08721d1408e88e5127a221c19a802f0e76018a100c05b09de25140cf81a3034a00a4179890b05ee2fec01980651091022e1e0808b086e00641e089990a06080449c822b0861080604580190782266437981c112ca254c28180810a8e17342ce82010b1e090a100c0190de6022c1e0891f133207044b283bf045210bc0b9c0810a8a17442be8c3f031a05cc10084bc81170064379808100320f040458939005a15142e8857d0d02259412881fb178a247a340c5470b9a16744cc822b0a06090c4a9858f84aa2362218c999099a131c218408b80320f044cc86f3011510de6328964886311242178744848310dc21884bc83fb1a04128408b80b2068c48f816b085e30fa00cc4ef0032022c0fe805b067a23bc17a898b128209c44bd8035058e09044cd8bcb108e256449381a902e206542c4c0510a361622120c3230f6907f60458019132a07f419c8241038a070c4ac892712d625040b886fb05b6) (ReplayFast.packedGroup 6 0x17542c3856106b6165c1ae801909de08ac39b8127000e06540d388e9010215142e8857d0a82174c2c68bc504de08f45e645af86b60bac04085450ba215f42a085d30b1a000c2cb835d0032248c4b48171178a09bc0fd848f0a721daa175c35b0006165c04085450ba215f434b400380060bac1ae80190102150c2ea85610b0e16bc48a822b024e001c3be81948b5f15142e8857d067217bc61642eb86ba0d6c491896902e21a3c0d3890280070d7400c84ef0b5e0ce446889310102000c2a182c3058e175449985610b6a12a45c482eb092a1a24043868b85be199e17b836c8b5f0d741ad8923127a25a402c81c30787068c0cf816b034a1a3a1aec35d03260d741ad8c4912ad0d764a8835d010215142e885ab06b600644ad89570cce0cdc15f435d8102150c2ea856112a20d6c4ab801911a224b463a83c3024e049416380a3014e02b409b894d10ba221408a8047072e03ba1adc35d063e0c8c193898f04ce1a2c19383230642263c1ad831f003213bc4b1898300b60bd4477867704e208ac4b982cb0b5d1a2e1918327131e0c7c24a81c3126e123c00c84ef12c608ac399834508a61c8a338c23b039d0d761ae80190cca0d0427884f3095e19c4345468f810215142e8857d00322f040c481fb0a7119c626684c7131e1124338468b8cca25421aec6650d16254401681c504a207ec48e8c2701020d7449b468b8cca258c3328479003213bc04085430baa1584347822b0e621cdc09380070d261cbc205868a8d2709bc48e468f8cca254404085450ba215f434b8019011e026c48e8963010215042a285d30ba216342be868f085a124424d8c39039e069429c819f03f62f1449b468f923a30b4349468b89c210f233ac6a70f5119c624e85b08ccf131c266844909de2524488895b12b2140c21c87ae8ccb0b240bb43c3810215142e885ab0a8617542b0818f003231d41e14003810215142e8857d0a8617542b085410ba616342958019121a24c41ab8051085a0004001848f024e062424d8239039d16c627787b90f6212143d545a78a56174c2d382b88b5f116439145a9857a262a114c229126e16a44b1898b09de08ac28187368b53263c2cbc339130d019e00c899f1282019c4ca82690df90af6277831f005a0af22c0c5a9085f17542da42f180b60bc21e1c8cb024d0d6e192898a86af02042a085d30a5601440018c3e86a30bec03242eb80320024134812704561a2215ec3ef07f6261a120c20102eb07140168c02803300640c981748033090400c817504cf00b40e2824d04a2125424c825303f6126c21689510e1224720bac01902ea258a116c04f000a0ae200cc267048205d400c822d04020cc41e1422d84ce13bc00c802d04820fbc0ba842f06520af416382dd05d6016c17a81c504e212541168976857b0904133842f06520064277802d07de05d408d84f3057a02340e281c312d225244b2893117960bc441a81bb029223341ad813b0352199a15ec02d092a126424d842d095225a44ab8351049a0af41298356885f099c00c84ef005a09041f7817505d6071412684950932094c24d842d09520d444ab82c106af16c40e7859f0b2d0d4613082690b0a264a175c3fb12d105de04085410a8a174c2e8852b0b5605dc15c426785920c8c2778019005a09041f783f102ea0d44100808104ce0baa1a8c2c906460d440e281c3126224540b8835705720984134858512c90d5e2d385af0ba6170c2dc858106ae062c24d842d091d0d4619184950932126c21683508787313415fc33109de00b41f783c304c209a42c2842f05ba0afa2c2c4ef09ff016c17a43c3866213bc01683ef058210e43a74351857e2e441ab42eb866213bc2a085450ba617442dc85ab06a20ae415f82f704c20bac21743bf84d22fd2120c17500320cfc1df817500320cfc19b8241032625a2120c019067e0cdc27884f3095e05d4100824105920cec18f84cd098e11241488953085e30ca148c08104cf15142e885ab059209a415c424180320cfc164817504020cec18f809b011e09040cf81a50ec2254c24e8c388483243421c8c4484530cdc4c34175848208ac0ba83c309fe016c277801906760bd41388973005a0fbc13082f105ee0b5c0c783d7023613cc48e822908f2254413385cb00ba06a40dd88d5029204ec332426782e200d416580510a5614b42e985d50af216142d1818b03320a4420582668453016c277833b05e2046c26684c7131e112419385cb130e01741af8851029219c4114867489ff0f0c00c817504820c8c21ac05b09de0cec17a827104c2009c00f802d07de0fec016892312ee05c401a82c700a214ac2e985150af200345e280a7015a07ec43688970226041a1e1c4ef003200b40ba833b07de016c17a827104c202042a285d10b560f0c48e817500b613bc00c833b05ea09c401683ef04c202042a285d10b560f0c2cd83a1111d0f0e3a282b9058e0fec4bb4175803205d40e38983003209040ba81c704560b6c11b84f112a2235412f82550e39071e277802d063e0fbc1948323038d05d612080810a8617542c38175078613fc4c143c382ea260c2778019005a0f0c1f783f1048202042a285d10afa150c2ea85870a82174c2dc822b046e13c448e817103320b644c7826f091e126c5ca898706be097c3948719047a2f121e1c33f131d0b7616481c787f6)))) (q (q (ReplayFast.packedGroup 6 0xc614880e83fb000c40f4125824a01640e1819f034a063c03381c7000630243f941c78006200a092c1250132025c5d44125824a05d60018812824b05d419c84ef0e8213c412f800309de1ffc40187f3171a08ac092417580061fec40b87ff10060c8404085470b9a167411580030fe605d412a88f303fe0e843f5417589e2100400184ef171a206c40b87f307e61cb20b5cc5900c904d60b68188811714041138290805b17342a840038006022c0ba81928007022c01684ef0006015c09a80251846022c0c9816b063e13bc0018057005a04d40518bef026e022c5e181c5049a094412981fb05d6099c1948363112505ae045800318ca13bc02b802d026a028c5f781371786022c126825104a607ec37a80810a8215142e985d10ace155c0b180fb10ed000e0458237000622a445a88a502d60cb4120416b8006022c0168081184e15141ad88a70ba207142be81fc8117022c0018483115613bc02b802d026a02d4430810d0d9614ac2e98553014603f2045c4ef02d6016c001802d01160ef4458408b82d613bc02d802d098e133c0458bc3026a009c17a833b0749022e0ba8003117a229433483310116161413888ad058e0d5a045c003066a022c45c4175800600b419e88ef0b0a009c1388ba3115a22c445288a7006a0b1c028852b0ba615042bc8081185a0c8c21683df117105ae10082bb09de015c0168135016a2f0c24581c704020aec02b8bc309de00b409a8025014602d415f82bd02d60cac196832102ea26720b5c6d509de015c0168135016a028c5e180810a8215142e985d10a56155c168822905ba30bc43f816b10ad0b7604085450ba215f42a085d30b1a06940018131039a11ec61f818d02da07fc43d4229910a21741148910857b13bc02b802d026a02d40518bc3057a0f0a136c25502c508060e383e509de015c0168135016a028c01284d1098e2f0c109826d057e08041f783ad07f60ebc37a835d05920b744ce8431124508060e3820107c90afe04d82be87cb09b400188bd114a10e40018c3f02da228a0e3c4ef005a071c15d8057077b2f0c09a80b5123a223c23f886685230ef425e41c785220f945e184ef00ae00b409a80b51752070c0e3848b923e224c434847f83fe04342ad41c784d20ca42778057005a04d405a80a3178602042a085430a8a174c2ea85d10a5614642ab857d038e11fc43f872110ad11fe2778057005a04d405a80a3178605c40068031109a10d60ff8bc4838f13bc02b802d026a02d45e18859038e22021f2c291000622d400188a9000622945d481c3114e05c4194813109de020461f85410a8a10b42e985d1091e16342dc857d093612a40e681cf031222e40c8823d05920d4c16c873685230cfc100800306720c7c45a88b9052222c21e1c89f128a24ac0ff8bd505a10af62778057005a04d405a80a31786000c098832d08be0af21aec6410c9e08fc322435b80061c4a175c8810916231a15fc1a3063e000c09882bf010215142e8855705a2117c48f8893045221a2168c89f10e608a449542bf863e0af6486888103fe020460a86608577000c458422983fe1492100cbc30a79022e00188bd114a10e418f808a838f00c40b5c10d009900662d3804e800700640c9800300320c7c0e28ba8824b095438d4019838e258c0e3816b024a006427784f10456097c415871a838f08040b5812500060c7c01684ef065e071c3a0896a838f000c197832906b600641158229086a071a114c18f09de13cc4ca8bcb0376211c0d486a4840304941ad898700060d6c194832f132610d44cd416b824a2544001835b06520cbc4a9843512b10496001831f06b60494379816b02ea0cc42d441a184aa19220bac02d09de1d044cf416b80061bcc1ad899d13360cc415e41258006019c4988937065e1b3c33b894080cf23bc37d40038006064c0ba800386ba000c04085410a8615142e985d50ba214ac2c685610b0e15f4033812512c600641ad818f045213bc1158731024e001c0ca81a90b9605ac28b892a82d7006411581270002028c27786090e6e00b45e28c2d009a07ec0d08109020e21d2092c06712c6019c48e8067010205ac4208124834313bc24284810ce21cc20b5c067126d049602c83c306b9019e1ad8003010215142e8857d0a8617542c385610a82174c295835d00320aec03381250456245427e8200824b131c2668449003213bc39887370c16049c092872f000e029c09b8485032a21cc2c781a50352011c424809f00ed019e2638003099a11241ae801909de019c48a89310402016421c87a9187e1ebc0b5847d0342047e0d28c3880cf00641ad8003057602042a385cd0b8215142e885ab00ce24ac486811f057e0f94493411f81360cd43a58269123d019e00c835b00060aec26384cd089202042a285d10afa15042e9858d06ba00b403382eb00b2047c04382d1093630e40e781a50a7206840fd816b03110b4626384cd0892006427782d1087219d42d842d180320d6c15d80810a8617542da85410ba614ac277858f1712266413482d10d150bae27789450b9210e4397823f0f5d019e00c835b00060aec26384cd089202042a185d50b6a0d74047809b066e0cd41e1894500ce10e423f42bb898e133422484ef09e213cc49184af133a10e433a87aa80070d6c001859705d616bc2f7891502e20aea2f7c0810a86) (q (ReplayFast.packedGroup 6 0x10bc1f788091482200c1bc837107a613ec04a801f0fed0dc61dd8809142a0f2c51e826905be16dc620869706e2290a217c2c500920b244ec82c30772042408c89f50fe6029407e8555085e204c1dd855713ce0f2c51e826905bd204e04a809107dd203e1b9838a9017007c007880a900f007c00782c3100e202e22a82ae900f0b0c21484dd09f6200e04a809109de0fbc1ef47ff8bf617fc0bf862c8ff71fec4d3813d13c51fee09f8139134910a600f800f08da10a4156451f80c6147c06a47f788da0bba3f9c7f305920b2c55e47f3938e0b144e247ef803e003c21482ae8fd711cc27d47e7819e0e423f1cbbb190d1f564ee810b13911ee604180950f63159c1b747af8092277c0ff8a368f5702945f44625821e044454a45ad812a020c312422d8a6216b4164822c8b4b05b40c5428f86420be416f828f0b4a16da3d4cb1905922c6a3bec26104c60bb41878a3e8ed70f04093476386fe09dc26c40b7816e00540f180ec8ec3051405a4557815a04e408585568e9f056c12c474b867a09dc177474786ee13b426c4745897207ca3a0c2890e7f101c20e416782ce071424847378292051c021807a8e67101420e473180be0c12397c1e501c207e2396c47b0816118a394c17f035d1c8e272840b09791c860ed871d847e05ea38dc373050a0e2a38cc34b093d015e02d805707a11c4e1348bf28c4b12a41b74607869a0fd2300c28b083917b606481f08bcb074c0f844b38c1a179425985ed023a1b3c31244b38c0e076c02a8057043e1804259814a8e13101c0c882d908d1179602a80570bca05242f645e58e1204dc02a80210022016402b8223043e179407686010192296454b81ab15311c262fe86fb80aa01640db43d58df61abc30683d50c0d1bf622284d887ab17b40ed8231023a189402d805706fa0f5431c83d7173d1bee3068607047e18e237ac19108c91bce203841e8dab0f6c1e346cf80b6015c363c37d07a51ad626f84fa8d5f015402b81488d53015402b814a8d4f04fc09c8a788d4b0dcc1c6417b832208ba0bcc17902f61362171c32904d20b042c082e28d4705b42154697865a30a2349c32b186d1a3e0b681808d170544096461b8fbe1b4c10587708c2b101c21046138c2a184c144861a8c2b0a2c14286148417072412b4203840612d41054195834e0652344c52f0a7519de6368060817f02fc1254675886214b2338c16f03560652334c41509d61362133c1cb04ce06520cbc16f034e065a330c49d039d193e0a881c1048d19261d383ad055519160c8847d16c503de202841e816b02d409640f181ee004c078464188fa141a159c4ef09f50aa615480170565182e04f807a8c1301141878271055517be0e981ee8bab0de41cc4233847608ca2e9c0750299174615183988b9f13b41d245cd8a1a13ea2e5c2a307c9172623e8466857f136c15f45c78a1e13ea2e2c16107f1170e2098411005517061bc83cc8b7f0df41e745b981d207e22dac0d1028516ce26e84fa8b63101c23445af83821b6a2d5c04500f116a623a831a8b4702fc096459f84aa0af207dc1ff01f516761be83e70799165e04d836c8b1f01d40a44587806601422bec325186d15e6017804c8aef026c1b5457382b215ca15cc26305710b6e0aa804905b515a60b280630fa215a22adc33f0ab515ce0e28b968a3f147c29d45718a3a05922b6c2ff00c5159e25684ab09f515860ea822e84bb097427d424384862f222afc1db0461156e0e284968aaf03f463d81228aa7069403d455185aa0ee22a7c4df0449151e0aa85458166041a13acb9b01f906ee0dd804c84e709d413984d88a8707141274541807206b460c453f850e0d2c1804101815a040229cc3250a7d149e1958c2080cf063c0334525869a0c02291c5d10ae5147e2e8854e8907174c241440d8ba61032215c5d3085514662e985b28a2f167c2e245158b3e16fa280c5c30aed13f62e6856c8863175421844e78baa168a245c5d50ae1120e2e784e6881b171c206400d8a4e003223fc5230019118628f800c88631464006442b8a2a00320cdc05903350bb602d82ec80ff015403f407b80aa01ea0fcc4df03f10bbe02d82ee85e7016c17941a380b2068a0cec0590339067e02c819e879f13bc1e743d189de0f421e9c4ef07a50f3627783cc820f0124083407980aa01e203bc05500ed01f602a807c87cb136c215439989ba0e62097c057025d04b602b812c8267015c09943d589de0f52089c11318f10f7e001881a8787000c40b43bd8006203a1b1c00310150d7600187fe86b7000c3fd42f580061fda175c0030fd50b7600187e685b7071460f42d189ca12f215fc47109f50af6639804c8243029c09c8120857711d40dc429184aa072a133cc110b0d090623a8316837714ac2e985530a91068664886ca8263174c2af408b835a00e40304081810205d408d81311786000c26884c709e2201c401825f0fe6022c12a86d5034a084c5e082db0341022e5e1800310061fac3f9825501161f9c052810b0376054c40d832b17d106ee0018bc30fd61d8c5f7408b80061ffc40184ef09e6319c05a87e303762e8c0d486a90d5e054c35a86a308c2022c40d4229814a042c07d422780b22e12040c0810403000c3f740818102049600188068103000c4098125010107f600187f28103000c3fd81fd065a02042a285d10b56) (ReplayFast.packedGroup 6 0x424405483587fe13ea1aec3ff075e0d72418c10f1015206e26b84cb0749205e04980910a22093a405cc3717d214ac5f146bd930a0b2c4b8468982fe07d2214c09501060c44214836c8c6b18d40e486108c432ce454085d7806606b43448680885f07fc5ec4351801e182c23784fa856f05b40d6816b00ca0adc29d86c503150d1600f800f09ba136c15742dd90620b74161834506a20fec1ff8a2f07be206404a8083085e12962b3836c885f04641ef88190736290427d82f71492024c00e85db08ea0c54526819d13660ca4513803b035205aa1cdc39706b90d461a2883105ba0b0c2eb835107be294450e82c50646046452083970c4202c4506851102da10bc5ec435185ba20c41a285d705860ff41cd82c502320d4400f800f06b6202c50a435d8c4202c21a8c095003e0d441ae84a5072e02c42c286b5976e0202252c5e106c613ea1aec3230106003c31086b5144212942ab847108e601ec502803913550d461ae862106461ad45108c370a6e0d442ab84a5894a10dc5214351812a020c00f800f08e211cc03d82ef140a26ac51e81ab06a11ad6049801d033a11cc23785568c430e5c3f7435d8126007430c81a30c420d722f0c01b001e137c2f0462182e20c8c04a8049003e1864175858502ea09a405746198d6a006c00785b301e5178626e80f28737175c1a282dd10620e9c08c881507860ff4161801b001e03cc27d81f707ce0e7c1cd87ef09b228fc21285e10c27184c30c82870c4117862128a1b012a024c00f801d08ea13fc20c819d149610b451283291855175e1a28a4907360d144188a4907fa0b7408c880d077a0b0c00d800f074e0e7c079862309f607dc3f784d914761094144862c868b20c416e881b068a0e9c2eb45db812a020c255830906d9175e16382cb00060b0c04a80830092175c1fd83ff15f62ccc4c48119021e176c27d856705120db423885e08baf012400d800f15f204640778b31026e043c35e8b4a868b0b7408c82dd1062206c2eb83fb07fa205c1a283a700060b0c00d800f01e603bc26f813709f61fbc41582c90d7a2d0a415c6bd1689205e00182c3003e003c40b8629964a0b2459445d780060b0c00f800f0bae18a459588178232202e1cb82af10160aaa314c3ff0c51202e23880b08baf0d1400d800f0bae2de41cb811901de04dc35e8b4c8baf0d1416182c910160ffc1d38003012a024c041801d102e25e408c856709f60db418a8475168e2a142eb819d035a06ac5b048178006007c00782af057e0aaa405c01b001e2dec1cb811901de2d3c09b86bd8ae2321a1a2c0030586012400f800f068a0e5c15782ab09b611c427d83ff07fa18a40878afb05922c02314cb3705922cca1a2c049068a0b2440543458c520d14579462987f62bd40878b2a868b043c59442dd85ba205c4e380491526206c1a285df021e2a921a2c81b102e20d456282dd075604244e387f30586007c00782af0d7a0d1422a862885bb205c41a8ac50fe6219456382dd05860ff441e83b5105520f64e380491526207c5524835902e2b1c1fd8831903618aa417c3770731205e41782c710360b0c418881710260b743dc48178592012454a88170bbe043c5534817955e088c40b4831858620bc16382c910260b741d38831159a2b041ff882a90630e9c40982dd07f62afc3f783fd09f520be40d89cb0fca0b74161862b074e0fec1fe89c90fe620ae3f784fa904f01244db89bf138e16b44e6833108723134160800917d1206e1f8881a887706b40b540b18036003c35a80f2815f2ed461f8431087610cc05780b10979207e08785e290370dc41fa4817956605b40248a9501222a9c3128bc9190e1cec0fd852b157630142a1818b08722b3a409c01f001e137426d82af10c5200e0178c008f5f00bc34480628a3f04fc28f459b8b362c0c09e8a7a8b3704fc09c8a7686e3166c1658371058601243d78803094e202e578810f1649200e3d7859b06e201243fb8111021e2a4a3fbc04915aa043455247af8b360dc41a186030d7906ee01880a503751af661b852b190e1b2c55545d186ee1742301c1190bc5166e1b883430b36042408c89c700921eac4ed45b787960fba2cdc37113ee0dc402489db05860ee41a18349068216dc2cd87f7138d166e1cb861f0092276c50b8a49101a200c04a809108da0c5c27d850f07de0eec1e5859b13d116de1a786348b0311d403a831c86e30d3c1b886348aaf116c2168c531409129e08c8397077110be049809103f6093c3d7437186920d0c16483710a1e129c16184f70b6e155c3018581085d180e1dd8a1d0796176450c458186fa180c1e585808c07024c048804914aa0e9421c84ed09d2093c3d786028b030eec00f800f0b020eac157844b0d7a201e21c86308d7b293c2ecc2690d7a0b7a2c0c3bb0bb227fc4fc82690d2e160416f45d98bc60584308442f858a0b241a183490682290421783cb07560c5c2ec860f02c227d22abc2c306860b2416283710a1e129c2db83bb0092155c50a89d90b36279a2abc3bb0092202c1cb855713a226dc4e780a702722ee22abc5570b36278c4dc87f7814a042c5f4459b81260244056859b17d62ed46098bff03f6048c127815d13e5155e02489d513ca26fc2ab89ee8b6f0254048801f07de287452a854b18ee13fc34b8a4c86e30b1416483430692025404888071482))) (q (ReplayFast.packedGroup 6 0x294a217c095012612621aac9f513f60b144fb42b5858a286a127ca29058a28b2058c4fb065e0f5c12785db085a27e462685268097012c01a82cf05ba0b0c15a80b1147610bc4d6803b077a0f5c2e383ff0ace0d5427d45c7935a28ec2008a4709ee144428682ff063a187430781bf145607242f8442f8092276c1de83d7012602442538401148e14441928a0702da10bc1268a32894f0ffc1a884fa86ab02540498083003a0db417b8475061206745228a23065605ac0d48a2a81630e9c058435189ee0254041831506a20db2058c2dd07ae0b3c01a84a709ee10041aa89c508d60c5405889a086ab046416e83d7059e00d425384f7080210ec16185c706aa0c5405889aa8b8f046416e801b001e03bc1eb84a709ee1004048846b062a0c240a4859d049511ae161809501060db42358556894f0b7421d82cf006a0ad427d83ff094e15c602489d90a7b0b144ee44a785ba0f5c42382cf006a0ad421d804b09f60ffc1d383e50a1a0cbc253853d0aad129e2538a3e8aaf0b0c309453d85ba0f5c42382cf006a0ad421d804b09f60ffc252801b0232003c1d383e501de14341978095063a0c5c0a285bf094e28fc3be8a0b02da010405744a785860b142ab44a58fe6272221dc3d7009214f215ac01b001e137c26e87e5023203ca058c2cf006a012c16e8171065e02c4502816d007230fc15a80ae81630b74167803500960b1419783d7058602c440081c7145a280c1ff816d09f609bc12740b184c60b1419783d705860254049854b18ee0b042168439049e06fc05881ad1416283c2548496849f025404184f309ee13e4200856706da11c422d417185860254041804905d61fa44ec89a3058a00ec4ee856706da0bdc4e982b713ad02c642383a707ca17cc14485f6809700d416782dd0586285c50a832f058a286c1ff87f906b6025404184fb0ace0db417b8315140228444d48041087500d6161809501060124001804b01620b2c01a8ab115c22d7c48d8119094e0ffc58c810f09f6159c1b682f7062a18845a84035809605c4127803507fe000c252886509f5129600181190c3100d6127804b00060b0c01a8393154900d612782c3016200d402582dd00921294549810f0b5a2b241998c00894b000c1c9c119094d093e0b880b10596012c00182cf05ba0f5c1618093012201245628af90d7a04641c983b9072a211c1d283e509d213b422d85c7049e2cc45ba839b83fe2f221c9c04915f2024c0488b310802043c5e485110e7607ec1278b7486bb15c4026417181620b2c02582dd05860e4c1ae817102da2d2c04a809301060074255836d08ea067459d439380922a4c56285db15862a94195884e86bb046405880350596012c16e82c3012a020c1ae84ab0bb60db417b8471062a116c216839316da0cac61f43938092062c2bd8c0517a61f44295804d07262b6c0328a72872731c4087832b165d0d7627b83d700922be45988401021e177c40583dd0bcd01960d680648163012c1678b25157a0464024881f15e1012e252839b02120b2416382cf06ba0e6c16382cf0092012c548810f1545012e25283ff07260e6c0258109058e000c16785e10c060e9c0584603858e0b3c1cd810f162e0b7419782c30bb6217459345e185ee012456f8619062a29c456c82b715cd12961cd810905920b1c00182cf0586012425285e1021e129c57945e19652129e04a8083094e0dba1cdc2dd059e0b1c1cd85dd865e202a1aec35d157d129e2f08566894b000c40987b9157d0e6e024860315210e4e16382cf05ba0e6c08c839287370cbc0248a9110622a8a1c9c2c9058e000c16782c300920d54579881f16510d7616482c7059e0124579801b001e0fc41d380ef026e2ca4087882a86ab178404a808309490b3e00782c3003e0b3c15682ab072e0e4c2ee82dd07ae0254049808300920e9c1d2836b09d2115424b835d139227044e68355093a18ba1aec32f05922acc5578acf02da05ca1aac9bf08722732167c2dd07ae012429e82c3059e04641cb800f003e0abc16e84a70bba0e6c1aa850d07e2006c00780f3065e0254049854b0a2e0f8c2278497042e205c318835d0872140c509435d8092287c4f08a0f147205b421743558bba0b24167801b072e003c08c80f3003e0b0c15782dd094e0d740f6841b065e01241aa85e30096043c5718add02da2f3c291818486ab0b742ee82f7059e0e5c00d800f023203bc09b82c3094e0d741aa82c9065e012456b87a914fa0c3c422826916690d56197802f18b50b3e1aa827b059e0b742ee835510a20cbc42b885906260c3c5598acb10bb09a442248599062296a42bc32f05ee214442b8aa118162aa242bc02f10622a7c15b8a9c90a30bdc0248a950626295c5478049136e00bc54682b7151521164058bcf0096310405782c1000e061c609435585ba177419782c9108a26f417b8355137e05b42a5851707c630fc24d8095012610b4240849713990d562948354908b0fcc4dd45dd85ba17744228ac5138e012454983251556302c552484f98162aaa426c54b0a2e0f82424c1911701211e02484d309920e92422c39704f60e443114841890208f45d345dd858617741de8345085220d22eec2c305ba0f5c04a808306d60c1c2538ac3065621041c983cd0756012454989c7154a043c2ee85df07b6179a420c4a7138e012454983b9107b) (q (ReplayFast.packedGroup 6 0xd144ea89d302da13ec191804913aa1434137804913aa0254049849702e6278200ec2c3025e00340168049006a0304049801f001e007401882c915c62b5c31285e3076a0abc20d8add02da321c296848b0306069457581a7033a2b92016c0490ae20b1c1648af2801b00d4006810d00590036006803f006a04bc161802d021607f401e80af07fe0fec4fe87f1016102be01a800d005a042c1aa403d81820b0c217402d807e178a006c03f006a003408585e2801b003401f812f006a178c0fe82c3068a0254041810d13de27ec21481bb134e27c401b802d06d60bdc0b5402d83fa20d2006c035001a042c09783230f55003609782c9058600fc01a80a501f600344d383b913e20e1c016830f13f209a44f6812f059227bc1918035007a05b4057402d93de020c00f800f055a01ec03c841b034a04dc4f6803d02da060c2b785750a46301401685910312035c0e581fb03da094c112400d81f604bc01a801f001e192416489a7061e00344f740fb825e00d401b80fb059227e417d81a113e103ee01a812f006e03f417b82c901f5068616489ef02d70adc4f640fd82d603f409782c900ba27b40df89f1035a17d41a485f082d7025400f830d05dd03f601a812f074e00dc16482c3003e003c15582f701f727bc4f682b713e100fe0978035034200fc07d80fd064605aa006c323014a025404989f904d227b401e816d001a31dc34b82c1190627fa07ec10901fa0f8452540fd849e0b0c13d810906ba0bdc01b80a501fa27bc50c843b065209a428f85370a32203c16f40fd84fa27e4194827d006e0174052801b0ede03f40ff87d113e6018c09b868b0ff5093e1278109014a0b0c16e81bb056a26ba16eca4b065205ae08487aa81f700fc161801f001e03ec1d582aa81f700fc18782f7058603ec0d0812f006a0b744fd89f1134e0c8c01b816b035a27b216ec03f061e0bdc16180fb0342042401a80a5025e0b744d8832317d10b76084803504fb029413e40fb860e0d7201fc1a1021200d4052812f0586025404180fb094a149c235836b05ee0c2c01f89ab04fb04fc13e82dc807f0b0c04a808306d60c2c17b80a5007e1eac19880fd0fa210ec2d689b48a5f130c25f83a488d70424293801f012a161405283f107f60ed4297803f0a76155c26d846b106914ee17b830b0f560cbc16789b28a5f29041978be88a4f0b0c3f885db003e02542c28083106a1ec2252c12f0342042401a80a5094a286451e8263007e03f4218816d141112960978109006a0f8605282b586522fa2127c09301222ff404040fd8aaa03f207dc12f03420d540848035014a093c07d8371191a05a207dc2b506aa0424052809100360f8407d87670ad6058c09b8139025a27aa1f0c355021228d40528c8d094a058a127c1a1025e093c1aa8109006a024400d83e1058a0dc42938165026e04e409689e68a4f029464643e186aa09541f08a34894b006c09b81390d1627aa1f0c2530126024410e8246856b0ad450a41a1821200d405281a086bb0254041801f001e0dac1da82aa83770d140dd4343874e1fba13ecbe70a7506ee214809501060c4c1b585cd06d901860d680608337072412d412f825e2c7c01a812f0686024400d819b026e06ec096859a837700d41a1812f033604dc0248ad5014a03043fb8b190d9614ac60680fb0a661654041800f00ee069412c81ca8337012456a80a501821fdc58c86cb0a56303407d8b230a5a122c2a687d100620b0c06a838703362cc40dd8b2504fa1a8c58941bb803e003c15582f70626018c53d419b96320b0c00f800f003a0d041658629055e2c4c20d816d030606940d3819b163904be09783e1068600d4088804906ba06ec57c435d868600d4088803106ba0dc61f8837087c304bc01a8091003604dc09c83e1025a2c3a1f0c01b026e024401a8343059604b409c81370222020c007859b161601e41878b0d06420e565dd86ca87270b0c3dc412f868600d4088803105860254041812f06d60dbc17b839507c20e4a1fecc6d0d950f8606082c30092136c1a2888d12e220ec0a680a5027e147c14485e8872b025404182c306de0dac088804906160e4c446898109522634196880a825f0d0c01a8111006204bc297856a825f0fc41a180350222059401a8343025e04fc0248a73014a2a04088803105860e542148a830bb62a1c0268a7f04ca1a8c295439590760ef441a412f827204dc04880830036003c03c830b072a16740974395877a0b0c45784a6868700d4161804913b602944fb810b01fa1d9c2b58343072a291c1f8804913b6042c40683bd02ca04fc25389ac872b0fc402489db014a042c07e87670ad6157428b880d077a0244041801b001e059409b813f027226b44f4807900ee04bc23a83bb09f60ff4524832507c10d0e02489db006a27dc052810b01fa1d9c2b582c3072a291c1b88165026e0d0a1b8c3f306e10d0e02489db014a042c07e87670ad6024400d8be906860594096813913d10e5604a8083072a0dba21dc13f00c50e564068393877a159a16ec03700c50b3e09f85688097134c1cc403585ba0b3c01a804b072a0b0c21d8393104e0424217c82f07710e56167803500960b741aa8395148e0fcc3154395859e00d4252811905860b741eb804900960ee41ca83a509d210bc1aa8527058a0fcc50a8a430872189a293ca1b100e) (ReplayFast.packedGroup 6 0x1942340cc6d0d01235646a86e29187137426f86ef11861e82470c2c911f12366224845a91ab0a2c37043358616027c19a836c91a30c3c15848cd8d0a03443cc48cb8c7e05fc32c48c78cfe033c33648c3819e197a45ec65b019e1baa45dc4e3047e141a45cc5cb170102be1e980af07991506021807e8813075c0f8428184aa1502005c23f03b608ba002c1ad001600142bd87d1091601940c184090502107245ac19708f630b2458c1c3034522be0e28494915b13f42c948ab89ba2e2a454c02501d9229e0bc819c809f043c02748a5810a02641b648a380be18f2450c12d1137004c44d489f82a604b2133c16f034e099a44dc0270559225e014802703d609ca449c2710c05223e199832707e9221e27b81b8910b11bc0dc488186760bb228ec18f0ac11186287825e824709940208460814f029c091416383aa08c2027c1630a3a013a33ac67500a108160ed8239040921fe31a85cb831e06e2025c47300960f922d4c10b1901152603a85a8845b1444200401988e2172a000c10f045a0b245cd85490012000400c487b822a213a1c6c37301960e3243bc0970132125243ac05500b60c6a439cbff0a590e3e1b9838e90db0f9c1254869808e03ca413c8270ee109e61bf827890cf06443584233832208ca430c191035d21761f385be863b0a8c18e4859834e095a42bc1a70ac1211e02d88468d3b08f411d869c90a308ec118476f87ae16fa2b6c12b0edd0dae042836a807700ec2b6484f829e02e4083415182a2092a423c27100552116179841104e20f92418c50f0372097c0e0c1c10345205e40b869a8b0b1614040482b838a1262409c8130da5209e3a882390e2d207e11d82588fdf28b45b582c716dd0f3e30183d2825304a41e744a7894e0bc2275c4eb0fee13623d8c7b10fdd205e36c81910dd9204e3ee81910ea107960f181e500551fde0f387f6900f083c26c47fb87460e7426c47f783d200aa3f9cba101011fbe38f823f0dfd1ee61a483048f6308f411d86f885c70f0417147a9820a173a3bec23b045d1dbe1c283ce8ec72bcc4ec82c915e10d6614583588e8f1b440bf86ee86c308f4105435985121dca04ec36106b2027230ec40b08c910be30e842e882b13a426c8095882a025238dc297073110860bf81f503de030425c842107311b562d086628d97138c2ab44a18de612840d3863486070b641814697869a0fe212dc1c904b5108613d84208d1f11f431a468b8a1212d40f8467782fe199e0f784b9083d19261a783f48c6b101c232462f84e60ab2313c04301e50dae04c836a8c430b5c5d2461d86760bc230cc71b0f21052e022814a8b8b0d242e24615819e07c2309c0cf03e9183e0e4847d0941179e3e087c30e16179c3e2460386760bba2fdc34d0ae90bee17d84a284b7058412d456f823615ba1e4c373079117de27185068beb115428945f388260f922f8c40b08f611922f4c3db0bcf11f42f0c4e30a09177e1a58304885f0bc421783a48bb718d42fd45c78c0e1e422dbc34d093d16b61ed83f48b370b6425d457588fa127a2b8c47d08c612c4283456f8182051a2b5c1c9094115a613882f28abb041c1d2455787b6142229dc17f0a75105e275841709b1154e2f2870a8a7707cc29d84208a8713a426c453b84f603041cc453787561962293c28b07150b460e982d08a471b8c3cf86bb0f36147e0bf86f28a1b05fc2f74303851616c418181ab01ad12ee205848508c512ae203860084ef09dc20c44a7866a0cf425744a5866a0bba249c349060112461af8386891f05741fc446b82ba0fda21dc4dd056510be04c8106885303040ee441b82361ac21fec027002e03ca1f7c1d303e50f86271823d0a0d0ed62748448872b03440ee43938ec613fa1c0c3810206173a1c8c7c107b61eca1c3c50d08010dc61b986d486bb08ec39e429f853e0c721a8c0d10bc90d1625c81f086871a5406887a0861b12045d342df81a207c216ec0d103e90b3e4758748856f03441c842b5801a185a155c38d097607c2147c265051d09f6143873280cb00e4032426f89ba1d1a127c0330d1d00d60a98034837700dc21d41b382b2150a0d0c4ef0266009c5f6809909fe0544040417385e20bbc1bc8271073105c60bf81b282d70444018859e825f0cf407ec1c3092503ee0ac83ee81af0a2c30a4061805e0182058c379079d02be0a980b4812b105c01540838a1e12ba030c677009900fe0bc81a2807b08442d74035867616da016c0b911ed007e247809b09210076245857a801b0124006812f003a007c4e882c3058e00fc02482eb012a020c3d882c900922b5a00fc01d0092003409780350586018401882c70592044401f801f05ee00b401e8a7507fa10ea01ec04905d61ee2016c01f05860b1c01f804905d6025404187b102220b24024802d061e2bfc1948394803f0b0c08882c90062012404a8083003e003c1b5802d15c60ab420d8add15d605b4643852d0fa2122c01e81830aa629d2030c00d0092007403089dd06e218aa030c0490fd20bac1c9403d827e018200ec00d025e00d4161801d007a0b1c01f803107fe0fc402482eb012a020c27d84a708522b4c53881110956199c167403f80920d14444403d803a012400682eb025e1fa441a804913aa1fa417582c308520d440b8401d801a04bc161802d06860124006801d13ba0b0c175812f005a))))) (q (q (q (ReplayFast.packedGroup 6 0xad41d4833d0c2e0ad431885e30c22024c048800f0c46033c06680c30bfe085c302801b001a04344f781ff048e27ca006c00d00922b444e8818708ae0b4c3168ad3050619d2007c00f056a0cf430885e3003705840a5400f856a052c31183f9001a003c58c818313dd003e19e86110092006c00780cb15aa2a9407982170c0a07fc12c40cb88660c8c15a80cb001a115c22c862d0c02187c0bb80750bb627c2065c2b5067a0034308801b001e0ea41d680ef0c5617ac0af85e30c46032c4dd8aa508ae0b54169862d154e2a8c141828d020d248e26b83988c2f00342298616923f0b5c2ce4859847221645c0433d801a0ec430b407580ea0cf20a5c3ad0c5504f608483b88277011c0a54139827204f409d8aa68273000409c8a7c923b017c000491985160c121c2c4ef09b20e0e1c283830055169e32f874d0eda169c3ef4873814e21cc63f4915821a200a488c08501320dba0c0c17f11d500e60c08038921b135c2dc490b862e05ca474c1dd0ce5099e1a78266918f019460b8c54915b047462f4169839622b40b448319062231c06580c90dc520c6329863b01a218fa16dc2db0cbd18560ea86148def07742f286f6904f1b84064867c904b083412448238272207a410c23b02c5150e26e854285c30be417044358a1e10d215cc3230571029e09c80a6900f053c5e347eb88de20c2356c46f037d105e0f38416861f0114138830f05591a7607380df0129199623785b2896f0a241c584b70839182e23a85b2878f0dcc352856f078d103e20780188bbb042422345a782b6207a2c9c3410801163626d87ea8aff11bc5c54563823621722a4c47303710c6615482af008a0c620c0c1810fae12143ed418188fa12043e940398fb21f7c23d87dc800b05b40d680390af600143e8848b0862022c062818082530fb409445018902127a223c397088d125e02388e888bb08fc3554133890a1872096c12d0266054c1e64447808e0ff4157443b81ca037404a4107820e0c8c2d34437832217c221ac46f08750efe59a82fd14f90d5e59a8b1102762a2203cc04300f10cfe23685cc854b0a941cc433d88ea06fa18bc027002e03b2176c6d10d820d3435c42db8d2a032437741f382a6092a0b8c1d502fe219c0c88171027a07ca133c47b093d0936632824c848711cc1f2422b84f60b5c2a4422981d607e203bc3170636027c03b418d861e15a20abc1ff04522f7c0c641278616182c00b84a48003299c52f800102ae29ba000c127000229aa0c1c32302ed049e19186651341041e164805081fb05b401980510306008628085328003000452f808709520ce40108a670b1a055204ec117020e0e741d1880680432434536809d0d59000652f89a114ba296c254833905aa0dbc1fd8a6d121a00046058a56800312a419c80210002208c4108117020e049c107839d14c2111c07e4127804200041d0810714da07ec4868bda817b09540b4409d94b6268452f809d00022f241cd81fb04a2299204ec1c514be0e6c53240218002008400d8027017a295c533812714b208ac18f8331065e0ca41918a6f14da29a453583cb05da00d452d809d038a297c532839b134108ae4d080bd14ae028c4888be8824f08ac53281270002297c05e8a571342090c52d422b94be02f452b88271341049e4128a6f14be02f452b8a67014600040e281c314ca29840ff822b04ce0b6c093832f06460eec5368a6b07f6303a16dc0bd14ae028c60942678ac61b1421a40bd94ce02f44128a6f14be0b6c0e18a6114c607145328bc503f602e452c822b14ba06dc0d3869d04cd0b6e05e882514de02e452c81c514ca070c530822b0136028c013857b0d8a2ffc4858bce817b299c05e8a6f14be055e21c833102ab31341ab40bd82aa0cfc53280bd0176208c41084471055055653382db14d6297c0aa8a61063e10dc537833d14d2055c1df4437863e10da16dc15514c20c7c044833f14ca297c01082db14ce10dc537433f81722964051802508ba125c2b28593067e0cf42bf8a6c8b27125c2b280b914b2297c0128593085a299c2ee80a3004e08ac615890b824e0ca41dd84ff14d1164e24c845c8aff29a43b5822b0bb9125e22e8a5f01f20c7c2c9857f004a296c5318255039e126c24b842d185a17760d18a6088bb2094537435788ba0b020abc2c91341055601281a28003299c52f815514d62684164832306ae10e4537815514d6000452b8a5b02ae29b44d082c90bf2126c04c80970b190ae616282b8800305545358a5b064600044d0458d885a125a0aac9a114ce1634532815914da055452b890b0bb924361978a668b1b243452b8a5b02ae29b41a0882514ce0cbc61b858d14c6127c60d4911821e296a486c82714bd242e0aa8a5b021e295a413c39b14b5209652f882714ce2f3c3628c41104a10e453342e18642099417048278662299a2fcc3250bf11bf60d381cc8d5b0e8452b448d834e1232223c4470df91a86034814c86bb0d743af469d8d3a1a8411c86ac8f631ec44134907920223d417f882891ff1d5c33c80d10db9234602284db09ba234207ac04701e9234613888d091f7058440f454386ee150a479c471054621d2477c473037d1c4e194871291d30e5c157426984d20ca416044b3843212ca44fc3d3113e0f32172c2e507d20f320ecc473054e0f92062c1d9018a07c2472c657069a) (q (ReplayFast.packedGroup 6 0x7610f801d006a016423980bf043e1ec406e40598f62016404640ef831e17c2075c7810ee60b643bb40e5831e187206ec03500b30c344964035889e0072010c18f045d007601a821f007209243d8801f003a01645a081a5058607b45ac8a390066008402840bf8ea21dc445c871680b31ec430d87b101d6016418686d10eda1c543a680af90b203da02cc7650fae1c3c1b086c8806b114c00ec45b003a00d4057822100b207e426a84cb089221dc34e80be80b3137c0fb80e901ca03743ba802304e21ad41bf401d815e087c02c81a5003610b40f68075049213ac3d8890d14622cf45aa824f02da007202cc0af006a016410f84df03f213440778835029a0c5423b4059815e037407281f7043e00d426f80ef049201643d88125050620d427481e308ee0c540a4844910ee092a083c75f03921b0a077c24909d61ec43b140eb8d8603ac3af870d047a1f3a075c7cd04161d7a057c0af074e00d2057c21f044200d405781f909aa13ac1da847901d6217443b85a281d71ec408380ef01d5041e32c879b0f4e0e3434340ef830e151a057c035043e08841d384df01de092427587b1024a1d8c1ff8835121602bc452890d0a8a28c4590810f15d902be0838309015e125445087ff0eb6151c14484b51256141a0c3c507096e138c38240eb8cc617dc32140e18cba197c23e8662806b00d422d408f924618ea01ac21f044200d41dc85130492023c2fe8106811f01640c381f906ee092426f81f701c203ac02c87b1024a0a3201ac22107720da410f8221011e03a42dc84cb104a13ac3d88034812301bc0a6403586b2180c15283d7028e00d42f38a35167e2d5c5bb8aef16ea00cc0b680a50e25023e10f824909d61ec4397836906ee023c048827b02e615a2047c4e9024a07dc1148762811b1b4c3ee87510ee2212438b4059811a023c02c4569913e12563ad873f11410a9655c8abb0592270a0b9c56911260a940b94059892a01622fec7b10249016602c82490c6617f430686390c6e1ec432249338e7e1f4a390c7210d8524c6254836892571e8423e87a2921b2434495879a925b00e43ec876507c21c3a495c28505121e32486c28705121e1a390c7210f95208e5be88228fff1d6c45087ff0e822432493c15d02b61d72491c65702be192a486c79f02f61caa485c65d0ca61d0432c45478f761e8c1c6869881f7151c33480fb074922ee14587a0914322843e745e796fa1b3c2f348a18d0e1e9c39e88ad0e191d6e3ad87108c5b13a404a8448885f1604316819285e710bc01382f28ec722843b182c705962dd2450cb7314620b245b8489785960b245b44847804e0aba411c7830ee60d343bc476394660b1451a475b8fba1a443a488ad0f6514f63b1875b0a7a276a010c021049d1dd602382ae8197032c3ba47ff8d761d0436147f7940e282c1628a048eeb1dd450d462d838a18b23baca15058a285a065c0cb05960b245ad40cb81962d7a000c031005e00023b7ca29058a28aa22fca211486117c51e475b85960b1c57c400582da00140c5471b88e216ca367c3490f2519a604d8c34892f00e445d40ef808e125c01380ee8c5f13bc2c643d383fe060c13743cf86f20f3c13883d2848f19a404a824684d709ac60346179042208c0ee40e388fa118a06dc8f30ba2006406d80e303fd180602c8055037917fe0ff8242879f0de41e780b08be7174400c85e381ce037c0ff45df80be177a2e6c4df0b99006e486801a809711cc121804b0be6104407385e289af006447986170ba10dee1bd871a84eb02b413a4493850a124a177c0330b3d02be1be80ae830f135c0fb8186816b17ac1778099016a1802158c0470561007600e818a854b02642ff422989be08a431741e389de1b3c1be828c830f1c6c0f182e9054a061a34ec3e70d3904ae095885c8d970ce424a469d82520df42b6855c87d30f5c1f44631823a08d220ac4dd08290fb61bb83cd07a617041f685a28c5b21dc128462b81e20002311c25104bd0cf619e83cc8c3f11cc5c546178822104c1744611854e07fa302c1790371180e1bb83a48c0302c419d85ea82530df409445ff8baa228405845eb86f202ba2e0c4dd09de0de426c42e981d60ba21f4c2d70b810ba6070802a85cb0fa41e682e5045a0ba425245e381be00aa1bfc37f0519176e11f86ca8b8708dc23044eb89d61c043c287250b861ddc2cbc23f173e0f5c2cb855e8b871c9411f84e3074e155c3bc4597823602c22c0c51104bd13ae27587850e021c9411f84e30ae7317c08d876f0a1115be23e887e89d71e143ba877b0e021c943bb84e303b60dcc25e84070f0110ee4858602886723ac392441586ee0a321c2c0870b2d05460a8825e8707225c1564359909e051a006c00d07090cf60068382856b003434e4095801a0252146c00d08290a0e006843a848f003427541ff801a170a0f2c00d108d061e00681e4830700343fb4177801a15ca015c00d005502fe05f8146829715bc0b1410789be2e0a066c77506b21dea065c2c716b9003600682d50569003615a800d019617fc10c8605020e18b406687ff08a618c4202814b0752188c300861f0b020d442f5414b8c5a114c318827b0e65041e22b82b4819b032c00682190c0a17bc2ff40cb843e0032061c50f0b65024e23685b28123248c0fc4049858e2cc200dc0e90731003e602875a801b) (ReplayFast.packedGroup 6 0x5ca0ecc75f0f7a1e342e2853682e7127c1fa87c2825b011c0f381e901f2015401582950756134411481e1088e051a07cc3a7008e0ea41cb814d03ce07a40f284d509da0fb41bb812d04f606fc35684750b42155a023c27b03d21354276837703b20e9c03980470542011407c86ad0b4205340b983ed025a155e18181390cfa1a1434a85570a4901ce23a8073037d0cee3e087c50f161f0c19d87788bc707bc36f443b83f6144c24d843b0c9a1d4c392877911f61e1221dc03501961d8c29e80dd18362f242c8843b0fed023e0f481f30f52092a024c049011d173610e800b072e03c22dcc83103e1169e47586468b47063c3184283850606da2d0c31106d1166e32885ed0dc1162600586ee8b0b2bdc521810f165906563c687a70f96166c3e7416f82de0652112c00b0449147628e81b88af3063438d41a383460ee211ec5a70d29015e02b823c801f00cc00781348aef10dc08545738c2e1d4a2b4cbd1093e0be420e45618c7a1a6c06786ba87c30f8434f455f81921a12075c78101d612ec3c245578d221a0c16c867c83bf077c32e454780161b7a284c6ed090a1bc2265c4cb0dad125e37086f1092e1b92275c651114618ea1fbc6ab0da608ec3594115822a0fda1f0c3e10e19134e3b887c502be1a620cfc47d033d133e418862a894f136c30f44978b361bb20cbc1970066162214fc667053d12561dd84fe883f002c0764347868e30da1fbc0b309290c960e1819c84570c9464a419f880e08aa04dc19f013616121aac23b083d063623984cf098e133426884ef089e115400f84d3032602040c681be8217042c3a143498ac2063c44242158852174a085c7d909d6024c3b2823b02961a3404986170ec9024e3a180930fae115408540938936024a085c0930fa6042c3ce84590f921d043bf410b8216024e049870f092e1f62085c0930216143c23784350692129c1aa82150f7d0d5626e8b8b010219a441581928693042c28780930e1e182c3ec823f042a1efc637809718c2049210ac0930e1e042c3ec823f09c610d42ab87ac82171b24049870f0fa61d0c0ed817b047e1f62049c21b09d6024c0ee874281271f640608215117a1e741aa83a90efe14243df85470f5a196c1ed83f707ea042c1a4834f028e1e3c3eb88070a1e0bac04945478a121efc0608215117a1e742ea827b0a8e1e3c2af805d07521ee43bf455f818205341aa45478182085445e879d0baa09ec15189330f91142610a88bd074e1e721aac00b0dd61d0c0ea868d03e20d5406483ab0cb50d161a2846489d7002c37544d389b60f9427984d8899719bc06887048933002c37643cb8796220224ac39710d10cf600a88a882bb0cf434d4141819205740a044818f0a1d4c11d872488bb117434f44778efe1e14242878088771b1409a441f88fa15c428583c11041106e20d86c687c305fc1f043ff8a220afa1f0c00b0dad0f4e31e81910c8d0f160098846874b021c2bb438d954e27ec0868ad686ff232c31e437391ca197a09cc139160a04e43538a9a80fb18f432880f1106201f448e863a86e31f74409861d0fb10d861b9880f07ea0f1413d8620845f1844117435d884e08ba1acc69101a21e7a1aac79d01a21a3219ec6bb01a219aa19dc47d0e3108ae39f822b08c501b603680a0862f19ac064863c8277039c09d83988607208c3e186cf0f05008e1a785008023004401182af10e9025e04b809909310a7e37986ec80e301c414f42a58e8a107a0a5c14b03b900b6089802d028d0a3627483a509a60ed2110c11d06e101e603c81be819b0cec21d40b586f20ecc05a80cd04410a0e2d78148842f021c10b427589021c62135c1c504bd08f60f2833c846713341f2422f89a6178c1cc4229854e0a6c1e94221816a175210bc0850c450816197826a816b0c5c05a41f98d0215e20b4c25502d1068e08b83a480f306e403c80870345077e32a82d90ca1002e10b800a830f01141cc40f9808a06fa06ec7ef112e1dba066c1731136227a05fc90d019902be1ae87ce811b22ec3c940598c4a1f52010c6cd0e7e1b0a00ec3f70f15002e00e8455043e1ec402c821f04920074005846f01b9002e10f808d0042016410f8249003a02fc09b80dd08da002c38186f90e1a1a7c38881910c6a05ec2d8848903be0b645dc823280170074010849b01f21c8427182570a0e14241998205001630ac0578c3881f3007410f824900b2037423683f10e921cf4355872701f21d2427185070a12122442640f986060e9c39540dd824a173205fc0bf004203743a7866e81bb02fc010801d08a203743a7866b0d0e02bc34640dd8e9e19ca05fc2210042007432386430cb218f422880af0cb5008600e821f0dfe1c7c0ed80bf0042221205fc21f0ebe1acc38f8771003a1da4203819108ca1214228876480b3087c3d8801d00b222140c7821f017e1ce43858b810eb902fe00e8059110a063c10f8221017e03743a88b810e2d037606e85a101f2190a05fc6ff0ee2002c38f4059843e1ec410f801d0442114402c87390e161d743de87bf015e1b0202cc0bf00b2037436a80f983b6138c12c850702c2223c07c820704ea157a06ec5a10c8d02fe37f87710e3e138c2ab85730eb1016637f86430b421c2a024c9270092058434240498c96249c33c403586aa18a41658048803b00d410f801d0eda1f7c38a803907c1))) (q (ReplayFast.packedGroup 6 0x1f432c844b0216102c242857907a6119203ec00b0c7e00fc049864b0096191c0ea846d0a1e1974203807d170e14ec03a863c80fb1974005863f007e024c325804b0c8e075431d81710c7a10d432a85a30575012e32e800b0c7e197c070804b0cb2147c24f873f17a218f41a0813a8097197c32e80150cae00fc1d4864d04ce103c085403f801600fc03e865d07a6191c005863f00960b5c32986b102361b1c32a83c1078d01f6025807d00ea077c2a4818f0c8e012c16b800b083618fa03ec6590ca6197425580750ca1012e03e818f0cba021c32f84550095021e03e818f0cba16c42f880950cb101f603e8653002a22140438659057606dc328837300ba2462043c54900fb19741e9865d001604a41bf846908160252025c5b10cb10056005804b01f602b40ef80b50c7a13ac1d3883101e201f42678087011201fc1788015156e2ab40ce81a7156902d602580ad03be195432880fb0c76024c32580b501ae1964096846f0cbe0ea429f864c825b22ac0d08647023a080206bc473094e21140ba40b581f6002c01fc63f106200fa056c0fb0096024c325800b09de02b432f8455016a0dfc21a857f08b220c407882a9017e218a05ac0ad0cbe115432c800b01f6012c328865d01ae02d432940ad8cc613bc32e80930c96144423e812d0b1a02b432c412d8ac603ec02584eb0c7a194431d800b0c7e16d40a1865301820de41cc83b304f6177c32640fb8126192c288812d01f618bc005863f0c7a1974049864b0c8e07540bd8145846e097a07dc12d08aa197c02580fb0cb904b61d3812d0182196402586510ca60a2c0a280930c96012c005812d07fa0f9c2ce84a5045905161c78654825b19740258651028e046c09686a1002e194c0a283c90ca90516049864b00960f9c1be859d045a0b9425283ad06da00a43f5412d828e046c32e800b0c7e18f443386468097002c31f804b00ea18f40a2812d0cb10516049864b0a22136c15f84710566133432a801907ca194c13d880e82770b5c13d8240825b060432341298016169c31f410583aa16e2080c4550cb21944228810b08b209f4326404b8016012c00583a7106103ee0ef872d0129024e049866281f311d42b740eb97a20fa428240ad923e2f42049c0930c8d0256227810a8127002c31f80930c2e18ea049c23b0016052c31f409183620bec233405f8dc219b402f869a811f21ac42d849d10e101ce2368c6a809718fc01fc1dd0c8d00ae2a986e6802f005c0a383a70752005c1bb813b00e603a406f80c10036023c124802b009611d423984b308b610540e88303007e07c437685750de1023e02a804b09ee097a025c073002e0ddc09d80e901be012c04784b30129012e1d4807300560e5c259804a811f006c1bb84dd09d2150c30281ea80e7005c1d5801b06ee0e9c27784c701f602042c782f28097012c22d4017802e05140db83ab0036089400b81450b5e097c27b81be802f01540398027002e10d42878150802f0ddc1cc807305360dec00b80270752015410f801b08b60eac42784dd09d2180c0a98ba3070501ce1d4805506ee0e641d383ab0036174c04882ad08aa0da44278303089e024c02b864d0cc6195c011865e80af01641c640558036011e1d58224807f1bdc377402b8a1e199200dc3ab075200fc00d804706ee00ac2798399037e07ec02a830f010209340c9845110ed01560d2825306b60bd40e38521026900ae02a84750432006c1bb83990056011c13d826f08060e9c20e812880ab06e4300803f00560ddc26e841700aa105400d8377030e06fa02ac4ed02060704109403f8056006c023837708b611bc0dc81bf007e0e6410c830f01021fcc0c9403f89da0ddc26e826f02f2106413983988037015400d8475005613cc1d3826f08de1bec15a8219007d0156023801b08de116a00dc01b09da00ac109805504de015c1d3804706ee137427d825d0a2601cc0bc888680e7114420c40578056015400d84ed09ba00a427d82130382221a02ac01b072e07ec17a836305d6010402a8261037e319c1008101015a1554218816d06b501562778055173202040ac8c6080ab13b4301401b872e04140818047005613b41bb84dd00aa039c1d08075003613bc2e081e3079a02c413b876102f206f200dc10300aa039c1bb83a111ee180406080470056069400d83bd07be04940e381fd065e302200dc01b03f6069426e82470b66116c256810b032a03ac24b80570549015602a8043037d0156081841e808f06341d3858d043217d2015c4d5008e090c1d4802a807f0cec181804907f100ae0f08047074e07440fd81a50056083c106821910360f5c01f846f06d2015402b87830676181c3b94057806a1d8c06e80cb026a2e7414840558bc600d43b1853d0fee0e6c065403f841e13b41bb820d00560eac02383a703ce135426884dd037200fc45883a5076a116c21d84ae80570eac02381e903ce078426a837708ea21d4039882f005603b413c858f05ce023a023c21903d2134407c80550452015c1d3804703ce00ac14a829704f611440858733025307643bd4057874e011c0f381e901f2015401583ab052a0a5c02e827b03c2074402b8303060a166c33e405783d20ddc02b81290f5207cc62b405781f2011c0f381e900aa00ac14b84d104520e9c14a84d509da04b4125805707ae116c181844908f2) (q (ReplayFast.packedGroup 6 0x24a449284530ab5018e01988e6807700ec07081190fc900ee07087e500c600ec4048003102a001426e84df07fa03c409b80e5103204a440e832701de0bdc17c82ff10221f8444083cb0c4e0eec3f680a3177104a60028003102a00bc03180e51032029c40684530646156c40285590fe103be031802f0ff2000c40a800506a616ec2de86c50b2a1fd40e7813504a607ec2a740e58bf21fc2070c06311860014032c3b1014d018e00280a7005e000c40a8453093a007c40e403b800a0b4c0534005805e000c26d82c3007620543fc806310121fd422d816d085a062c00285830fc231dc468880d10220c8c6104063800600ec40a82c5101900ee001803b00c625d4163898480c700ec16184db0006116c2168985124200bc48085a5000a160c4218c7711a209a44c8403b8592246c01782c30006136c22d8027085a0b2416185a50af61b143e886bd09b6137415482f700ca20ec468898106422f3a017c00312aa2004070800312aa2004072852d0fa214ac48780a7005e018c09b811911da00cc26e84df05a6252c4a7803b04c620cc35180a30c4d018e01784dd09be0464078402f90b6000c4aa8801005e000c4aa880101ca14ac6068117110616a4464402f802a039429687d1005e216c08888c8805f042426d84dd09be0ff4078813701de20cc017803b00c6252c17b82b081df042426e84df0c4e02cc464810f11050396070858711d90386164894e817b136c26f80e50ebd01360bf87cc804f23844804007921223c42ad890480070b540038003038a1b2a003c4bf004d000e00182d50fea2004077842d0ff2001462987e1063e027c19a836f10220fec195881880070b5400380ef085a000c02683f109ea097c25f84c50426153c08480e10252321c2958531180a13f42d288c1017a244a094c9471192243c0ab8882809b13741b483b9027a0bdc070804d172614ba026c033013e0134295852d181a30143e881291902220a094c5a500ca20b2080c4dd07720fec297400389b6029c00380ef085a137426f81170006111c05980f10c4e04dc08a82c70202252a08ac94f12c2234c140883a8007137408b83b907f60fc40538007097e0454163894f12c2234c4328989022205a401380030fc5045626e811707720fec077842d097e009c08a897112f2245c1978154822b11e427a825f0682136c26e82a90626053424f823c800f136c26e84df05aa029c47c82c711ea0aa4183831311fa20a4194812910f2045442983a1120a001c45f412989b6137c48a88030bba214a080c917000a20da07bc92b0f3d03be26d82d508b503960bf86dc81c3042408c81170fca215442f873b109503662be852a81af1d443a6847d0e910356087801481a71fe440684391039031e23e84070ad102e611d814a814f151c05c867b014e1c94240814a81731c943c280a70ae502d62f280c9015b0eac00a40ab886e0252054c44f0a9203bc08540a784321e0439280a70f061c043c284e3047e1902053c0a9014e1ada054c00b0dbe11543bd817f0865029e3c0846f08a206e4085847701c9024e1ac81f08113157c37340878f9a1d1c07b407d91d219b2030c73d02fe1b6202dcbf104d900f60c684a6806f11c418e40278982136c46c40258e6611ec3968723093e0e24147400d85be1e5a004c4f504be153a001c3a3063e000c197832b001206941138127006e12a40068445003d003602d803d004a004c01380bb001a13fa01ec4a910ee027201bc83b126a06a44a7400996da069401b800916c900de1d1839d000626040e188a68013069c5a44007822204fc01b806118fe14b429887d10a9a13f40dd81650012200c1958493014e06ac63f852d0fa204fc29884fd02ca06ec0308037057a002401e808707e615342958c05181a1664001832f07ba0cac1ec85a9092621cc06a80d90d62001c05580ad04ae09145a9818b05a201f4201808916110026043813f18fe14c427e81650a5a1f440dd848b0a9a14ac6028061006e0af428d809301a603640048007014a02ac054838b0a4e0bf40c280b504ae06a42338c01065e0f7405c8207040613940c540b9980a062405c40b5857a30142cc888b0b3e06bc5e7832f07ba02d411c8191178a02e605c84430962110205cc40d090612f205ac199048a1c8c231818b09620822049c13f18fe14c427e816507e614b43e881bb0a9a139c295859900c200dc15e851b015a095c05a809303562f3c47585ef07ba0912049c729035e05f404940b587e61a4c18040938126002406382928127024c06a40ad827e00dc0d680a703de1a4c06381d70602024e13f842a807b04fc63f853109fa05941f9852d0fa206ec17b854d0a5630340308037012606b40d4816b18021a4c19783d90b5221cc0538493060209fc01e80d30cea075c0f7403d87e2031c0568b7515f22d9c01e8b0e815b24c400583b10c7d029e06a80d9015207ba049c09318fe14b43e881bb05ee14ac606800310060cbc19585a9160e2ba4044874b16d9024e09f8c7f0a6213f40b2852b026200dc05383d91801022605c814f129e0272043c333100501f61978afc80970e9c2c487a10096033c1d780148097087c377874d0a220e9c3d086a50f6e16fc08d814502c500fe34a869108fa1a6200ac0150096197c01f83730cba15d4331404b820200fe01f865d0126192c331804b0a1e) (ReplayFast.packedGroup 6 0xa240024003801e000c00586e50d061cd40ea801b0019003e00787b70e6a0094013c4550f4d009635f801180160604372400f8d7e002c372800f0f4e1ecc227810b086e1cd2007c17f11d61cd2001c0030e0e1a0c00580b50dc9002600586e50cee1afa001c00b00061b92003c457014e09d404a40038d061c1c1a887968003000422c80028003000400484dd101a029c0038809058a20541fd83a10fd2000c254881d06620ee408481190f561f92003c4db09ba0aa4000800309ea13e40038313008a23442578815055e1fd440883211002000c24d800f00221ff45df86fc802300a4192400f8006126c08f40078002136c26e82a905ee2004001849b0fc2231c3fa4001814e136c26e8001121a029c26d84dd05520024001800712e20fec25483b912fa0e84084833111122fa4052811910c5000605380090006126c17b8001001e0b2c1638985129e12a44c683a1111a23e4463883b061626041968c0b11a5003e05380090006001c4b884a912fa0e84198888911ea302c467400185ee002426e8001129e003c1fd8313077220ec08481f9035a23e2007c4dd09b613e40088009130a003c1dc83a10212223401289810642202a012c4dd000613d427c84af014e002426d827111a21dd441d8865004e234c0508024801f000c27a84f9095e137426d8011014e0024469800f130209c44688775014220ec4328027004b05dc09f8114801f0fc44c2800305ee126c19085291729000626d84dd09f200440538009000613d4164800106be01cc46d800f0632264401483291202009408783a11129009646d89550012000c24d8c870ab214cc4b3859502ee071437e806d033a24ea007c8db12aa002426d84dd04e223443ba8843014221ac4808177022204fc17789668003137405382c905ee00241dc83a1021200044aa8895001e264446888430bae2402007c3291079000600184a906260c1c00484dd077204241d084db078a137c00781f3029203d4000802506523002012c997112222cc1988bea801f0c4c18384dd0772042426d83c505ee130c1dd889f026e003c3d7883e801f0ca42ec4009805e137426d800f098612fc004800300660aa2007c009005e00940078003006200ec05384db09ba0d7c486403b805e12fc26e84c3034500ce1af81a2806312fc26e84c303460fc4467897109520cbc4be8bcf0ece152c28b80311112040408781191902218a018c4dd09be045c1f1850312ba044c016883110c5009601780a7001e002400184db097e137426181a3004a2622017c2d500110096163835f055225e2007c52f1032002426e81170aa22034197800309b613741b2835f0552202413184a9179e310406982c08013000c004800509ea137416184010771002608b852e800f25c44ba82c91011001622c80a68007001401d80090212014c2998595044608740178025000600c405e81ca800700140538453004a0024001803b0212014c296848b0a56013401781c9000e00cc490800f0bca093a019c04d000a029c00483b7043a00ec0848053004a14ac26f83470055001e45f890104aa12742be80068063137c36e83ef0dfd009600280a7001200ec08480530a561464111821d009a00bc26d84530066042c01288c1117e003c0188107000a0024026802f09ca127401d810900a614ac5fc84050e660ae421e4031893a238c45f84f9034a06e407e818f025e101423288d705c21072012c0a7076e137426f810b004a23fc265884109a5009624e80c10212014c29580a7026e0edc0a3816b004a193c00f896c804b127401289291226156c1158924804b13e40dc810b093a222c2be8031004a001a018c04f125d009600784dd006213e40cb81a702de03f435d86c105da076c1b08024809f250c2ad893e8067001401d80c10006002408480530a5a122c2958c050262222c111821d009a00bc49088db120200cc09b814702d6259c327893b116a127a019c90109ba13e426f88ff039209540ae824f12ce06e432788b70a3a0482004c04d000600ec00280a7005e00cc229800900c6236a004c03100a214ac26e84df093a018c46088bf001e07ec0048831005a013c086801480c7044400a4033809a000c01d8005014e00bc26e84df08a600cc460806311ce215402880f10a5a04dc3e8808b105a189c05980d510f900ce01984dd09be01c4078808f10a6161c007852b03f615f4004855b10dd01c6019849d014e12fc26284f509ba13e426f80e1117e242442980d904be0024478821304aa02cc31380f310d201c4483875481b322fc016855b10f2241406c8c8481c304dc2c3800f0a5614c429981fb09fa1654112800904a600b40e581a7009e121c47188c5025e156c46b869311bd013e44e857d0ab62262019c4dd09be248446d886b120203c4019800f026e07ec112800904a600b402788948147114c053404d89be1bbc01d8005005e01341298219039e1c542c8851b0b0e014401883ee809b00bc00180050076028c026854f03f6003c45f876d014e00540b083ad0f85013601780050076042410e80530a6616540e6871509be1bbc2f784df0dde136c02640a392422304051806300a214ac2998535181a165428a8c1b0a72244c49280e1043a06cc49483270f6903862a781fb042203fc43e40a39182029c27a825304be018c02885330a6a165428a86610a72)))) (q (q (ReplayFast.packedGroup 6 0x3c2f0407b80261792026c00f013a05fc0264031815e07c2009c00b074e004c1118830802703040a6851100f6100404f8013028e02040188315075a0e1410c80ee81032f2c631808080f7144410c825f0446002c00980c1028e0e9c41c884f002a01ec1fd8057075a03d40678787001a1e8207ac6ef001a1b8203dc223002a002c00083a70ac2004c1ff8071016205fc06788eb0e550136019809d10c2035a009c0c1028e03d40a9886d01ea03040a3814d0002160407c804d002601ea07cc15318c103d61c380c1029a000409386b5005d0156014805481e713a41bb833707561572078c45d0da503be05186db0b01029634d8317014903ae1eb807281cb1b8433b86b88163003c058405f801e1282029c053070e014c22a80710126039402f86e106820d9405a830480a7024c07286e101ba1b74378869b0cda1bbc186810b01d61cc41d386e10dc62354029844d00e103ae288859281cb037436e849101ca086436b40e58de2138c007850681bb024c34d80dd0dde082c07286f081bb1bc406e825901cb08ec36c40dd8126037422a807101ca017c370866d02b618fc1db80b5060a0d041c340e581ba039437780eb0cda056c1d7863e81d7024c0cd869a81cb124406ec0dd0db10386065807281bb19b4373815f103e1bc2053c2cd014d03661a780a681ab0eec125400387ce000a065c37d0005028e000873681271b6401986f101461bbc014809309121b7411d81a51872095a049c0a30dde00a436e80cb00e21bc404980030db200cc11d850717a212d428583c110a1024e01980a30dde00a436e80cb00e21bc436c823b17a2141c16b80928147032c03886f109360354019800f0146042c270873301ba03ac46a40938a1612d41eb80930461028e06c80a281bb11d443f40d98de2126c00780cb00e200cc5e882d70e321cfc2ba86e104f60d0412040d580661bc4065800300e211f45e882d901f21b82069c6090bfd032e22a86ef019302a401940bd801e0694058c817006602f40198817089e02c205fc44f00e102f6007861d021502d614380a6816318d403840af83aa074c37c40a58d3602862f2869e8127046c1e8403d85ee0b5c16c80030bd600f2043c45500e1018e39f803280a31bcc019402988c2143c237802908aa01c4237847910fe00ca014c193005100ce0318051002e014401987690fba1a443a4823b087e0e9c3e040518f3e014400586ed06b20aaa031c6cd0e9200cc3b487dd0476095c00580870dd9014624c87dd00661da43a4823b014900ee33b8070806700cc3e083ad012500ce028800300661a4404987490fba0ea4110879e80671264028806300021f043ee839100661f6c3a482150b8d00ce3a480510006018c3ee850f08aa01c40508691000200cc332803b0f821e7c3c8828b00161bb43f385db002a086c38840a18932014400180a10e91024e02880930a1e029c00180630066199401d86190f3d028608e85c302c5024e3a4821f0dda075405780a10f820e9c04940a1815e1d2402880a0815f1f6c053805100c61f7400087c107221922028c0b100a2002c05786ec80a31d24028821f00c60854376405180c601443ed80b100021f043cf87490f220d3400586ed016a0174182891900e2115c02940b588520532058c0630e921f7400d85970e2101ee03d82191759018e00586ed0d9a018c038817f059d018e22a87db0432018c3ee830d012902be1ac81dd0e9102960a587488143000c3ee869100161bb41108141015a1e7a04ec6d10d9a11f43694065802a12dc032400f8de2003c377409b8ada000a045c3d1000501ce1e6800280d302c40014067896e029a029c285014d00f61e785d4806b1bb434d86d901561bba019c4f3037213c40d28253038e097c0c980671781000601e801704461604016821900ea1abc1d680a7055203ec05f8363000200c4141806900de06d403988af06da16141168039073e032c21683b50c5a037429e803509aa043c095803300a501ce1f5822d06720a3422d407181361d7c0458071013a01cc00a409d8136088c3af409b80e2094c057873d02961f3c30b868680e71a1c0648072811f11b428780288117023c361825301161f3c386800b0dd2074c3e5871d0e79023e0058223002a1ba400b879b019e01ca028c50f00a1022e10c875e810f215c475407383ba1cf2028c46f00a101c600586e880db002c37840638e221d2411f87dc80a7288422f848d14090006000857e80a30004159404f80021fea026c001067d0116000809c807700045c1403380020e4a018c001171500be00085668053000427d402780021362011c02303e9009637887cf0da6147c3ee40238bca0f8200fc00b093e021a008c29b054e060a007c47d0dd9002611d83488007003c004878900221e9c00180230516007a011c0110f4e1cfc3d9401f802e1e5a008c4550f6e1eec00480070f11002600487b7004e1cd400180110d7e0854014401180221cd2004c00300121e9c03a802505321eec23882a3053a09ec3d9847d0d7e126c39a81910046113c00f816701362512011c0a7000211f40118b8b0eb208ec0bd84b50a0d00963dd87b308fa000c03a86bf004a100c37a8734804b00243d3847107c9008e3cb87a5069e008c1c583f5040a0b32004c7bb00060094004402980161b92012c19f0f6500361a580a6800b) (q (ReplayFast.packedGroup 6 0x1a6c1aa83f7019615c416b80eb0a1500b6019819110261f1c359402b800a009403a86ab01ae15ac38f4025800a1f7c0028589000a1db405c874c8043002c36c4005800a115401040058016001436e871f004a001401686b30eae01d40158754805b001400586dd005a1c7a004c6dd0eae19e41ca871e800b002c002872b0dc6002435d802d88aa03e2004c0090f4500ae1458086800b11540028070804f0e5434a402591fe0772011c0ab00e1007622b800c803705fc05f401987ae022a00bc66700e1004601b80030032005c0058093003600741d480110756005401182db0ded008e06c80890aa500661d4801d003600dc0018019003f1b4406c86c08033006400583a9003a006c01b800300761b9c06c86ee80370eac005802b0a1e00741a08011003611b4041845104be025c1358250803b002c1d5802b0756007c00e802308ea0e9c0124023803e004401183a7105e0304018802580320044038803d053d008e0018023003e0074189827b003200440df8071007a108a00fc01d004600640388011002e0eac0138037005e00640168017075200441d3882f1222030406f802500d60dbc079810b0072007a012c07106360b5c0198025080e038c025402d86220c5418483a7105e037c1d4891109ee00441bb814901aa01cc10b8b92804f11b401380c30449009e17a8043176e049200dc01900aa01c41d4801b016a0392011c3ab001600640158003004e00b402280290045011600c8071002200f600a80a502fe00f2011c01900e20044019873f04f620bc0608031014a008c02f8746806300c4049402d80a201c2013c0270016006400b802b002200540228903011e282c0168b3f01e202f405781ee805b2c54016810f15b9011603883c30066023c050874680870f8403880f102fe018411f86f0807b1b9c247866c805f09ec031402b80220892013c00b003b0e9c00e80c100320ddc1cc827b0043018c038401d80320eac00e8071075200440108101004e1cfc07a80fd085a1b5c34d86d903b60c141fa84230356029c18082e30469009e38186e10a1a1ae2010c01900e20ea407f401d802a006403883a90022005c1d3801d104e02d4031401d812600ac2f2848f0cdd006e22880f4803300441d5822500320eac00a83a9074e174422a830306d2004400d8147109e015a00dc3a900320eac008837707320e9c2e8845506d20c0c21383c3089e042c10f801500ae213c02780bb008a02142d581390d32006c03e401988aa009c00e802f09ae036c1d3840f003200540858403099200cc30183d700420dd416b80ec804300441d483a7021603045c9809f11de0082017c02f006f0044023402f805e02b201ac18f019d00be0848011043e009c19e80c1005e15042398078805f23bc0188034804f03a40608017002200cc227810b081600860188020803b0e5c00880b3075621ec2a28085003a135400c82430e6e02dc0fb81ea803b0074027842500220f54059801d009e07fc02183ab0a8a104c43d83a100d20264208849505d208bc1d483a701820c6c1b5845500660ea4008830300fa0d5c01e8052804300cc34d86d90a121bd200ec4f30465004610c8010803700cc413803d09750046010801b00220e9c1d5801d0086039c07d8027068200dc083402780921154051401d80420044153882e8023008400e85d1074e03ec017845506060da41d586a906ee0e6400a80110786016408182288023008400e83a7005e1aa41bb83990022174407d845506060da427688dd06ba009a017c021001603ec1d5801d074e17440248455002a0da41818aa7104e022434b82da803b006c01780df00ee01fc1d585cd074e008408180fb0016033400e410788aa0c0a00ec04907020f5c22a836906062ca41df801c819b0ddc06685ce80ef00bc06f85cd00420eac00a801b08e201dc22782d700660e9c085838107ae03b625d869908d61f12017c3ab0042002c076802f11e617ca017c02108aa03041d3801b07560054005802f020e1b7437386ef02c21a5a083c1dd0d561ce438f825b0e9903ee22b802180160e9c03880210182006c10c83ab002a041c07d86e6820f1a2436086b30d5623ec36940fd8d1203f2080c6c10d121b9a07fc0b5005f00bc37040f581ea042a07ec1dd0d55028e1fc80a30d81008601083a701fa01c437381810e7103f6038802106ee0eac00a8219084203ee37886d911f61b72010c01b06ee0e6413d802081f3060403840cf819e042a07ac73300e103be3f38014819f00cc01c861c81471d740cd87c28103002c36e4007800e01c203dc00b0125014e3c9878b0e0617a43ca404b8da21a24377402f83ba1c9a001c02f0006002c0258511028a014a025c21901dd00be001822d0682086403d800b0a2200cc017804b010210bc15f80a18aea0092040c02f000608642c0822d175a19a41d6836c805f08642c08003045a12441b380a3107200ba03dc219001603bc04940038016000c03d809280070864040800308aa01c400986890141000e040845500e2033c00586e10d3600cc00187090db101ee10c807b07ae004c2888717028a1a2a067c3d70016004c28880cf0002160411b815918c2023c15f80250a16003c0ee80d6819f0864005800301de19b437880cf0dad020610c808100161b5c077c0130061033e45686d88103002c1eb807b0de2) (ReplayFast.packedGroup 4 0x1c038874d00161bbc3a388ea800f00243ef8075089e042c003803280131e840048071011a001400586ef044603ba004c03300121524227803480131f7c04a80078da204cc0c8874c800b001400380090b120d0c0ee874c801b019c0384009800e00340058008801b0014003800d0032006c005800e803701b401080070476142c1eb800b01b900660198019003a11f400d401d872a1d4200dc0d103ea006c11d82df056e03142048345097201042318265024611fc2b2858b0ce212d42da876b0a09006e28384b505bd006601986990ce600fc11d882106aa15c4285811b05ae0062006c7a30e56002c3ab80070cfe185c3714007800a009400d80070f461e543a88771001a1b4c01981c9005a0244005804d0045003601984ab015201c2003c00b0066003400d80070dc202e43934007800e01c40638024800f009400680070036007437087270d72075423985cb0ef9007623e801d093d003600d80250eae1d5438f800b0dba185400a803308fa127c2fd800d076e1d72003c02b00361d5401280810e3e23ac0bf8006805700cc30780248037002c015801b042a024a00dc033001600ac0128005005e06440588031006e1dc400d8b7e806f00dc20380be806f00ac012847d0de900c62bb8032805f00cc002809d004a00ac36986b30016))) (q (q (ReplayFast.packedGroup 3 0x2400a872b0ea200140008739000e01c400b8727001a0fd41eb801b07b60b5c070401b8516149200bc075001100560048215001200140008223000e126c00a86150f3203dc2db8786801f03240034009800a000c00480190066005c007800709360024055801e8033113c003849b021600e42808370802f003c00381370e561aac39c875101b20fe41fa85ad07ae0f74065807305ae00cc23e85710b92128c02d81a70c25003e22b8008801b1ce41a687268013005c038817f0d561aec30a8064800f001c22a8009000e0014014800b0a450026003845908aa0032003c5890e9a1e84013874d0012001c10a8588800f) (ReplayFast.packedGroup 2 0x260ea800903e2000400280131199002600081ed020a005c0038009002a1aea00bc009000e00041ca866b002b23ac0bf83b100e2003e06c80188013003c1d88071000e126c06c806701ee127a000c007000a002400080150e7218343a8801700ea23bc006806f0b5a0fd406583d700e6026c22b80d2802f)) (q (ReplayFast.packedGroup 1 0xcc05480710ea21a3c0c781b705760174393800d1231000600280090e56000416e8672800b00240018739000e07b403081a508ae003a001c0030009) (ReplayFast.packedGroup 0 0x1100160004003849b016201ec000c00100121aac00180070e56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23051 : (runProg 6 (evenMask 217) (s23051,get4 s23051 0) p23051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h92 h93 h94 h99 h107 h108 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u116 (R u108 (R u92 Z3117 92) 108) 116)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s23051 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5986 u68 68) u88 88),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1359,(R (R (R Z6793 u68 68) u82 82) u83 83),Z1359,Z1359⟩,(R (R Z2504 u80 80) u110 110),(R (R Z4308 u60 60) u124 124)⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z6188,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨Z1718,(R (R Z6964 u83 83) u99 99),Z1718,Z1718⟩,Z2830,Z5031⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R Z6382 u82 82),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7284,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3230,(R (R Z5452 u60 60) u124 124)⟩,⟨⟨(R Z885 u20 20),(R Z6630 u99 99),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u121 (R u107 Z2125 107) 121),Z3505,(R (R (R Z5703 u60 60) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6030,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z6821 u68 68),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4566⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R Z6236 u80 80),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1753,(R (R Z7071 u80 80) u88 88),Z1753,Z1753⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5221 u127 127)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z6430 u83 83),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u7 Z1981 7),(R Z7453 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3324,(R (R Z5520 u93 93) u127 127)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6713 u68 68),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u108 (R u107 Z2222 107) 108),Z3632,(R (R Z5786 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z6860 u68 68),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,(R (R Z2636 u52 52) u179 179),Z4801⟩,⟨⟨Z440,(R (R Z6298 u80 80) u83 83),Z440,Z440⟩,⟨(R (R Z1791 u3 3) u43 43),Z7149,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u121 Z2951 121),(R (R Z5296 u60 60) u124 124)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6484,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z2030,(R Z7538 u82 82),Z2030,Z2030⟩,Z3382,(R Z5578 u93 93)⟩,⟨⟨(R u71 Z1169 71),(R (R Z6737 u68 68) u88 88),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2310,Z3754,(R (R (R Z5848 u60 60) u117 117) u124 124)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z6136,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,Z2738,(R Z4902 u127 127)⟩,⟨⟨Z476,(R Z6340 u80 80),Z476,Z476⟩,⟨(R Z1894 u5 5),(R (R Z7220 u83 83) u99 99),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u57 Z3029 57),(R (R Z5371 u60 60) u124 124)⟩,⟨⟨Z777,(R Z6574 u99 99),Z777,Z777⟩,⟨Z2071,(R Z7640 u88 88),Z2071,Z2071⟩,Z3443,(R Z5643 u117 117)⟩,⟨⟨(R u121 Z1265 121),(R Z6763 u68 68),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2423 u15 15) u43 43),Z4026,(R Z5954 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5998 u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z6800 u68 68) u82 82),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R u57 Z2515 57),(R Z4390 u93 93)⟩,⟨⟨(R u71 Z322 71),Z6202,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1726,Z7022,Z1726,Z1726⟩,Z2839,(R Z5047 u117 117)⟩,⟨⟨Z546,(R Z6398 u82 82),Z546,Z546⟩,⟨Z1953,(R Z7352 u88 88),Z1953,Z1953⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5487 u127 127)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z6642 u99 99),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,Z2145,Z3521,(R (R Z5730 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6046 u82 82),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1459,(R (R Z6831 u68 68) u88 88),Z1459,Z1459⟩,(R u116 Z2598 116),Z4662⟩,⟨⟨(R u1 Z395 1),(R Z6252 u88 88),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1759,(R (R Z7084 u82 82) u88 88),Z1759,Z1759⟩,(R u116 Z2910 116),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z629,(R Z6446 u83 83),Z629,Z629⟩,⟨(R u7 Z1990 7),(R Z7463 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3328,(R (R Z5541 u93 93) u127 127)⟩,⟨⟨Z1079,(R (R Z6718 u68 68) u83 83),Z1079,Z1079⟩,(R u108 (R u107 Z2270 107) 108),Z3644,(R Z5828 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6100,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6866 u68 68) u99 99),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R Z2665 u83 83) u99 99),(R (R Z4825 u93 93) u127 127)⟩,⟨⟨Z452,(R (R Z6306 u80 80) u88 88),Z452,Z452⟩,⟨Z1825,(R Z7157 u99 99),Z1825,Z1825⟩,(R u121 Z2955 121),(R (R Z5305 u60 60) u124 124)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z6500 u88 88),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z2041,(R (R Z7546 u82 82) u99 99),Z2041,Z2041⟩,Z3388,(R (R (R (R Z5582 u60 60) u93 93) u117 117) u124 124)⟩,⟨⟨Z1197,(R Z6743 u68 68),Z1197,Z1197⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3820,(R (R Z5855 u60 60) u124 124)⟩⟩,⟨⟨⟨Z287,Z6148,Z287,Z287⟩,⟨(R u1 Z1672 1),Z6895,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4932⟩,⟨⟨Z485,(R (R Z6352 u82 82) u83 83),Z485,Z485⟩,⟨Z1908,(R (R Z7241 u88 88) u99 99),Z1908,Z1908⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z5406 u60 60) u124 124)⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z6584,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z2077,(R (R Z7705 u88 88) u99 99),Z2077,Z2077⟩,Z3470,(R (R (R Z5648 u60 60) u117 117) u124 124)⟩,⟨⟨(R u121 Z1277 121),(R (R Z6772 u68 68) u99 99),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2429,Z4098,(R Z5962 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6006 u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1373 92),(R (R (R Z6807 u68 68) u83 83) u88 88),(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u121 Z2541 121),(R (R Z4462 u60 60) u124 124)⟩,⟨⟨(R u71 Z327 71),Z6210,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1735,Z7045,Z1735,Z1735⟩,(R (R Z2873 u117 117) u127 127),(R (R (R Z5052 u60 60) u117 117) u124 124)⟩,⟨⟨Z557,(R (R Z6408 u83 83) u88 88),Z557,Z557⟩,⟨Z1962,Z7383,Z1962,Z1962⟩,(R u126 Z3306 126),(R (R (R Z5504 u60 60) u117 117) u124 124)⟩,⟨⟨Z1032,Z6654,Z1032,Z1032⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z3547,(R (R (R Z5748 u60 60) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6056,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6848 u68 68),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2626,(R (R Z4702 u60 60) u124 124)⟩,⟨⟨(R u1 Z402 1),(R Z6268 u99 99),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1763,(R (R Z7100 u83 83) u99 99),Z1763,Z1763⟩,(R u57 Z2939 57),(R Z5243 u117 117)⟩,⟨⟨(R Z649 u93 93),Z6460,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u7 Z1996 7),(R (R Z7469 u80 80) u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3355,(R (R Z5562 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6726 u68 68),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u108 (R u107 Z2277 107) 108),Z3651,(R Z5832 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z6112 u80 80),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6875 u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u116 (R u84 Z2699 84) 116),(R (R Z4857 u60 60) u124 124)⟩,⟨⟨Z459,(R Z6320 u80 80),Z459,Z459⟩,⟨(R u116 Z1856 116),(R (R Z7189 u80 80) u83 83),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2960 121),(R (R Z5310 u60 60) u124 124)⟩,⟨⟨(R u71 Z745 71),(R (R Z6508 u88 88) u99 99),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2052 u8 8),(R (R (R Z7581 u83 83) u88 88) u99 99),(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3417,(R (R (R (R Z5586 u60 60) u93 93) u124 124) u127 127)⟩,⟨⟨Z1235,(R (R Z6749 u68 68) u80 80),Z1235,Z1235⟩,(R Z2345 u110 110),Z3854,(R Z5863 u117 117)⟩⟩,⟨⟨⟨Z291,Z6166,Z291,Z291⟩,⟨(R u65 Z1692 65),Z6909,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2815 126),(R Z4976 u93 93)⟩,⟨⟨Z489,(R Z6366 u82 82),Z489,Z489⟩,⟨(R Z1921 u117 117),(R Z7265 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z3195 126),(R (R (R Z5417 u60 60) u124 124) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6602 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2082,(R Z7769 u99 99),Z2082,Z2082⟩,Z3489,(R (R (R Z5652 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z6782 u68 68) u80 80) u88 88),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2454,Z4210,(R (R Z5970 u68 68) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6018 u68 68),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z6812 u68 68) u83 83),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R Z2556 u117 117),Z4514⟩,⟨⟨(R u71 Z331 71),Z6222,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1744,Z7056,Z1744,Z1744⟩,(R (R Z2877 u117 117) u127 127),(R (R (R Z5056 u60 60) u124 124) u127 127)⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z6420 u83 83),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R Z1974 u110 110),(R (R (R Z7416 u80 80) u83 83) u99 99),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3319,(R Z5510 u93 93)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z6672,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,(R Z2187 u110 110),Z3606,(R (R Z5772 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6072,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1554,(R Z6855 u68 68),Z1554,Z1554⟩,Z2632,(R (R (R Z4732 u60 60) u124 124) u127 127)⟩,⟨⟨(R u65 Z424 65),Z6276,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7138 u99 99),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u57 Z2946 57),(R (R Z5266 u60 60) u124 124)⟩,⟨⟨Z653,Z6472,Z653,Z653⟩,⟨(R u71 Z2013 71),(R (R (R Z7494 u82 82) u83 83) u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3373,(R (R (R Z5570 u60 60) u93 93) u124 124)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z6732 u68 68),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,(R (R u108 Z2294 108) u124 124),Z3689,(R Z5836 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6124,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6885,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u116 (R u84 Z2711 84) 116),(R (R Z4892 u60 60) u124 124)⟩,⟨⟨Z466,(R Z6328 u80 80),Z466,Z466⟩,⟨Z1879,(R Z7207 u82 82),Z1879,Z1879⟩,(R u121 Z2964 121),(R (R (R Z5338 u60 60) u93 93) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z6524 u88 88),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2058,(R Z7604 u83 83),Z2058,Z2058⟩,Z3427,(R (R Z5630 u60 60) u124 124)⟩,⟨⟨(R u57 Z1245 57),(R Z6756 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2403,Z4006,(R (R (R Z5868 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨Z295,(R Z6178 u82 82),Z295,Z295⟩,⟨(R Z1706 u99 99),Z6927,(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2825,(R (R Z4989 u60 60) u124 124)⟩,⟨⟨Z493,(R (R Z6374 u82 82) u99 99),Z493,Z493⟩,⟨Z1925,(R Z7273 u99 99),Z1925,Z1925⟩,(R u126 Z3204 126),(R (R (R Z5429 u60 60) u93 93) u124 124)⟩,⟨⟨(R u65 Z854 65),Z6618,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2115 121),(R Z7800 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3498,(R (R Z5691 u60 60) u124 124)⟩,⟨⟨(R (R Z1339 u82 82) u94 94),(R (R Z6787 u68 68) u80 80),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z4240 u117 117),(R (R Z5978 u68 68) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5988 u68 68) u88 88),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1362 u28 28) u155 155),(R (R (R Z6795 u68 68) u82 82) u88 88),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,Z2507,Z4350⟩,⟨⟨(R u71 Z319 71),(R Z6190 u88 88),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1720,(R Z7009 u99 99),Z1720,Z1720⟩,Z2833,(R (R Z5034 u60 60) u124 124)⟩,⟨⟨(R u107 Z535 107),(R Z6384 u82 82),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7300 u80 80) u99 99),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3231,(R (R Z5462 u60 60) u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z6632 u99 99),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u121 Z2126 121),Z3506,(R (R Z5705 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z6822 u68 68) u99 99),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z4582 u60 60) u124 124)⟩,⟨⟨Z387,(R Z6240 u82 82),Z387,Z387⟩,⟨Z1755,(R Z7074 u80 80),Z1755,Z1755⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5222 u93 93)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z6432 u83 83),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u7 Z1984 7),(R (R Z7454 u80 80) u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3325,(R Z5524 u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6714 u68 68),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u108 (R u107 Z2225 107) 108),Z3633,(R (R (R Z5788 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6082,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z6862 u68 68),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,(R (R Z2638 u52 52) u179 179),(R (R Z4811 u60 60) u124 124)⟩,⟨⟨Z444,(R (R Z6300 u80 80) u83 83),Z444,Z444⟩,⟨Z1818,(R Z7152 u99 99),Z1818,Z1818⟩,(R u121 Z2952 121),(R (R Z5301 u60 60) u124 124)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6490,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z2035,(R (R Z7539 u82 82) u99 99),Z2035,Z2035⟩,Z3384,(R (R (R Z5579 u60 60) u93 93) u124 124)⟩,⟨⟨(R u71 Z1171 71),(R Z6739 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2313,Z3756,(R (R Z5850 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z6138,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u1 Z1663 1),(R Z6890 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z4903 u60 60) u124 124) u127 127)⟩,⟨⟨Z481,(R Z6346 u80 80),Z481,Z481⟩,⟨(R Z1897 u5 5),(R Z7222 u83 83),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u57 Z3031 57),(R (R Z5380 u60 60) u124 124)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z6576 u99 99),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z2072,Z7659,Z2072,Z2072⟩,Z3445,Z5644⟩,⟨⟨(R u121 Z1270 121),(R (R Z6764 u68 68) u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2426 u15 15) u43 43),(R (R Z4042 u60 60) u124 124),(R Z5956 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6000 u68 68),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z6801 u68 68) u82 82),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,(R u57 Z2518 57),(R Z4392 u93 93)⟩,⟨⟨(R u71 Z324 71),Z6204,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1729,(R Z7039 u82 82),Z1729,Z1729⟩,Z2842,Z5048⟩,⟨⟨Z547,(R Z6400 u82 82),Z547,Z547⟩,⟨Z1954,(R Z7370 u99 99),Z1954,Z1954⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5492 u60 60) u124 124)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z6644 u99 99),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z3524,(R (R Z5736 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6048 u82 82),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1461,(R (R (R Z6832 u68 68) u88 88) u99 99),Z1461,Z1461⟩,(R Z2611 u82 82),(R (R Z4666 u60 60) u124 124)⟩,⟨⟨(R u1 Z396 1),Z6260,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1760,(R (R Z7088 u82 82) u99 99),Z1760,Z1760⟩,(R u116 Z2916 116),(R (R (R Z5233 u60 60) u93 93) u124 124)⟩,⟨⟨Z632,(R Z6448 u83 83),Z632,Z632⟩,⟨(R u7 Z1992 7),(R Z7465 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351,(R (R (R Z5549 u60 60) u93 93) u124 124)⟩,⟨⟨Z1082,(R Z6723 u68 68),Z1082,Z1082⟩,(R u108 (R u107 Z2272 107) 108),Z3645,Z5829⟩⟩,⟨⟨⟨Z156,Z6102,Z156,Z156⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6869 u68 68),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u116 Z2693 116),(R (R Z4836 u60 60) u124 124)⟩,⟨⟨Z453,(R (R Z6308 u80 80) u88 88),Z453,Z453⟩,⟨Z1831,Z7158,Z1831,Z1831⟩,(R u121 Z2957 121),(R Z5306 u127 127)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6502 u88 88),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z2042,(R (R Z7547 u82 82) u99 99),Z2042,Z2042⟩,Z3390,(R (R (R Z5583 u93 93) u117 117) u127 127)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z6745 u68 68),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,Z2336,Z3821,(R (R (R Z5858 u60 60) u117 117) u124 124)⟩⟩,⟨⟨⟨Z288,Z6150,Z288,Z288⟩,⟨(R u1 Z1674 1),Z6896,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 Z2809 126),(R (R Z4935 u60 60) u124 124)⟩,⟨⟨Z486,(R Z6356 u82 82),Z486,Z486⟩,⟨(R Z1918 u117 117),(R Z7243 u88 88),(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u121 Z3059 121),(R (R Z5410 u60 60) u124 124)⟩,⟨⟨Z811,Z6592,Z811,Z811⟩,⟨Z2078,(R Z7707 u88 88),Z2078,Z2078⟩,Z3471,(R (R Z5649 u117 117) u127 127)⟩,⟨⟨(R Z1282 u93 93),(R Z6774 u68 68),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u107 Z2432 107),(R (R Z4114 u60 60) u124 124),(R Z5964 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6008 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1393 u83 83),(R (R Z6809 u68 68) u83 83),(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u121 Z2542 121),Z4470⟩,⟨⟨(R u71 Z328 71),Z6212,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1736,(R Z7046 u99 99),Z1736,Z1736⟩,(R Z2874 u117 117),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u92 Z575 92),(R Z6414 u83 83),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1963,(R (R (R Z7404 u80 80) u82 82) u99 99),Z1963,Z1963⟩,(R (R Z3315 u124 124) u127 127),(R (R Z5505 u117 117) u127 127)⟩,⟨⟨Z1041,Z6656,Z1041,Z1041⟩,(R u108 Z2164 108),Z3548,(R (R Z5750 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6058 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z6849 u68 68) u99 99),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2629,(R (R (R Z4716 u60 60) u117 117) u124 124)⟩,⟨⟨(R u65 Z415 65),Z6270,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1764,(R Z7102 u83 83),Z1764,Z1764⟩,(R u57 Z2940 57),(R (R Z5245 u60 60) u124 124)⟩,⟨⟨(R Z650 u93 93),Z6464,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u7 Z1997 7),(R (R Z7471 u80 80) u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357,(R Z5563 u93 93)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6728 u68 68),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u108 Z2279 108),Z3661,(R (R (R Z5833 u60 60) u117 117) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z6114 u82 82),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1606,(R Z6877 u68 68),Z1606,Z1606⟩,(R u116 (R u84 Z2702 84) 116),(R (R Z4866 u60 60) u124 124)⟩,⟨⟨Z461,(R (R Z6322 u80 80) u99 99),Z461,Z461⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7194 u80 80),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2961 121),(R (R (R Z5312 u60 60) u124 124) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z6512 u88 88),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2053 u8 8),(R (R Z7587 u83 83) u88 88),(R Z2053 u8 8),(R Z2053 u8 8)⟩,Z3422,(R (R Z5596 u60 60) u124 124)⟩,⟨⟨(R u57 Z1239 57),(R (R Z6750 u68 68) u82 82),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2346 u110 110),Z3866,(R (R (R Z5864 u60 60) u117 117) u124 124)⟩⟩,⟨⟨⟨Z292,Z6168,Z292,Z292⟩,⟨(R u65 Z1694 65),(R Z6910 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2816 126),(R (R (R Z4977 u60 60) u93 93) u124 124)⟩,⟨⟨Z490,(R Z6368 u82 82),Z490,Z490⟩,⟨(R Z1922 u117 117),Z7267,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z3197 126),(R Z5423 u93 93)⟩,⟨⟨(R u1 Z827 1),(R Z6604 u99 99),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2089 57),Z7771,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3491,(R (R Z5661 u60 60) u124 124)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z6784 u68 68) u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2463,Z4214,(R (R Z5972 u68 68) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6020 u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1426 92),(R (R Z6813 u68 68) u83 83),(R u92 Z1426 92),(R u92 Z1426 92)⟩,Z2560,Z4530⟩,⟨⟨(R u71 Z332 71),Z6224,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1746,Z7063,Z1746,Z1746⟩,Z2878,(R (R Z5206 u60 60) u124 124)⟩,⟨⟨Z599,(R (R Z6422 u83 83) u99 99),Z599,Z599⟩,⟨(R Z1975 u110 110),(R (R Z7418 u80 80) u83 83),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3320,(R Z5513 u93 93)⟩,⟨⟨(R Z1070 u93 93),Z6680,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u108 (R u107 Z2216 107) 108),Z3609,(R (R Z5777 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6074 u99 99),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1557,(R (R Z6856 u68 68) u99 99),Z1557,Z1557⟩,Z2633,(R (R Z4749 u60 60) u124 124)⟩,⟨⟨(R u65 Z427 65),Z6284,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1788 u3 3),Z7140,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u57 Z2947 57),(R (R Z5275 u60 60) u124 124)⟩,⟨⟨Z654,Z6474,Z654,Z654⟩,⟨(R u71 Z2018 71),(R (R Z7505 u82 82) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375,(R (R Z5571 u93 93) u127 127)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R (R Z6733 u68 68) u80 80),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,Z2295,Z3691,(R (R (R Z5837 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6126 u88 88),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6886 u80 80),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R u116 Z2713 116) u124 124),(R (R Z4896 u60 60) u124 124)⟩,⟨⟨Z470,(R Z6330 u80 80),Z470,Z470⟩,⟨Z1885,(R (R Z7208 u82 82) u99 99),Z1885,Z1885⟩,(R u126 (R u121 Z2996 121) 126),(R Z5348 u117 117)⟩,⟨⟨Z770,(R Z6532 u88 88),Z770,Z770⟩,⟨Z2067,(R (R Z7605 u83 83) u99 99),Z2067,Z2067⟩,Z3428,(R Z5631 u127 127)⟩,⟨⟨(R u57 Z1248 57),(R (R Z6757 u68 68) u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2404,Z4010,(R (R (R Z5869 u60 60) u117 117) u124 124)⟩⟩,⟨⟨⟨Z296,(R Z6180 u82 82),Z296,Z296⟩,⟨Z1712,(R (R Z6939 u80 80) u99 99),Z1712,Z1712⟩,Z2826,(R (R Z5000 u60 60) u124 124)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z6376 u82 82) u99 99),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1928,(R Z7275 u99 99),Z1928,Z1928⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5435⟩,⟨⟨(R u65 Z856 65),Z6620,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2117 121),Z7809,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3500,(R (R Z5696 u60 60) u124 124)⟩,⟨⟨Z1341,(R (R Z6788 u68 68) u80 80),Z1341,Z1341⟩,(R u108 Z2485 108),(R (R Z4246 u60 60) u124 124),(R (R Z5980 u68 68) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5994 u68 68),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z6798 u68 68) u82 82),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u57 Z2509 57),(R (R Z4362 u60 60) u124 124)⟩,⟨⟨(R u71 Z320 71),(R Z6192 u88 88),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1723,Z7013,Z1723,Z1723⟩,Z2836,(R (R Z5040 u60 60) u124 124)⟩,⟨⟨(R u107 Z538 107),(R Z6390 u82 82),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7302 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5471 u60 60) u124 124)⟩,⟨⟨(R Z888 u20 20),(R Z6634 u99 99),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u121 Z2128 121),Z3517,(R (R (R Z5707 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6040,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u92 Z1443 92) u124 124),(R Z6824 u68 68),(R (R u92 Z1443 92) u124 124),(R (R u92 Z1443 92) u124 124)⟩,(R u116 Z2587 116),(R (R Z4644 u60 60) u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z6244 u83 83),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1756,(R (R Z7075 u80 80) u99 99),Z1756,Z1756⟩,(R u116 Z2905 116),(R Z5227 u93 93)⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z6438 u83 83),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u7 Z1986 7),(R (R Z7461 u80 80) u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326,(R (R (R Z5530 u60 60) u93 93) u124 124)⟩,⟨⟨Z1076,(R Z6715 u68 68),Z1076,Z1076⟩,(R u107 (R Z2241 u99 99) 107),Z3635,(R (R Z5821 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6084,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z6863 u68 68) u99 99),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,(R u116 Z2640 116),(R Z4814 u93 93)⟩,⟨⟨Z446,(R Z6302 u80 80),Z446,Z446⟩,⟨Z1819,(R Z7153 u99 99),Z1819,Z1819⟩,(R u121 Z2953 121),(R Z5303 u117 117)⟩,⟨⟨Z683,Z6492,Z683,Z683⟩,⟨Z2036,(R Z7541 u82 82),Z2036,Z2036⟩,Z3385,(R (R Z5580 u93 93) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R Z6740 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3757,(R (R (R Z5852 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z6142 u99 99),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u1 Z1666 1),Z6892,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4923 u93 93)⟩,⟨⟨Z483,(R Z6348 u80 80),Z483,Z483⟩,⟨Z1899,Z7233,Z1899,Z1899⟩,(R u57 Z3033 57),(R (R Z5395 u60 60) u124 124)⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z6580,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z2073,(R Z7667 u99 99),Z2073,Z2073⟩,Z3446,(R (R Z5645 u60 60) u124 124)⟩,⟨⟨(R u121 Z1271 121),(R (R Z6766 u68 68) u83 83),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2427 u15 15) u43 43),(R (R Z4044 u60 60) u124 124),(R Z5958 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z6002 u68 68) u99 99),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u92 Z1368 92),(R (R Z6803 u68 68) u82 82),(R u92 Z1368 92),(R u92 Z1368 92)⟩,Z2530,(R (R (R Z4416 u60 60) u93 93) u124 124)⟩,⟨⟨(R u71 Z325 71),(R Z6206 u99 99),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1732,(R Z7040 u83 83),Z1732,Z1732⟩,(R Z2848 u23 23),(R (R Z5049 u60 60) u124 124)⟩,⟨⟨Z548,(R Z6404 u83 83),Z548,Z548⟩,⟨Z1956,(R Z7377 u99 99),Z1956,Z1956⟩,(R u126 Z3304 126),(R (R Z5497 u60 60) u124 124)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z6650 u99 99),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z3545,(R (R Z5741 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z6050 u83 83),Z35,Z35⟩,⟨Z1464,(R (R Z6834 u68 68) u88 88),Z1464,Z1464⟩,Z2613,(R (R Z4686 u60 60) u124 124)⟩,⟨⟨(R u1 Z398 1),Z6264,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1761,(R Z7089 u82 82),Z1761,Z1761⟩,(R u116 Z2921 116),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R Z646 u93 93),(R Z6452 u88 88),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u7 Z1993 7),(R Z7467 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3352,(R Z5559 u93 93)⟩,⟨⟨Z1088,(R (R Z6724 u68 68) u99 99),Z1088,Z1088⟩,(R u108 (R u107 Z2273 107) 108),Z3647,(R (R Z5830 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z6104,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6871 u68 68),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u116 Z2695 116),(R (R Z4847 u60 60) u124 124)⟩,⟨⟨Z455,(R Z6316 u80 80),Z455,Z455⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z7164,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,(R u121 Z2958 121),(R (R (R Z5308 u60 60) u117 117) u124 124)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z6504 u88 88),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z2044,(R (R Z7549 u82 82) u99 99),Z2044,Z2044⟩,Z3413,(R (R (R Z5584 u60 60) u93 93) u124 124)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z6747 u68 68),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,(R Z2342 u110 110),Z3823,(R (R Z5860 u60 60) u124 124)⟩⟩,⟨⟨⟨Z289,Z6152,Z289,Z289⟩,⟨(R u1 Z1677 1),Z6898,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u126 Z2812 126),(R (R Z4950 u60 60) u124 124)⟩,⟨⟨Z487,(R (R Z6358 u82 82) u88 88),Z487,Z487⟩,⟨Z1919,Z7257,Z1919,Z1919⟩,(R u121 (R u107 Z3060 107) 121),(R (R (R Z5413 u60 60) u117 117) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6598,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2079,(R (R Z7712 u88 88) u99 99),Z2079,Z2079⟩,Z3472,(R (R Z5650 u60 60) u124 124)⟩,⟨⟨Z1288,(R (R (R Z6779 u68 68) u80 80) u82 82),Z1288,Z1288⟩,(R u107 Z2440 107),(R (R Z4116 u60 60) u124 124),(R Z5966 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6010 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1421 92),(R (R Z6810 u68 68) u83 83),(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R u121 Z2547 121),Z4490⟩,⟨⟨(R u71 Z329 71),Z6214,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1740,Z7048,Z1740,Z1740⟩,(R (R Z2875 u117 117) u127 127),(R (R Z5054 u60 60) u124 124)⟩,⟨⟨(R u108 Z576 108),(R Z6416 u83 83),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1966,(R (R Z7406 u80 80) u82 82),Z1966,Z1966⟩,Z3317,(R (R Z5506 u60 60) u124 124)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z6664,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,(R u108 Z2166 108),Z3550,(R (R (R Z5752 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6068,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6851 u68 68),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2630,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u65 Z418 65),Z6272,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1768,Z7112,Z1768,Z1768⟩,(R u57 Z2941 57),(R Z5246 u127 127)⟩,⟨⟨(R Z651 u93 93),(R Z6466 u99 99),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u71 Z2007 71),(R Z7474 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3359,(R (R (R Z5564 u60 60) u93 93) u124 124)⟩,⟨⟨Z1112,(R Z6730 u68 68),Z1112,Z1112⟩,(R u108 Z2281 108),Z3663,(R (R Z5834 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6118 u83 83),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1614,(R Z6882 u68 68),Z1614,Z1614⟩,(R u116 (R u84 Z2705 84) 116),(R (R Z4881 u60 60) u124 124)⟩,⟨⟨Z462,(R (R Z6324 u80 80) u99 99),Z462,Z462⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z7195 u80 80) u99 99),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2962 121),(R Z5323 u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z6514 u88 88),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2054 u8 8),(R Z7597 u83 83),(R Z2054 u8 8),(R Z2054 u8 8)⟩,Z3424,(R (R Z5606 u60 60) u124 124)⟩,⟨⟨(R u57 Z1242 57),(R (R Z6751 u68 68) u83 83),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2347,Z3868,(R (R Z5865 u117 117) u127 127)⟩⟩,⟨⟨⟨Z293,Z6172,Z293,Z293⟩,⟨(R u65 Z1695 65),Z6912,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2818 126),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z491,(R Z6370 u82 82),Z491,Z491⟩,⟨(R Z1923 u117 117),Z7269,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3200 126),(R (R Z5427 u93 93) u117 117)⟩,⟨⟨(R u1 Z828 1),Z6610,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u57 Z2102 57),(R Z7777 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3493,(R (R Z5670 u60 60) u124 124)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z6785 u68 68) u80 80),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z4226,(R (R Z5974 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6026 u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z6815 u68 68) u83 83),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4542⟩,⟨⟨(R u71 Z333 71),Z6230,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1750,(R (R Z7068 u80 80) u82 82),Z1750,Z1750⟩,Z2888,(R Z5208 u93 93)⟩,⟨⟨Z609,(R (R Z6424 u83 83) u99 99),Z609,Z609⟩,⟨(R Z1976 u110 110),(R (R Z7427 u80 80) u99 99),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3322,(R (R Z5517 u93 93) u117 117)⟩,⟨⟨(R Z1072 u117 117),Z6688,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u108 (R u107 Z2219 107) 108),Z3610,(R (R Z5781 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6076 u99 99),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1560,(R Z6857 u68 68),Z1560,Z1560⟩,(R (R Z2634 u52 52) u179 179),(R (R Z4782 u60 60) u124 124)⟩,⟨⟨(R u65 Z428 65),Z6292,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z7145 u99 99),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5287⟩,⟨⟨Z657,Z6476,Z657,Z657⟩,⟨(R u71 Z2019 71),(R Z7531 u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3376,(R (R (R Z5575 u60 60) u93 93) u124 124)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z6734 u68 68) u82 82),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2306,Z3694,(R (R Z5841 u60 60) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z6128 u88 88),Z247,Z247⟩,⟨(R u92 Z1639 92),(R Z6887 u82 82),(R u92 Z1639 92),(R u92 Z1639 92)⟩,Z2732,(R (R (R Z4899 u60 60) u117 117) u124 124)⟩,⟨⟨Z472,(R Z6332 u80 80),Z472,Z472⟩,⟨Z1888,(R Z7210 u82 82),Z1888,Z1888⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5350 u60 60) u124 124)⟩,⟨⟨Z771,Z6570,Z771,Z771⟩,⟨Z2068,(R Z7607 u83 83),Z2068,Z2068⟩,Z3430,(R (R Z5636 u60 60) u124 124)⟩,⟨⟨(R u57 Z1253 57),(R Z6759 u68 68),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2409,Z4018,(R (R (R (R Z5871 u60 60) u117 117) u124 124) u127 127)⟩⟩,⟨⟨⟨Z297,(R Z6182 u83 83),Z297,Z297⟩,⟨Z1714,(R Z6941 u80 80),Z1714,Z1714⟩,Z2827,(R (R Z5010 u60 60) u124 124)⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z6378 u82 82),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1931,(R Z7277 u99 99),Z1931,Z1931⟩,Z3228,(R Z5439 u117 117)⟩,⟨⟨Z869,Z6626,Z869,Z869⟩,(R u121 (R u107 Z2121 107) 121),Z3501,(R Z5698 u117 117)⟩,⟨⟨Z1352,(R (R Z6790 u68 68) u80 80),Z1352,Z1352⟩,(R u108 Z2486 108),(R (R Z4248 u60 60) u124 124),(R Z5982 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5996 u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z6799 u68 68) u82 82) u99 99),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u57 Z2512 57),(R (R Z4364 u60 60) u124 124)⟩,⟨⟨(R u71 Z321 71),Z6200,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1724,(R Z7016 u99 99),Z1724,Z1724⟩,Z2837,(R (R Z5045 u60 60) u124 124)⟩,⟨⟨Z540,(R Z6392 u82 82),Z540,Z540⟩,⟨Z1951,(R (R Z7346 u88 88) u99 99),Z1951,Z1951⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5486 u60 60) u124 124)⟩,⟨⟨Z932,(R Z6636 u99 99),Z932,Z932⟩,Z2136,Z3519,(R (R Z5715 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6044 u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1458,(R Z6826 u68 68),Z1458,Z1458⟩,(R u116 Z2589 116),Z4654⟩,⟨⟨(R u1 Z392 1),Z6248,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1758,(R Z7077 u80 80),Z1758,Z1758⟩,(R u116 Z2909 116),(R Z5230 u93 93)⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z6440 u83 83),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u7 Z1987 7),(R Z7462 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3327,(R (R (R Z5540 u60 60) u93 93) u124 124)⟩,⟨⟨Z1077,(R (R Z6716 u68 68) u80 80),Z1077,Z1077⟩,(R u108 (R u107 Z2269 107) 108),Z3642,(R (R Z5826 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6092,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1600 u93 93),(R (R Z6864 u68 68) u99 99),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 Z2644 116),(R (R (R Z4824 u60 60) u93 93) u124 124)⟩,⟨⟨Z450,(R Z6304 u80 80),Z450,Z450⟩,⟨Z1822,(R Z7155 u99 99),Z1822,Z1822⟩,(R u121 Z2954 121),Z5304⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z6498 u88 88),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z2038,(R Z7543 u82 82),Z2038,Z2038⟩,Z3386,(R (R Z5581 u93 93) u117 117)⟩,⟨⟨(R (R Z1177 u83 83) u88 88),(R (R Z6741 u68 68) u99 99),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3765,(R Z5853 u117 117)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R Z6144 u99 99),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u1 Z1668 1),(R Z6894 u99 99),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4925⟩,⟨⟨Z484,(R (R Z6350 u82 82) u83 83),Z484,Z484⟩,⟨Z1902,(R Z7240 u88 88),Z1902,Z1902⟩,(R (R Z3043 u43 43) u60 60),(R (R Z5401 u60 60) u124 124)⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z6582,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z2076,(R Z7668 u99 99),Z2076,Z2076⟩,Z3469,(R Z5647 u117 117)⟩,⟨⟨(R u121 Z1276 121),(R Z6771 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2428 107),(R Z4046 u127 127),(R Z5960 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6004 u68 68) u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1370 92),(R (R Z6805 u68 68) u82 82),(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R u121 Z2535 121),Z4426⟩,⟨⟨(R u71 Z326 71),(R Z6208 u99 99),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1734,(R Z7042 u88 88),Z1734,Z1734⟩,(R (R Z2872 u117 117) u127 127),(R Z5050 u127 127)⟩,⟨⟨Z551,(R (R Z6406 u83 83) u88 88),Z551,Z551⟩,⟨Z1957,(R Z7378 u99 99),Z1957,Z1957⟩,(R u126 Z3305 126),(R (R Z5501 u60 60) u124 124)⟩,⟨⟨Z1023,(R Z6652 u99 99),Z1023,Z1023⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3546,(R (R Z5745 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6052 u83 83),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z6836 u68 68) u88 88),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2625,Z4698⟩,⟨⟨(R u1 Z401 1),(R Z6266 u99 99),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1762,(R Z7090 u82 82),Z1762,Z1762⟩,(R Z2928 u88 88),Z5239⟩,⟨⟨Z647,Z6458,Z647,Z647⟩,⟨(R u7 Z1995 7),(R (R Z7468 u80 80) u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3353,(R Z5561 u93 93)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6725 u68 68),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u108 (R u107 Z2275 107) 108),Z3649,(R Z5831 u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z6108,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R Z1604 u127 127),(R Z6873 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4848 u127 127)⟩,⟨⟨Z456,(R Z6318 u80 80),Z456,Z456⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z7166,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,(R u121 Z2959 121),(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z6506 u88 88) u99 99),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2047,(R Z7558 u82 82),Z2047,Z2047⟩,Z3415,(R (R Z5585 u93 93) u127 127)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z6748 u68 68),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,(R Z2344 u110 110),Z3850,(R (R (R Z5862 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨Z290,Z6158,Z290,Z290⟩,⟨(R u1 Z1678 1),Z6900,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u126 Z2813 126),(R (R Z4964 u60 60) u124 124)⟩,⟨⟨Z488,(R (R Z6360 u82 82) u88 88),Z488,Z488⟩,⟨(R Z1920 u117 117),Z7260,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5415 u60 60) u124 124)⟩,⟨⟨(R u1 Z817 1),Z6600,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2081,(R (R Z7713 u88 88) u99 99),Z2081,Z2081⟩,Z3488,(R Z5651 u127 127)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z6780 u68 68) u80 80) u83 83),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2451 u127 127),(R Z4200 u93 93),(R Z5968 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6012 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R (R Z6811 u68 68) u83 83) u99 99),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u121 Z2548 121),(R (R Z4506 u60 60) u124 124)⟩,⟨⟨(R u71 Z330 71),Z6216,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1743,(R Z7054 u82 82),Z1743,Z1743⟩,(R Z2876 u127 127),(R Z5055 u127 127)⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z6418 u83 83),(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨(R Z1971 u110 110),(R (R Z7415 u80 80) u83 83),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3318,(R (R (R Z5508 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z6670,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,(R u108 Z2177 108),Z3551,(R (R Z5766 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6070,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1553,(R Z6853 u68 68),Z1553,Z1553⟩,Z2631,(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u65 Z421 65),Z6274,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1771,(R Z7122 u88 88),Z1771,Z1771⟩,(R u57 Z2945 57),(R (R Z5256 u60 60) u124 124)⟩,⟨⟨Z652,(R Z6468 u99 99),Z652,Z652⟩,⟨(R u71 Z2012 71),(R Z7480 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3372,(R (R Z5565 u93 93) u127 127)⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z6731 u68 68),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,(R u108 Z2286 108),Z3665,(R (R Z5835 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6120 u83 83),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6884,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u116 (R u84 Z2708 84) 116),(R (R Z4887 u60 60) u124 124)⟩,⟨⟨Z465,(R Z6326 u80 80),Z465,Z465⟩,⟨Z1871,(R Z7197 u80 80),Z1871,Z1871⟩,(R u121 Z2963 121),(R (R Z5325 u60 60) u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z6516 u88 88),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2055 u8 8),(R Z7600 u83 83),(R Z2055 u8 8),(R Z2055 u8 8)⟩,Z3425,(R (R Z5615 u60 60) u124 124)⟩,⟨⟨(R u57 Z1244 57),(R (R Z6753 u68 68) u88 88),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2401,Z3982,(R (R Z5866 u60 60) u124 124)⟩⟩,⟨⟨⟨Z294,(R Z6176 u80 80),Z294,Z294⟩,⟨(R u65 Z1704 65),(R Z6925 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2821 u117 117),Z4979⟩,⟨⟨Z492,(R Z6372 u82 82),Z492,Z492⟩,⟨Z1924,Z7271,Z1924,Z1924⟩,(R u126 Z3201 126),(R Z5428 u93 93)⟩,⟨⟨(R u1 Z830 1),Z6612,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7782,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3495,(R (R Z5685 u60 60) u124 124)⟩,⟨⟨(R u92 Z1317 92),(R (R (R Z6786 u68 68) u80 80) u99 99),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z4230,(R (R Z5976 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6028 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z6817 u68 68) u83 83),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z4546 u60 60) u124 124)⟩,⟨⟨(R u71 Z364 71),Z6232,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1751,(R (R Z7069 u80 80) u83 83),Z1751,Z1751⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z5220 u60 60) u124 124)⟩,⟨⟨Z618,(R Z6428 u83 83),Z618,Z618⟩,⟨Z1977,(R (R (R Z7437 u80 80) u88 88) u99 99),Z1977,Z1977⟩,Z3323,(R (R (R Z5519 u60 60) u93 93) u124 124)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6708,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u108 (R u107 Z2221 107) 108),Z3613,(R (R (R Z5784 u60 60) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6078,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1566,(R Z6858 u68 68),Z1566,Z1566⟩,(R (R Z2635 u52 52) u179 179),(R (R Z4797 u60 60) u124 124)⟩,⟨⟨(R u65 Z430 65),(R (R Z6294 u80 80) u82 82),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1790 u3 3) u43 43),Z7147,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u121 Z2949 121),(R (R Z5290 u60 60) u124 124)⟩,⟨⟨Z663,Z6482,Z663,Z663⟩,⟨(R u71 Z2023 71),(R Z7534 u82 82),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3378,(R (R Z5577 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z6735 u68 68) u83 83),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,Z2308,Z3696,(R (R Z5845 u60 60) u124 124)⟩⟩,⟨⟨⟨Z267,Z6134,Z267,Z267⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R Z6888 u83 83),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,Z2735,(R (R Z4901 u60 60) u124 124)⟩,⟨⟨Z473,(R Z6338 u80 80),Z473,Z473⟩,⟨(R Z1893 u5 5),(R Z7219 u83 83),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z5361 u60 60) u124 124)⟩,⟨⟨Z774,Z6572,Z774,Z774⟩,⟨Z2070,(R (R Z7613 u83 83) u99 99),Z2070,Z2070⟩,Z3441,(R (R Z5641 u60 60) u124 124)⟩,⟨⟨(R u57 Z1254 57),(R Z6761 u68 68),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2415,Z4022,(R (R (R Z5872 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨Z298,(R Z6184 u83 83),Z298,Z298⟩,⟨Z1717,(R (R Z6952 u82 82) u99 99),Z1717,Z1717⟩,Z2828,(R (R Z5019 u60 60) u124 124)⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R Z6380 u82 82),(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨Z1937,Z7278,Z1937,Z1937⟩,Z3229,(R (R Z5441 u60 60) u124 124)⟩,⟨⟨Z882,Z6628,Z882,Z882⟩,(R u121 (R u107 Z2123 107) 121),Z3503,(R (R Z5700 u60 60) u124 124)⟩,⟨⟨Z1358,(R (R Z6792 u68 68) u80 80),Z1358,Z1358⟩,(R u108 Z2497 108),(R (R Z4306 u60 60) u124 124),(R Z5984 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23051 ok23051)
