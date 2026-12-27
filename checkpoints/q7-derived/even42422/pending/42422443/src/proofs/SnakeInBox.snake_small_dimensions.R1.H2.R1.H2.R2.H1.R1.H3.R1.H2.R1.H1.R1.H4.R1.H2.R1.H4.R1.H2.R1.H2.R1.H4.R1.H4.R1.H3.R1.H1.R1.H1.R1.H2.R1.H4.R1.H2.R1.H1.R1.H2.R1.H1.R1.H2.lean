import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s26319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 15906349197) (lf 1035945571368353878) (lf 15906349197) (lf 15906349197)) (node (lf 14430134419) (lf 98415686582284) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 129757136912476) (lf 2039929) (lf 2039929))) (node (node (lf 110512261243017) (lf 1035935126880305176) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098981675319574692) (lf 756691608480841758) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332555767837) (lf 999920075568562268) (lf 53332555767837) (lf 53332555767837)) (lf 141304358985919)) (node (node (lf 120407194837147) (lf 864783496760524840) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399665309) (lf 1135032460087623780) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307497681061) (lf 8117414146134136815628) (lf 130307497681061) (lf 130307497681061)) (lf 3195149)) (node (node (lf 1297089473536032792) (lf 1008913531397734458) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 98531217821735768226848834) (lf 8486403086197690269736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 69826438324271) (lf 130852219371546) (lf 69826438324271) (lf 69826438324271)) (lf 3227975))) (node (node (node (lf 1335431) (lf 107213659177000) (lf 1335431) (lf 1335431)) (node (lf 104465417232550) (lf 1117015865977405536) (lf 104465417232550) (lf 104465417232550)) (node (lf 14967038151) (lf 974862) (lf 14967038151) (lf 14967038151)) (node (lf 16980598971) (lf 9445732885811436437596) (lf 16980598971) (lf 16980598971))) (node (node (lf 13758603405) (lf 878304192388087836) (lf 13758603405) (lf 13758603405)) (node (lf 2023575) (lf 1008898685172187176) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 6936714436824497684488) (lf 1826911) (lf 1826911)) (lf 70926889590881)) (node (node (lf 51131384569883) (lf 1116985075893731368) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564735) (lf 6862900449926877265948) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846502) (lf 8707854071681992327180) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277083)) (node (node (lf 12148056227) (lf 1026926277485690944) (lf 12148056227) (lf 12148056227)) (node (lf 13490503816) (lf 9371846805035894243374) (lf 13490503816) (lf 13490503816)) (node (lf 141303419363565) (lf 130852890460196) (lf 141303419363565) (lf 141303419363565)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 125353990381668) (lf 11074084997) (lf 11074084997)) (node (lf 97318524493969) (lf 131956831969382) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101239449) (lf 990890335318802468) (lf 15101239449) (lf 15101239449)) (lf 68726792364093)) (node (node (lf 945853788618670227) (lf 1134992877333479452) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953526441) (lf 837768496401563700) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 1062924286098538504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358772929)) (node (node (lf 990895282651873420) (lf 1135014320159031342) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325179) (lf 7084360458003596869660) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 12616957966) (lf 1925227) (lf 1925227)) (lf 3195179)) (node (node (lf 8486285992611741450374) (lf 1008916277022687304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 1080989268317077576) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 129754184122416) (lf 1859763) (lf 1859763)) (lf 3342687))) (node (node (node (lf 9740061028098481635332) (lf 878297595049787416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 1144050657881211000) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 1466448) (lf 6241869851) (lf 6241869851)) (lf 139104664395965)) (node (node (lf 7895918115861830975622) (lf 1008893187278503966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 1135012668878323776) (lf 1548349) (lf 1548349)) (node (lf 141302345490653) (lf 8117261023746805940236) (lf 141302345490653) (lf 141302345490653)) (lf 9482761497348356702400)) (node (node (lf 122058542669978) (lf 1035935128759353396) (lf 122058542669978) (lf 122058542669978)) (node (lf 141300197744817) (lf 9150620974244193681436) (lf 141300197744817) (lf 141300197744817)) (node (lf 1639378441399517284) (lf 738675006653104154) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522869)) (node (node (lf 828759099802157192) (lf 1008922877850550356) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5302181903) (lf 1144052859924365436) (lf 5302181903) (lf 5302181903)) (node (lf 16712114357) (lf 122058407919676) (lf 16712114357) (lf 16712114357)) (lf 3359091)))) (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (node (lf 129754989985932) (lf 1117010364661170262) (lf 129754989985932) (lf 129754989985932)) (node (lf 7852499029) (lf 999876089398845452) (lf 7852499029) (lf 7852499029)) (node (lf 16712114361) (lf 140752387571806) (lf 16712114361) (lf 16712114361))) (node (node (lf 7379454317793297612932) (lf 1116999920173121560) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564857) (lf 864777999537930270) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 6051162634893771505672) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140203773386943)) (node (node (lf 8043618171440365453450) (lf 954855489308098600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 139654084034686) (lf 139100906021021) (lf 139100906021021)) (node (lf 134155788370084) (lf 122055186694156) (lf 134155788370084) (lf 134155788370084)) (lf 3326221)) (node (node (lf 11208532131) (lf 1116994971498381370) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093634) (lf 1080987067146305576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13503584176538449985582) (lf 999883785980477466) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3260747))) (node (node (node (lf 1597579) (lf 98965711314996) (lf 1597579) (lf 1597579)) (node (lf 1071961176731410598) (lf 1144037463741677664) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101255893) (lf 130853897093134) (lf 15101255893) (lf 15101255893)) (lf 16846119099)) (node (node (lf 1216014783430770703) (lf 900827138327379996) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639465) (lf 1134999474738790440) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 96766150443016) (lf 69825498701855) (lf 69825498701855)) (lf 14167680482238421467232)) (node (node (lf 4093878285) (lf 1144006673658003496) (lf 4093878285) (lf 4093878285)) (node (lf 4228341807) (lf 7084306414808068325404) (lf 4228341807) (lf 4228341807)) (node (lf 8121016421) (lf 10334978062) (lf 8121016421) (lf 8121016421)) (lf 3211553)) (node (node (lf 12148056197) (lf 131954281373760) (lf 12148056197) (lf 12148056197)) (node (lf 876635) (lf 1080973874214535226) (lf 876635) (lf 876635)) (node (lf 132507124990128) (lf 999889283538616356) (lf 132507124990128) (lf 132507124990128)) (lf 3391835))) (node (node (node (lf 4764803079) (lf 16107307147) (lf 4764803079) (lf 4764803079)) (node (lf 132503030849681) (lf 1135033563021803622) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950537) (lf 135801497845808) (lf 16711950537) (lf 16711950537)) (lf 141304224768237)) (node (node (lf 5704687645) (lf 756691608145297438) (lf 5704687645) (lf 5704687645)) (node (lf 16711622825) (lf 1135006071808557108) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 693631310173945868) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224686305)) (node (node (lf 2080595991) (lf 878307492533633076) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751483038) (lf 9298023790048298139676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 893035) (lf 13288128526) (lf 893035) (lf 893035)) (lf 3326251)) (node (node (lf 2751766537) (lf 1035937878545055816) (lf 2751766537) (lf 2751766537)) (node (lf 8634058124478226382986) (lf 9150620998433449492552) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8121131109) (lf 8117459201921619902512) (lf 8121131109) (lf 8121131109)) (lf 3309929))) (node (node (node (lf 9740205152083657170948) (lf 864774700667502616) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1532083) (lf 864774701003046936) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961242) (lf 14765416540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345000124)) (node (node (lf 466969) (lf 131951999672350) (lf 466969) (lf 466969)) (node (lf 33539064504349) (lf 1035937875122503752) (lf 33539064504349) (lf 33539064504349)) (node (lf 6913040483) (lf 90169349013516) (lf 6913040483) (lf 6913040483)) (lf 3293443)) (node (node (lf 4362330141) (lf 1116999922052169780) (lf 4362330141) (lf 4362330141)) (node (lf 869299194305118384) (lf 1080969474288910366) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 200119438647396) (lf 8191147086930162090010) (lf 200119438647396) (lf 200119438647396)) (lf 3506487)) (node (node (lf 163834346553390) (lf 1035944475614822484) (lf 163834346553390) (lf 163834346553390)) (node (lf 14966972615) (lf 846775145363636232) (lf 14966972615) (lf 14966972615)) (node (lf 16443547861) (lf 13288210502) (lf 16443547861) (lf 16443547861)) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 3309953) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 1144031966183538774) (lf 3288719399) (lf 3288719399)) (node (lf 134155184283858) (lf 90163376324622) (lf 134155184283858) (lf 134155184283858)) (node (lf 8523849851) (lf 1062958370958999622) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269899) (lf 1143997877564981272) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 131951999713310) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 630578719991365640) (lf 139103322218653) (lf 139103322218653)) (lf 9445881518900173848766)) (node (node (lf 1946378253) (lf 1008898684836642856) (lf 1946378253) (lf 1946378253)) (node (lf 12953559197) (lf 7084252369413516525592) (lf 12953559197) (lf 12953559197)) (node (lf 7449927779) (lf 891789697402585100) (lf 7449927779) (lf 7449927779)) (lf 3260687)) (node (node (lf 55528894308389) (lf 900825487919087680) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 1080990365681238056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735727) (lf 8191147092427720228900) (lf 140203907735727) (lf 140203907735727)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 105562781081664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 167129056133160) (lf 131956697751652) (lf 167129056133160) (lf 167129056133160)) (node (lf 15101255881) (lf 12013748250) (lf 15101255881) (lf 15101255881)) (lf 68727732019293)) (node (node (lf 9731932296) (lf 1008892087766876188) (lf 9731932296) (lf 9731932296)) (node (lf 8120705081) (lf 900815592649981998) (lf 8120705081) (lf 8120705081)) (node (lf 105784551419033653416149022) (lf 9127460872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002353)) (node (node (lf 6241361933) (lf 900827139535339566) (lf 6241361933) (lf 6241361933)) (node (lf 8523341871) (lf 8486258964412544385052) (lf 8523341871) (lf 8523341871)) (node (lf 8121016361) (lf 792723697592205326) (lf 8121016361) (lf 8121016361)) (lf 3178789)) (node (node (lf 6912548903) (lf 1135012668542779456) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 9150611986836148224064) (lf 1794253) (lf 1794253)) (node (lf 2056437) (lf 8191345250811324891172) (lf 2056437) (lf 2056437)) (lf 3244381))) (node (node (node (lf 4764917767) (lf 138548129915004) (lf 4764917767) (lf 4764917767)) (node (lf 12953460881) (lf 136355549569144) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867253227720) (lf 16577429564) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105067049149)) (node (node (lf 5838675991) (lf 837756401438113822) (lf 5838675991) (lf 5838675991)) (node (lf 8254873627) (lf 1135009370343440442) (lf 8254873627) (lf 8254873627)) (node (lf 70925010329681) (lf 891789696731037708) (lf 70925010329681) (lf 70925010329681)) (lf 141303956250817)) (node (node (lf 2080563215) (lf 954870335466537012) (lf 2080563215) (lf 2080563215)) (node (lf 4362575921) (lf 9150485866255372320796) (lf 4362575921) (lf 4362575921)) (node (lf 16040960235) (lf 15838576654) (lf 16040960235) (lf 16040960235)) (lf 3260721)) (node (node (lf 97318121824393) (lf 1117002671837872200) (lf 97318121824393) (lf 97318121824393)) (node (lf 129757137707148) (lf 9372081006510169096264) (lf 129757137707148) (lf 129757137707148)) (node (lf 8389566549) (lf 1062946276331094064) (lf 8389566549) (lf 8389566549)) (lf 3309933))) (node (node (node (lf 110511187370119) (lf 954846693215076376) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094107701) (lf 864776900026302492) (lf 4094107701) (lf 4094107701)) (node (lf 14832853147) (lf 16577822828) (lf 14832853147) (lf 14832853147)) (lf 2089087)) (node (node (lf 1269787) (lf 1134993976845107230) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 1144024266179592264) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 9445471633052583362572) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 6510092319) (lf 1144021519816441908) (lf 6510092319) (lf 6510092319)) (node (lf 1153027620231119024) (lf 1080989265498505246) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16175177957) (lf 103364428267546) (lf 16175177957) (lf 16175177957)) (lf 3195197)) (node (node (lf 11879620749) (lf 1117009268907638868) (lf 11879620749) (lf 11879620749)) (node (lf 1513262256791076936) (lf 999897532694511624) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 991351) (lf 130855172161606) (lf 991351) (lf 991351)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 107212853870620) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 1035951072684589152) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104422856248672278) (lf 96765009592334) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833403) (lf 1153042459476590672) (lf 8523833403) (lf 8523833403))) (node (node (lf 17985404941) (lf 756690508633669660) (lf 17985404941) (lf 17985404941)) (node (lf 1564823) (lf 810740301567524904) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 6936669400828223897608) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841345)) (node (node (lf 4093878299) (lf 1035920282600914984) (lf 4093878299) (lf 4093878299)) (node (lf 16980091061) (lf 9371846792941266337816) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 999876089399083020) (lf 6912794663) (lf 6912794663)) (lf 3227925)) (node (node (lf 10773348927598900822020) (lf 963875882702389312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899528713) (lf 7084360467899201519662) (lf 4899528713) (lf 4899528713)) (node (lf 8855513644349823500462) (lf 11006509092) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342673))) (node (node (node (lf 106501) (lf 116561319952468) (lf 106501) (lf 106501)) (node (lf 11879702697) (lf 1135032463510175844) (lf 11879702697) (lf 11879702697)) (node (lf 14430052505) (lf 846775147242684452) (lf 14430052505) (lf 14430052505)) (lf 70926889492541)) (node (node (lf 96766755176584) (lf 131951865454620) (lf 96766755176584) (lf 96766755176584)) (node (lf 12953526453) (lf 131953073455150) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 130851011411976) (lf 140202833862871) (lf 140202833862871)) (lf 141304358969569)) (node (node (lf 121508719730829) (lf 1035935128356700206) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575583) (lf 7084333436405832597532) (lf 12953575583) (lf 12953575583)) (node (lf 6778593321) (lf 11811553294) (lf 6778593321) (lf 6778593321)) (lf 3326245)) (node (node (lf 15503532199) (lf 954873081494143048) (lf 15503532199) (lf 15503532199)) (node (lf 1794255) (lf 9371900862525073948744) (lf 1794255) (lf 1794255)) (node (lf 2023603) (lf 108863462883376) (lf 2023603) (lf 2023603)) (lf 3162463))) (node (node (node (lf 13355901063) (lf 702645114081869848) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607913) (lf 139654084452478) (lf 132504104607913) (lf 132504104607913)) (node (lf 1794139) (lf 13289021510) (lf 1794139) (lf 1794139)) (lf 141304224653533)) (node (node (lf 10268893319) (lf 954849991749959710) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065261234) (lf 1026926277821235264) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510321745) (lf 6493947545257412608012) (lf 6510321745) (lf 6510321745)) (lf 9482770506747171700928)) (node (node (lf 52228882915343) (lf 1008913530995081268) (lf 52228882915343) (lf 52228882915343)) (node (lf 8657575993) (lf 9150593952646429409308) (lf 8657575993) (lf 8657575993)) (node (lf 16846282987) (lf 122052099571726) (lf 16846282987) (lf 16846282987)) (lf 3391797)) (node (node (lf 6789194545579406164104) (lf 1144024269602144328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449747535) (lf 1117024664285020260) (lf 7449747535) (lf 7449747535)) (node (lf 7852433461) (lf 8781641067768174051376) (lf 7852433461) (lf 7852433461)) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 1008913529116033048) (lf 92919001325701) (lf 92919001325701)) (node (lf 846777897163571364) (lf 131951865495580) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569883) (lf 108863664291910) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634616894)) (node (node (lf 10404369013426501156891) (lf 878297596123529256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 1144031962760986710) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162520101) (lf 8191147079233580695564) (lf 59930162520101) (lf 59930162520101)) (lf 3227913)) (node (node (lf 6510092313) (lf 900827140340645946) (lf 6510092313) (lf 6510092313)) (node (lf 1728707) (lf 1080966176425066536) (lf 1728707) (lf 1728707)) (node (lf 15906676941) (lf 10335420442) (lf 15906676941) (lf 15906676941)) (lf 3440961)) (node (node (lf 15906250893) (lf 1144030866671910996) (lf 15906250893) (lf 15906250893)) (node (lf 5839167571) (lf 1112473779751305228) (lf 5839167571) (lf 5839167571)) (node (lf 2040055) (lf 15838576720) (lf 2040055) (lf 2040055)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 103365905514636) (lf 1035945575126450262) (lf 103365905514636) (lf 103365905514636)) (node (lf 8043744303020015894674) (lf 135799081926668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8658034745) (lf 130856648556636) (lf 8658034745) (lf 8658034745))) (node (node (lf 6198790635083801870468) (lf 131951597019160) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 516119) (lf 783713206245113886) (lf 516119) (lf 516119)) (node (lf 68725987057693) (lf 1153042462899437660) (lf 68725987057693) (lf 68725987057693)) (lf 141304358887647)) (node (node (lf 6862900449933387776138) (lf 878307491728326696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021045) (lf 131956831551590) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079461) (lf 108861046964236) (lf 134706081079461) (lf 134706081079461)) (lf 3244301)) (node (node (lf 1335331) (lf 1035930178205564986) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1080973873006575656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291503) (lf 140747824168986) (lf 69826438291503) (lf 69826438291503)) (lf 3457353))) (node (node (node (lf 1597575) (lf 95667176431662) (lf 1597575) (lf 1597575)) (node (lf 1071961176731410598) (lf 1135030260728823904) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038103) (lf 108863664209934) (lf 14967038103) (lf 14967038103)) (lf 17114816747)) (node (node (lf 7526974222789667537028) (lf 864776899690758172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361316282518) (lf 1026913083681701928) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701915) (lf 90169080578056) (lf 69825498701915) (lf 69825498701915)) (lf 70926889590849)) (node (node (lf 237581) (lf 1116999921246863400) (lf 237581) (lf 237581)) (node (lf 4362592315) (lf 7379409283991684235292) (lf 4362592315) (lf 4362592315)) (node (lf 1108012517094375590) (lf 9445723834631716569100) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293467)) (node (node (lf 12148088997) (lf 1026927930309902400) (lf 12148088997) (lf 12148088997)) (node (lf 745551) (lf 1080987067548958766) (lf 745551) (lf 745551)) (node (lf 132507192107185) (lf 140748495257636) (lf 132507192107185) (lf 132507192107185)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 125357412974692) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849705) (lf 1117019160754192486) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711852233) (lf 999897534573559844) (lf 16711852233) (lf 16711852233)) (lf 114852675792889672658419804)) (node (node (lf 3557007385) (lf 1135014318951071772) (lf 3557007385) (lf 3557007385)) (node (lf 12953526425) (lf 864790094165835828) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 8191345235418162102280) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224751857)) (node (node (lf 990895282651873420) (lf 1144021519413788718) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 7084387479601361141788) (lf 12819226783) (lf 12819226783)) (node (lf 7449976939) (lf 891816085010481166) (lf 7449976939) (lf 7449976939)) (lf 3244331)) (node (node (lf 1384489) (lf 1008916280780783688) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 9150611991234194735176) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 130853695766576) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 810731505138958360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 434227) (lf 1144052853146370172) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 974928) (lf 6376087579) (lf 6376087579)) (lf 139104127525053)) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 1144019868133081152) (lf 35738222026805) (lf 35738222026805)) (node (lf 17248821471) (lf 9445426597056309575692) (lf 17248821471) (lf 17248821471)) (lf 3162371)) (node (node (lf 122058542669974) (lf 131953476067380) (lf 122058542669974) (lf 122058542669974)) (node (lf 141300197728441) (lf 9372062967922403770396) (lf 141300197728441) (lf 141300197728441)) (node (lf 200118431989860) (lf 96767358402586) (lf 200118431989860) (lf 200118431989860)) (lf 3359031)) (node (node (lf 7181131823) (lf 1026937272601968724) (lf 7181131823) (lf 7181131823)) (node (lf 7449862223) (lf 98415417606152) (lf 7449862223) (lf 7449862223)) (node (lf 16980549861) (lf 129754989428796) (lf 16980549861) (lf 16980549861)) (lf 3391859)))) (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 129754989887628) (lf 1135024763170685014) (lf 129754989887628) (lf 129754989887628)) (node (lf 1531287651155091538) (lf 999897532962947084) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 17249018041) (lf 130857722298476) (lf 17249018041) (lf 17249018041))) (node (node (lf 7379454317793767399558) (lf 1134990678310223896) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1515687) (lf 963857191340261406) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 6493884492663606050824) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099734106334)) (node (node (lf 8043618172539877081226) (lf 954870334661230632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559221) (lf 1135043455203901560) (lf 12953559221) (lf 12953559221)) (node (lf 1099008066820260004) (lf 129751768203276) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162383)) (node (node (lf 15235063971) (lf 1116999922454822970) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 8486529186987256873000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110621361574202983892762670) (lf 1071941381092147226) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3293515))) (node (node (node (lf 1335443) (lf 107214464483380) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 1035953271707844708) (lf 1450033) (lf 1450033)) (node (lf 14430150857) (lf 140749501890574) (lf 14430150857) (lf 14430150857)) (lf 9372081034554964132026)) (node (node (lf 9961593105864873598982) (lf 954848892238331932) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8120639541) (lf 810743600102408238) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451359) (lf 792708306576998408) (lf 69825364451359) (lf 69825364451359)) (lf 14167680482238421270592)) (node (node (lf 6241361933) (lf 1144021519011135528) (lf 6241361933) (lf 6241361933)) (node (lf 4228341791) (lf 7379454319987958022172) (lf 4228341791) (lf 4228341791)) (node (lf 6913040457) (lf 891797393312530446) (lf 6913040457) (lf 6913040457)) (lf 3277089)) (node (node (lf 15369412773) (lf 131954483134528) (lf 15369412773) (lf 15369412773)) (node (lf 1486246157188972610) (lf 1080973874617188416) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140753663541424) (lf 1062939679261327396) (lf 140753663541424) (lf 140753663541424)) (lf 3490139))) (node (node (node (lf 1543626759) (lf 16107724944) (lf 1543626759) (lf 1543626759)) (node (lf 12953460905) (lf 1144040758518464614) (lf 12953460905) (lf 12953460905)) (node (lf 15101141145) (lf 999895880608145456) (lf 15101141145) (lf 15101141145)) (lf 141304224768221)) (node (node (lf 10182836931263069306884) (lf 878297595452440606) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 16711622809) (lf 864793392700719162) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 738667307118739468) (lf 1843297) (lf 1843297)) (lf 141304224686273)) (node (node (lf 2080595983) (lf 900818890849321012) (lf 2080595983) (lf 2080595983)) (node (lf 1581121) (lf 8412616103305648078876) (lf 1581121) (lf 1581121)) (node (lf 909419) (lf 655374) (lf 909419) (lf 909419)) (lf 3440943)) (node (node (lf 3288670217) (lf 131954818244680) (lf 3288670217) (lf 3288670217)) (node (lf 15906611405) (lf 9371981927318366765128) (lf 15906611405) (lf 15906611405)) (node (lf 8121131093) (lf 8191246178216592326704) (lf 8121131093) (lf 8121131093)) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 878307490654584856) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466531) (lf 711654512695427100) (lf 1466531) (lf 1466531)) (node (lf 14967087323) (lf 14899634270) (lf 14967087323) (lf 14967087323)) (lf 9445872513899808129212)) (node (node (lf 10268893321) (lf 131954482855966) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 131954818285640) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778806307) (lf 7305649320498383061004) (lf 6778806307) (lf 6778806307)) (lf 3318163)) (node (node (lf 6509813789) (lf 1135006071473012788) (lf 6509813789) (lf 6509813789)) (node (lf 9445602264933595545776) (lf 1080973872335487006) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175177963) (lf 8707655920994969059354) (lf 16175177963) (lf 16175177963)) (lf 3522871)) (node (node (lf 163834346553378) (lf 131955623551060) (lf 163834346553378) (lf 163834346553378)) (node (lf 16040714439) (lf 12013600776) (lf 16040714439) (lf 16040714439)) (node (lf 16443547829) (lf 120959567364166) (lf 16443547829) (lf 16443547829)) (lf 3539315)))) (node (node (node (node (lf 9518817198302440767492) (lf 83572548526104) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4228259887) (lf 1026943869671735392) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 98417296834574) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1153030364848586822) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 711654512359882780) (lf 1155085) (lf 1155085)) (node (lf 1466535) (lf 1134993977180651550) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 846751500762988552) (lf 139103053717661) (lf 139103053717661)) (lf 2105473)) (node (node (lf 4093878299) (lf 1008913530189774888) (lf 4093878299) (lf 4093878299)) (node (lf 16980123837) (lf 1080950782188306456) (lf 16980123837) (lf 16980123837)) (node (lf 6913024071) (lf 8191246158425383026700) (lf 6913024071) (lf 6913024071)) (lf 3293455)) (node (node (lf 10773132748219717271556) (lf 900827140743299136) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646665) (lf 9150620980841263448104) (lf 1646665) (lf 1646665)) (node (lf 140203773485287) (lf 103365099356196) (lf 140203773485287) (lf 140203773485287)) (lf 3244369))) (node (node (node (lf 872488965) (lf 107215269789760) (lf 872488965) (lf 872488965)) (node (lf 167130062790702) (lf 1117018061242564708) (lf 167130062790702) (lf 167130062790702)) (node (lf 16711950551) (lf 891811142845382682) (lf 16711950551) (lf 16711950551)) (lf 68727731888189)) (node (node (lf 96766755176584) (lf 1008913529384468508) (lf 96766755176584) (lf 96766755176584)) (node (lf 3825541145) (lf 1008901983707070510) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664121374) (lf 120955406614536) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002337)) (node (node (lf 103914386186381) (lf 954870335063883822) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341855) (lf 1080956280014962716) (lf 8523341855) (lf 8523341855)) (node (lf 6912811049) (lf 11006148622) (lf 6912811049) (lf 6912811049)) (lf 3195173)) (node (node (lf 3154436131) (lf 1135014321366990912) (lf 3154436131) (lf 3154436131)) (node (lf 1925325) (lf 1117024661869101120) (lf 1925325) (lf 1925325)) (node (lf 2007267) (lf 8781650068370359042084) (lf 2007267) (lf 2007267)) (lf 3277149))) (node (node (node (lf 10134560903) (lf 138551552508028) (lf 10134560903) (lf 10134560903)) (node (lf 16174817457) (lf 138554572365948) (lf 16174817457) (lf 16174817457)) (node (lf 1008923978503880856) (lf 891816092325429308) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224719085)) (node (node (lf 5838725143) (lf 864777999202385950) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 900825488254632000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338129) (lf 76971182768140) (lf 6510338129) (lf 6510338129)) (lf 141303956119745)) (node (node (lf 4228112399) (lf 963869285632622644) (lf 4228112399) (lf 4228112399)) (node (lf 70922862567473) (lf 9371846795140289593372) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906726115) (lf 15972810766) (lf 15906726115) (lf 15906726115)) (lf 3309873)) (node (node (lf 97318121808009) (lf 1135017066589290568) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 9298185957018279116896) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 1071953475720052784) (lf 8389566517) (lf 8389566517)) (lf 3342701))) (node (node (node (lf 84122371432581) (lf 954870333587488792) (lf 84122371432581) (lf 84122371432581)) (node (lf 4094074917) (lf 1008892088102420508) (lf 4094074917) (lf 4094074917)) (node (lf 14967070931) (lf 15972810803) (lf 14967070931) (lf 14967070931)) (lf 70927023726687)) (node (node (lf 32437673631771) (lf 1144001176099864606) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311901) (lf 1008922874427998292) (lf 68723839311901) (lf 68723839311901)) (node (lf 8634112179769926238370) (lf 96766418878476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3383707)) (node (node (lf 4362313753) (lf 864793392365174842) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620096901296) (lf 1080962877890134056) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16980517101) (lf 8117414153830718210074) (lf 16980517101) (lf 16980517101)) (lf 3326269)) (node (node (lf 15906250917) (lf 1135023663659057236) (lf 15906250917) (lf 15906250917)) (node (lf 184723389923400) (lf 1153019920025387016) (lf 184723389923400) (lf 184723389923400)) (node (lf 1040503) (lf 140750776959046) (lf 1040503) (lf 1040503)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 86871083409438) (lf 1597573) (lf 1597573)) (node (lf 3154436111) (lf 131956428857440) (lf 3154436111) (lf 3154436111)) (node (lf 12618104419007622332438) (lf 103366105989134) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114833147) (lf 1062971565098647632) (lf 17114833147) (lf 17114833147))) (node (node (lf 147336437276676) (lf 810733704162213916) (lf 147336437276676) (lf 147336437276676)) (node (lf 2023615) (lf 837761899331797032) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811278492) (lf 84671522357256) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023808609)) (node (node (lf 6241361947) (lf 1035935127954047016) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971869) (lf 1080989265095852056) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526599) (lf 1062926485121794060) (lf 131407143526599) (lf 131407143526599)) (lf 3162395)) (node (node (lf 10773348927599102173188) (lf 963877535526600768) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436416009) (lf 7084387489496965791790) (lf 5436416009) (lf 5436416009)) (node (lf 9372026984762365821102) (lf 120957285662756) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3375445))) (node (node (node (lf 2483134469) (lf 117660831580246) (lf 2483134469) (lf 2483134469)) (node (lf 11879702673) (lf 1144039659006836836) (lf 11879702673) (lf 11879702673)) (node (lf 16711868569) (lf 12013830180) (lf 16711868569) (lf 16711868569)) (lf 70926889361469)) (node (node (lf 1204243) (lf 131954482839580) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 1116988374764159022) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 140746616209416) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969537)) (node (node (lf 103364630364300) (lf 131954482987054) (lf 103364630364300) (lf 103364630364300)) (node (lf 17114341567) (lf 7895990175650529263644) (lf 17114341567) (lf 17114341567)) (node (lf 8120770601) (lf 999895880608120846) (lf 8120770601) (lf 8120770601)) (lf 3375401)) (node (node (lf 15503515811) (lf 954873085252239432) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 9371909869724328706120) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 11811815472) (lf 2056419) (lf 2056419)) (lf 3277151))) (node (node (node (lf 13356032135) (lf 878287699444989976) (lf 13356032135) (lf 13356032135)) (node (lf 132503030800529) (lf 1135043454868357240) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376104027) (lf 13288529990) (lf 6376104027) (lf 6376104027)) (lf 141304224653501)) (node (node (lf 14429659287) (lf 954870333990141982) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 1035933477075992640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838173) (lf 6936669403027247153164) (lf 8657838173) (lf 8657838173)) (lf 9482770506747171569856)) (node (node (lf 104464276209814) (lf 1026919680415924276) (lf 104464276209814) (lf 104464276209814)) (node (lf 8657575985) (lf 1080989265364287516) (lf 8657575985) (lf 8657575985)) (node (lf 1126030764565946594) (lf 6493992588950267789338) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3424565)) (node (node (lf 828759099802173604) (lf 963886877818667092) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465167) (lf 1117024664419237990) (lf 5436465167) (lf 5436465167)) (node (lf 16980582645) (lf 108864268189756) (lf 16980582645) (lf 16980582645)) (lf 3309935))) (node (node (node (lf 92919001391241) (lf 1026904287253135384) (lf 92919001391241) (lf 92919001391241)) (node (lf 9002857885867424759972) (lf 1116978479159509020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 990900781685899334) (lf 16846119067) (lf 16846119067)) (lf 115457101795695841518534718)) (node (node (lf 10404369013426366930962) (lf 810740301231980584) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953559227) (lf 1135030261064368224) (lf 12953559227) (lf 12953559227)) (node (lf 7852630117) (lf 9445525676248111906828) (lf 7852630117) (lf 7852630117)) (lf 3260681)) (node (node (lf 1297089471254331416) (lf 954870335869190202) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1859779) (lf 8265006128515753967656) (lf 1859779) (lf 1859779)) (node (lf 16980484301) (lf 120956614574106) (lf 16980484301) (lf 16980484301)) (lf 3522881)) (node (node (lf 12684927117) (lf 1008923973604081750) (lf 12684927117) (lf 12684927117)) (node (lf 6107603027) (lf 846775145632071692) (lf 6107603027) (lf 6107603027)) (node (lf 2089207) (lf 15972810832) (lf 2089207) (lf 2089207)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 129754989985956) (lf 131955757768790) (lf 129754989985956) (lf 129754989985956)) (node (lf 1744981) (lf 990868890009886732) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 129757271130206) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7379382255801213173892) (lf 131954482806808) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 93696104730989123072213014) (lf 810734804009386014) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 1062971569863491678) (lf 68725718556701) (lf 68725718556701)) (lf 141304358887615)) (node (node (lf 8043492070650799079562) (lf 900812293779554344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 136355549151352) (lf 12685107357) (lf 12685107357)) (node (lf 134156258156770) (lf 9395896332) (lf 134156258156770) (lf 134156258156770)) (lf 3260685)) (node (node (lf 303139) (lf 1035935129162006586) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 9150485872852442087464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538450182222) (lf 891797393983979546) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3162443))) (node (node (node (lf 1204363) (lf 95667175841838) (lf 1204363) (lf 1204363)) (node (lf 130853696299174) (lf 1135030264486920288) (lf 130853696299174) (lf 130853696299174)) (node (lf 14430036119) (lf 120958292295694) (lf 14430036119) (lf 14430036119)) (lf 17114816731)) (node (node (lf 1216014782356905990) (lf 878307490923020316) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515577) (lf 131952670801960) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 7305649318299359805448) (lf 69825498701911) (lf 69825498701911)) (lf 70926889394241)) (node (node (lf 499741) (lf 1134999474403246120) (lf 499741) (lf 499741)) (node (lf 4362592287) (lf 8412426952121298173980) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365720617126) (lf 8707863078881247084556) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326235)) (node (node (lf 15369314469) (lf 1035933476740448320) (lf 15369314469) (lf 15369314469)) (node (lf 876623) (lf 7822284277342989189172) (lf 876623) (lf 876623)) (node (lf 141303419363505) (lf 891802891542118436) (lf 141303419363505) (lf 141303419363505)) (lf 3490135))) (node (node (node (lf 1105927) (lf 126453502009446) (lf 1105927) (lf 1105927)) (node (lf 106114751783057) (lf 1117019164512288870) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295834777) (lf 12013928496) (lf 14295834777) (lf 14295834777)) (lf 114852675792889672658419772)) (node (node (lf 5704491033) (lf 1144000076588236828) (lf 5704491033) (lf 5704491033)) (node (lf 16711688377) (lf 900818891184865332) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 9445723832432693313544) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224751841)) (node (node (lf 120958896808076) (lf 878304193998700596) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114325167) (lf 7822284264148849655836) (lf 17114325167) (lf 17114325167)) (node (lf 7315742819) (lf 990895278289027086) (lf 7315742819) (lf 7315742819)) (lf 3260715)) (node (node (lf 26940786647049) (lf 1026930679290298440) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794187) (lf 9371972920119112007752) (lf 1794187) (lf 1794187)) (node (lf 2007157) (lf 140749300564016) (lf 2007157) (lf 2007157)) (lf 3539301))) (node (node (node (lf 9740205152082650513412) (lf 878300893584719896) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 483379) (lf 1144052856904466556) (lf 483379) (lf 483379)) (node (lf 6107586587) (lf 2023504) (lf 6107586587) (lf 6107586587)) (lf 9445872513900345131228)) (node (node (lf 204823) (lf 1035914785042776094) (lf 204823) (lf 204823)) (node (lf 35738222026781) (lf 1008916277358231624) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821469) (lf 6493992581253686394892) (lf 17248821469) (lf 17248821469)) (lf 3195139)) (node (node (lf 999903581552459926) (lf 131954483036212) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728433) (lf 1080959578684112926) (lf 141300197728433) (lf 141300197728433)) (node (lf 200119438647402) (lf 792718202181648410) (lf 200119438647402) (lf 200119438647402)) (lf 3408183)) (node (node (lf 163831125229602) (lf 1026937276360065108) (lf 163831125229602) (lf 163831125229602)) (node (lf 6375989263) (lf 806229004821676040) (lf 6375989263) (lf 6375989263)) (node (lf 16980549845) (lf 130854501072956) (lf 16980549845) (lf 16980549845)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 1062952877964951692) (lf 1135024766928781398) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14832804051) (lf 1153019920293822476) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315284664) (lf 140753327095916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7379454317793767399556) (lf 1134990677303123992) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1515671) (lf 1008893187614048286) (lf 1515671) (lf 1515671)) (node (lf 139103322218709) (lf 76974940848136) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099734106302)) (node (node (lf 1286173) (lf 963862688562855976) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 1144050654458658936) (lf 106115557138589) (lf 106115557138589)) (node (lf 134156258156708) (lf 130851279847436) (lf 134156258156708) (lf 134156258156708)) (lf 3211535)) (node (node (lf 1017911383462019235) (lf 1135014320964337722) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486430125394151096454) (lf 1080989266169593896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203907735783) (lf 96768029491236) (lf 140203907735783) (lf 140203907735783)) (lf 3342667))) (node (node (node (lf 1597587) (lf 102264246198330) (lf 1597587) (lf 1597587)) (node (lf 35737416622121) (lf 131956697292900) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868629) (lf 806234503587856410) (lf 16711868629) (lf 16711868629)) (lf 2072701)) (node (node (lf 97316510998665) (lf 954870333855924252) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362543145) (lf 837765197866680366) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 103363220307976) (lf 69825364418591) (lf 69825364418591)) (lf 14167680482238152835136)) (node (node (lf 6241624093) (lf 878300895061114926) (lf 6241624093) (lf 6241624093)) (node (lf 8523341883) (lf 8264898035527627112476) (lf 8523341883) (lf 8523341883)) (node (lf 6913040425) (lf 84667764260878) (lf 6913040425) (lf 6913040425)) (lf 3293473)) (node (node (lf 8412526037914533249156) (lf 1116998270033264704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695949) (lf 9371846814931498893376) (lf 1695949) (lf 1695949)) (node (lf 140753663525040) (lf 1071946878650286116) (lf 140753663525040) (lf 140753663525040)) (lf 3178845))) (node (node (node (lf 2617368583) (lf 136349106659448) (lf 2617368583) (lf 2617368583)) (node (lf 11879653521) (lf 1144040762276560998) (lf 11879653521) (lf 11879653521)) (node (lf 16711950489) (lf 1153018270221000752) (lf 16711950489) (lf 16711950489)) (lf 141304224768189)) (node (node (lf 1237015) (lf 810734803673841694) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 900822189719748666) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 846753699786244108) (lf 53332690051153) (lf 53332690051153)) (lf 141304224555201)) (node (node (lf 4228112411) (lf 900827139937992756) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 8486403079600620503068) (lf 4362592305) (lf 4362592305)) (node (lf 876643) (lf 14764703758) (lf 876643) (lf 876643)) (lf 3178801)) (node (node (lf 89462576903014139050622984) (lf 131954818703432) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14832738445) (lf 1117024662405972040) (lf 14832738445) (lf 14832738445)) (node (lf 8121131061) (lf 990888681219424304) (lf 8121131061) (lf 8121131061)) (lf 3195245))) (node (node (node (lf 110510650499207) (lf 900803497686532120) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466515) (lf 756690508969213980) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 16577708126) (lf 14832853203) (lf 14832853203)) (lf 9335178535360133824700)) (node (node (lf 12416393353) (lf 1116979578335592478) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 1117002668415320136) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 738667310071709708) (lf 15504023779) (lf 15504023779)) (lf 3416479)) (node (node (lf 4362330137) (lf 1135014320561684532) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620231151800) (lf 9371846796239801221150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104396091621) (lf 8781442897289941483546) (lf 139104396091621) (lf 139104396091621)) (lf 3359035)) (node (node (lf 1342130966965370914) (lf 131955624009812) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040845519) (lf 891811141637423112) (lf 16040845519) (lf 16040845519)) (node (lf 16443416757) (lf 122059079008326) (lf 16443416757) (lf 16443416757)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 107212585435160) (lf 1106053) (lf 1106053)) (node (lf 3288719375) (lf 1026943873429831776) (lf 3288719375) (lf 3288719375)) (node (lf 52232641470535) (lf 90167939727374) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389615675) (lf 999920069864292432) (lf 8389615675) (lf 8389615675))) (node (node (lf 147336437276676) (lf 711654507528044572) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466519) (lf 1144001176435408926) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 9126920200) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841401)) (node (node (lf 6241361947) (lf 1026913083346157608) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472861) (lf 7084360455804573614104) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449927751) (lf 9445624755439914237964) (lf 7449927751) (lf 7449927751)) (lf 3326223)) (node (node (lf 10773348927599102173218) (lf 954868683447631936) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5436416071) (lf 1117024660258488360) (lf 5436416071) (lf 5436416071)) (node (lf 9372026984762366017742) (lf 8117414159328276348964) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3260753))) (node (node (node (lf 73733) (lf 109960827592776) (lf 73733) (lf 73733)) (node (lf 1369129474381430824) (lf 1117018065000661092) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101255833) (lf 990890334647713818) (lf 15101255833) (lf 15101255833)) (lf 70926889558125)) (node (node (lf 11812348044) (lf 1026927927893983260) (lf 11812348044) (lf 11812348044)) (node (lf 8120639529) (lf 1026916382216585262) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424395685918) (lf 122054918258696) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304359002305)) (node (node (lf 121506572230797) (lf 1008913530592428078) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 9150341751067296202780) (lf 12953575611) (lf 12953575611)) (node (lf 8121000009) (lf 891802890870751246) (lf 8121000009) (lf 8121000009)) (lf 3227941)) (node (node (lf 6912598055) (lf 1144019867797536832) (lf 6912598055) (lf 6912598055)) (node (lf 1679499) (lf 1135039060378615872) (lf 1679499) (lf 1679499)) (node (lf 2007251) (lf 103365904662576) (lf 2007251) (lf 2007251)) (lf 3293533))) (node (node (node (lf 11208302727) (lf 139647641542782) (lf 11208302727) (lf 11208302727)) (node (lf 16174686353) (lf 138554572824700) (lf 16174686353) (lf 16174686353)) (node (lf 1117015867253227672) (lf 999902483382517820) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719069)) (node (node (lf 10268893331) (lf 878307491057238046) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 954868683783176256) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838175) (lf 999876089398542348) (lf 8657838175) (lf 8657838175)) (lf 141303419248833)) (node (node (lf 6375596047) (lf 963877534721294388) (lf 6375596047) (lf 6375596047)) (node (lf 8657575997) (lf 8412724189696705167388) (lf 8657575997) (lf 8657575997)) (node (lf 16846266603) (lf 17180917774) (lf 16846266603) (lf 16846266603)) (lf 3326257)) (node (node (lf 101716168319113) (lf 1135017070347386952) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 1080990369707769956) (lf 5436465223) (lf 5436465223)) (node (lf 7852564565) (lf 8191345257408394657840) (lf 7852564565) (lf 7852564565)) (lf 3162479))) (node (node (node (lf 92918464454789) (lf 963853892469833752) (lf 92918464454789) (lf 92918464454789)) (node (lf 93091568025198314593337380) (lf 1026906486611935260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 15973376110) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634747998)) (node (node (lf 10404224882845128286226) (lf 1144021518340046878) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11658630518499585720348) (lf 1135023663994601556) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1876069) (lf 792710505600253964) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 6509797401) (lf 878307492936286266) (lf 6509797401) (lf 6509797401)) (node (lf 581699) (lf 7084387486198430908456) (lf 581699) (lf 581699)) (node (lf 16175177933) (lf 8191201130125690634266) (lf 16175177933) (lf 16175177933)) (lf 3350935)) (node (node (lf 12685025421) (lf 1135023667417153620) (lf 12685025421) (lf 12685025421)) (node (lf 184724396580942) (lf 98415686041612) (lf 184724396580942) (lf 184724396580942)) (node (lf 974951) (lf 14764703824) (lf 974951) (lf 974951)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 107212988088350) (lf 1138823) (lf 1138823)) (node (lf 7449468943) (lf 131956429316192) (lf 7449468943) (lf 7449468943)) (node (lf 14967038163) (lf 417806) (lf 14967038163) (lf 14967038163)) (node (lf 16980599019) (lf 1071986461069115472) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537279629) (lf 878300893853155356) (lf 10537279629) (lf 10537279629)) (node (lf 1368215) (lf 864783497096069160) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 693629114774667272) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023808577)) (node (node (lf 33537051025421) (lf 131952670761000) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 6420178592157042720796) (lf 16980091037) (lf 16980091037)) (node (lf 131407143297191) (lf 1071933684510752780) (lf 131407143297191) (lf 131407143297191)) (lf 3195163)) (node (node (lf 11342749859) (lf 1008911878976176192) (lf 11342749859) (lf 11342749859)) (node (lf 1477224663142154248) (lf 8412580084404233699374) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9372026984762097385646) (lf 122056797306916) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3490133))) (node (node (node (lf 303109) (lf 123154967126112) (lf 303109) (lf 303109)) (node (lf 16174686383) (lf 1144039662764933220) (lf 16174686383) (lf 16174686383)) (node (lf 15101239497) (lf 891811143516471332) (lf 15101239497) (lf 15101239497)) (lf 68727329366109)) (node (node (lf 221203) (lf 1116978478823964700) (lf 221203) (lf 221203)) (node (lf 12416622745) (lf 1135002773273673774) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 891787498379329544) (lf 140202699579551) (lf 140202699579551)) (lf 141304358904033)) (node (node (lf 120956816408716) (lf 1116988374428614702) (lf 120956816408716) (lf 120956816408716)) (node (lf 12819325103) (lf 8264925057125391384604) (lf 12819325103) (lf 12819325103)) (node (lf 1621351947657871400) (lf 1071953475719790606) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3457321)) (node (node (lf 15503581351) (lf 963880280748900424) (lf 15503581351) (lf 15503581351)) (node (lf 1695883) (lf 9371954905720602493000) (lf 1695883) (lf 1695883)) (node (lf 2056371) (lf 120958090969136) (lf 2056371) (lf 2056371)) (lf 3293535))) (node (node (node (lf 1122313) (lf 756688309610414104) (lf 1122313) (lf 1122313)) (node (lf 132504104607889) (lf 1135043458626453624) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241869907) (lf 16577511494) (lf 6241869907) (lf 6241869907)) (lf 141304224522429)) (node (node (lf 14429642899) (lf 963857191004717086) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 131954281414720) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838161) (lf 84671790792716) (lf 8657838161) (lf 8657838161)) (lf 9482770506746634698944)) (node (node (lf 122056462254230) (lf 1026927929504596020) (lf 122056462254230) (lf 122056462254230)) (node (lf 96718788228421268288241712) (lf 9150611967044938924060) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941613) (lf 6936714446720102334490) (lf 1941613) (lf 1941613)) (lf 3473717)) (node (node (lf 792726454291169416) (lf 963886881576763476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 1135043461646352504) (lf 6375989319) (lf 6375989319)) (node (lf 16712114405) (lf 12617121852) (lf 16712114405) (lf 16712114405)) (lf 3342703))) (node (node (node (lf 110511187435657) (lf 1026927927625547800) (lf 110511187435657) (lf 110511187435657)) (node (lf 1098981675520925874) (lf 1134992877669023772) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1810525) (lf 999907980940656710) (lf 1810525) (lf 1810525)) (lf 141304358985967)) (node (node (lf 10404369013426501148690) (lf 878300894658461736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557187741) (lf 1144037460319125600) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693605) (lf 103363488743436) (lf 7315693605) (lf 7315693605)) (lf 3326217)) (node (node (lf 1297089473536049180) (lf 963872584167505978) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1630279) (lf 1080969474959999016) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167116) (lf 122056126218266) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3547567)) (node (node (lf 15906349221) (lf 1008923977362178134) (lf 15906349221) (lf 15906349221)) (node (lf 6107619411) (lf 12013633548) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 17180917840) (lf 2023655) (lf 2023655)) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 129754184581260) (lf 131955758227542) (lf 129754184581260) (lf 129754184581260)) (node (lf 6241820755) (lf 990868891822161932) (lf 6241820755) (lf 6241820755)) (node (lf 17249018101) (lf 130856782774366) (lf 17249018101) (lf 17249018101))) (node (node (lf 7379454313395251101828) (lf 1116976279800709144) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1515699) (lf 837756401773658142) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 1153051258992459884) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140204578824415)) (node (node (lf 8043618172539944263818) (lf 900827139132686376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980091067) (lf 138554572406908) (lf 16980091067) (lf 16980091067)) (node (lf 129757741858980) (lf 120955675049996) (lf 129757741858980) (lf 129757741858980)) (lf 3293453)) (node (node (lf 811043) (lf 131953878720570) (lf 811043) (lf 811043)) (node (lf 98531217821735768159698950) (lf 9371846801737359360040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 990876586591518746) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3195211))) (node (node (node (lf 1335435) (lf 107214061830190) (lf 1335435) (lf 1335435)) (node (lf 130854635831471) (lf 1144037459983581280) (lf 130854635831471) (lf 130854635831471)) (node (lf 9076798001593970114710) (lf 122057803939854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816699)) (node (node (lf 1216014783430647814) (lf 900805696709787676) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362543157) (lf 1116985076229275688) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 738665111048454152) (lf 53332690001951) (lf 53332690001951)) (lf 70926620958785)) (node (node (lf 761885) (lf 1135014319756378152) (lf 761885) (lf 761885)) (node (lf 8523358271) (lf 9150296715071022415900) (lf 8523358271) (lf 8523358271)) (node (lf 9076870067985174806694) (lf 792718200033984526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178785)) (node (node (lf 125906229469349) (lf 1035935129564659776) (lf 125906229469349) (lf 125906229469349)) (node (lf 745539) (lf 9371846808334429126708) (lf 745539) (lf 745539)) (node (lf 140753663541484) (lf 990882084149657636) (lf 140753663541484) (lf 140753663541484)) (lf 3539287))) (node (node (node (lf 1006706695) (lf 126456924602470) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607919) (lf 1135033559263707238) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711852185) (lf 98418102501424) (lf 16711852185) (lf 16711852185)) (lf 114852675792889672658288700)) (node (node (lf 5704687641) (lf 1144021518205829148) (lf 5704687641) (lf 5704687641)) (node (lf 12416524441) (lf 131953476108340) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 9445732839631948070920) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224751809)) (node (node (lf 1302559) (lf 864790093830291508) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1080969474154692636) (lf 17114325151) (lf 17114325151)) (node (lf 8255283307) (lf 1071960072789655566) (lf 8255283307) (lf 8255283307)) (lf 3309867)) (node (node (lf 3288670245) (lf 1035937874786959432) (lf 3288670245) (lf 3288670245)) (node (lf 1925259) (lf 1080990367828721736) (lf 1925259) (lf 1925259)) (node (lf 8389599349) (lf 891809488611885104) (lf 8389599349) (lf 8389599349)) (lf 3228009))) (node (node (node (lf 9740205152083657170950) (lf 878304192119652376) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1482931) (lf 702645114417414168) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 14764703795) (lf 8255135771) (lf 8255135771)) (lf 9445872513900345131196)) (node (node (lf 204809) (lf 1035935127282958366) (lf 204809) (lf 204809)) (node (lf 68723839311931) (lf 1026930675867746376) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668572) (lf 6936714439023520940044) (lf 140752589668572) (lf 140752589668572)) (lf 3227907)) (node (node (lf 2080612377) (lf 1116991672963498036) (lf 2080612377) (lf 2080612377)) (node (lf 141300197695665) (lf 7379535385880762466334) (lf 141300197695665) (lf 141300197695665)) (node (lf 1639378441399517284) (lf 8117360110635189665818) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424567)) (node (node (lf 163834346455074) (lf 1035944471856726100) (lf 163834346455074) (lf 163834346455074)) (node (lf 7449731087) (lf 806234502379896840) (lf 7449731087) (lf 7449731087)) (node (lf 16980549813) (lf 140750105870396) (lf 16980549813) (lf 16980549813)) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 3277185) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 1144031962425442390) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 98416625664014) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 140753461313646) (lf 2056315) (lf 2056315))) (node (node (lf 1155211) (lf 1135014318682636312) (lf 1155211) (lf 1155211)) (node (lf 2023609) (lf 1026907586123563038) (lf 2023609) (lf 2023609)) (node (lf 123709890928797) (lf 7305541231908302716936) (lf 123709890928797) (lf 123709890928797)) (lf 9445881521099733975230)) (node (node (lf 237595) (lf 963877533915988008) (lf 237595) (lf 237595)) (node (lf 139101174472885) (lf 1144052853481914492) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 140746884644876) (lf 1892455) (lf 1892455)) (lf 3244303)) (node (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9150611973642008690728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192058031) (lf 792723699739787300) (lf 132507192058031) (lf 132507192058031)) (lf 3178833))) (node (node (node (lf 1597603) (lf 107214867136570) (lf 1597603) (lf 1597603)) (node (lf 1369129474381430824) (lf 131956696973379) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430150809) (lf 846775146571595802) (lf 14430150809) (lf 14430150809)) (lf 70926889607277)) (node (node (lf 96766755176584) (lf 963877533110681628) (lf 96766755176584) (lf 96766755176584)) (node (lf 4362543129) (lf 864786795630952494) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664186958) (lf 108860778528776) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002361)) (node (node (lf 4093878285) (lf 878307492130979886) (lf 4093878285) (lf 4093878285)) (node (lf 4228243487) (lf 8412471988117571960860) (lf 4228243487) (lf 4228243487)) (node (lf 8121016393) (lf 999883785980035086) (lf 8121016393) (lf 8121016393)) (lf 3326241)) (node (node (lf 3154452519) (lf 1116999922857476160) (lf 3154452519) (lf 3154452519)) (node (lf 1679555) (lf 1080989267780206656) (lf 1679555) (lf 1679555)) (node (lf 111830139851395718072385586) (lf 1153011673150914596) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3195229))) (node (node (node (lf 4764852231) (lf 136352529252472) (lf 4764852231) (lf 4764852231)) (node (lf 16174686377) (lf 136355549110392) (lf 16174686377) (lf 16174686377)) (node (lf 16711753881) (lf 12617932860) (lf 16711753881) (lf 16711753881)) (lf 139105067180253)) (node (node (lf 2080579607) (lf 878300893987373086) (lf 2080579607) (lf 2080579607)) (node (lf 4094124059) (lf 131953878761530) (lf 4094124059) (lf 4094124059)) (node (lf 6510338141) (lf 9395355660) (lf 6510338141) (lf 6510338141)) (lf 141303956250849)) (node (node (lf 6375596059) (lf 954862086377865268) (lf 6375596059) (lf 6375596059)) (node (lf 4362575929) (lf 1080973872201269276) (lf 4362575929) (lf 4362575929)) (node (lf 1007723) (lf 14898937870) (lf 1007723) (lf 1007723)) (lf 3211569)) (node (node (lf 92919941079177) (lf 1117002668079775816) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480269) (lf 1144046260170244168) (lf 15906480269) (lf 15906480269)) (node (lf 8389566565) (lf 999895880608383024) (lf 8389566565) (lf 8389566565)) (lf 3260781))) (node (node (node (lf 92919001325703) (lf 900827138058944536) (lf 92919001325703) (lf 92919001325703)) (node (lf 1482805) (lf 783712106733486108) (lf 1482805) (lf 1482805)) (node (lf 16846135515) (lf 15839158380) (lf 16846135515) (lf 16846135515)) (lf 9445872510601273245884)) (node (node (lf 101165338640520) (lf 1116999920575774750) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977629) (lf 1135017066924834888) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772475619) (lf 8191093036038052151308) (lf 15772475619) (lf 15772475619)) (lf 3514795)) (node (node (lf 6509813785) (lf 1144013270727770164) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151792) (lf 1080987066475216926) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 132507057823949) (lf 9445525683944693301274) (lf 132507057823949) (lf 132507057823949)) (lf 3440955)) (node (node (lf 12685025445) (lf 1117009265149542484) (lf 12685025445) (lf 12685025445)) (node (lf 1513262256791076936) (lf 990890333439754248) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9298276040562678857908) (lf 129755660517446) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 85771571781660) (lf 1138821) (lf 1138821)) (node (lf 7449485359) (lf 1035951068926492768) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 96760446189582) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523833435) (lf 1071977664975962192) (lf 8523833435) (lf 8523833435))) (node (node (lf 17985282052) (lf 878288799225069596) (lf 17985282052) (lf 17985282052)) (node (lf 1564839) (lf 783718703803252776) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 891787497707782152) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841377)) (node (node (lf 1946378253) (lf 1026927928699289640) (lf 1946378253) (lf 1946378253)) (node (lf 12685058205) (lf 7822284261949826400280) (lf 12685058205) (lf 12685058205)) (node (lf 7449927719) (lf 990868890010124300) (lf 7449927719) (lf 7449927719)) (lf 3195157)) (node (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120453641) (lf 1135039058768003112) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762366017710) (lf 108862657576996) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3293521))) (node (node (node (lf 2483101701) (lf 109964250185800) (lf 2483101701) (lf 2483101701)) (node (lf 167130062790696) (lf 1135032459752079460) (lf 167130062790696) (lf 167130062790696)) (node (lf 16711868617) (lf 1153019921233346586) (lf 16711868617) (lf 16711868617)) (lf 70926889492573)) (node (node (lf 11812348040) (lf 1035935127148740636) (lf 11812348040) (lf 11812348040)) (node (lf 8120639513) (lf 1035923581471342638) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862875) (lf 129751499767816) (lf 140202833862875) (lf 140202833862875)) (lf 141304358969585)) (node (node (lf 121508719730843) (lf 1035923581135798318) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575599) (lf 9297915703657241051164) (lf 12953575599) (lf 12953575599)) (node (lf 8120999977) (lf 999889283538255886) (lf 8120999977) (lf 8120999977)) (lf 3309861)) (node (node (lf 11745435815) (lf 1144021520621748288) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 1144046259633373248) (lf 1695939) (lf 1695939)) (node (lf 2007219) (lf 9445579739234849751088) (lf 2007219) (lf 2007219)) (lf 3342685))) (node (node (node (lf 13355786375) (lf 139651064135806) (lf 13355786375) (lf 13355786375)) (node (lf 106114751733905) (lf 139654083993726) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117015867118911640) (lf 13288128563) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224719037)) (node (node (lf 10671562903) (lf 900827138461597726) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221082) (lf 1008911879311720512) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010313297) (lf 6051225687487578062860) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506747171700960)) (node (node (lf 6375858207) (lf 1008905281906409524) (lf 6375858207) (lf 6375858207)) (node (lf 4362543153) (lf 1080987066340999196) (lf 4362543153) (lf 4362543153)) (node (lf 16040943843) (lf 999907975236206606) (lf 16040943843) (lf 16040943843)) (lf 3375413)) (node (node (lf 101716705222793) (lf 1144024265844047944) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 9150621013826612281444) (lf 6376005711) (lf 6376005711)) (node (lf 7852564533) (lf 8707854091473201627184) (lf 7852564533) (lf 7852564533)) (lf 3211631))) (node (node (node (lf 110510650499205) (lf 1008889888743620632) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702591025317) (lf 1035913685866692636) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070875) (lf 17181335680) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634747966)) (node (node (lf 10404368998033204142098) (lf 783718703467708456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11658900736126696718364) (lf 1008923973939626070) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315693667) (lf 8117360102938608271372) (lf 7315693667) (lf 7315693667)) (lf 3211529)) (node (node (lf 6510092317) (lf 900822189384204346) (lf 6510092317) (lf 6510092317)) (node (lf 1630403) (lf 8264979106917989695528) (lf 1630403) (lf 1630403)) (node (lf 16980484325) (lf 108861986488346) (lf 16980484325) (lf 16980484325)) (lf 3375425)) (node (node (lf 15906349233) (lf 1144030862913814612) (lf 15906349233) (lf 15906349233)) (node (lf 184724396580936) (lf 806229005090111500) (lf 184724396580936) (lf 184724396580936)) (node (lf 974935) (lf 14898937936) (lf 974935) (lf 974935)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 92368641548328) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 1117015862219309152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134471) (lf 1466382) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 8781650099156684619868) (lf 16980599003) (lf 16980599003))) (node (node (lf 13758505101) (lf 837755301926486044) (lf 13758505101) (lf 13758505101)) (node (lf 2023591) (lf 900812294115098664) (lf 2023591) (lf 2023591)) (node (lf 9298167940976408625308) (lf 8191047997842755108872) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023611969)) (node (node (lf 51129237069837) (lf 131954482937896) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808194401697948) (lf 6641539521041959993372) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108016365720846534) (lf 8191345237617185357836) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244315)) (node (node (lf 99517145063587) (lf 1008913531800387648) (lf 99517145063587) (lf 99517145063587)) (node (lf 13490512009) (lf 1080969475362652206) (lf 13490512009) (lf 13490512009)) (node (lf 9372022478413690945710) (lf 129753378816036) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539285))) (node (node (node (lf 9463472261) (lf 123158389719136) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783081) (lf 131956831510630) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950549) (lf 98417297195044) (lf 16711950549) (lf 16711950549)) (lf 68727329366077)) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1144009972528431150) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 990866690986868744) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358904001)) (node (node (lf 120958896808090) (lf 1116999921649516590) (lf 120958896808090) (lf 120958896808090)) (node (lf 12819325087) (lf 1080959578549895196) (lf 12819325087) (lf 12819325087)) (node (lf 1621361843262521384) (lf 1153018270220419086) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3162411)) (node (node (lf 15503515783) (lf 963880284506996808) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 8486529204579442917448) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 122057602613296) (lf 1859795) (lf 1859795)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 878294296514854936) (lf 40134926082057) (lf 40134926082057)) (node (lf 8855301943827497287824) (lf 1144050654123114616) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8255152219) (lf 655411) (lf 8255152219) (lf 8255152219)) (lf 139104664527069)) (node (node (lf 14429708439) (lf 963877533244899358) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 1116998270368809024) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321437) (lf 693631313797922828) (lf 15101321437) (lf 15101321437)) (lf 9482770504547611443392)) (node (node (lf 999903581552459926) (lf 1035926879670681652) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744829) (lf 9371972895929856196636) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792478821) (lf 90170288537626) (lf 68726792478821) (lf 68726792478821)) (lf 3506485)) (node (node (lf 828759099802173576) (lf 1008922874092453972) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449731143) (lf 1144050660901109880) (lf 7449731143) (lf 7449731143)) (node (lf 16712114389) (lf 120958896275516) (lf 16712114389) (lf 16712114389)) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 1035911486507892760) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098979476296319140) (lf 1144000076923781148) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057749) (lf 1062958375723958342) (lf 68725987057749) (lf 68725987057749)) (lf 141304358985951)) (node (node (lf 102815008792731) (lf 837761898996252712) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107381) (lf 131956697333860) (lf 12685107381) (lf 12685107381)) (node (lf 13134604257418382426148) (lf 7305757406889440149516) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178765)) (node (node (lf 1297089473536049176) (lf 963877535123947578) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 56630687899719) (lf 8412616109902717845544) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 129752707727386) (lf 1957999) (lf 1957999)) (lf 3162439)) (node (node (lf 15906152589) (lf 1026938372113596502) (lf 15906152589) (lf 15906152589)) (node (lf 14430150867) (lf 16577036300) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 122060555403356) (lf 2023639) (lf 2023639)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p26319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74224838b129614cc4af89530a72256a4a9c5f90bba27ec145860c90db17e42f082bf0c1914362fc80cd0a1a18342ee85df10da1134224897c90f7168c28f486d804e09bc00b85f90a1a18342ee81ad0bbe176c2d880cd10da254c43d89f313c61a5c4f589f706761a342c6852d13cd21ee06681b10bf2143430685dd0bb6177c013826f002e06b44a9886d0b62104c4bb8a370d2e28ec19d868f1d4221ea4bbc4130bf214e44bb844f13a61a5c4eb833b1d4d25de063897706761a34441852d0b1a21fa4a9c9df142614e44e0844f1cb121b64a989df142614e443689c092a7254c3528a3702f23a2c227853913a5254e1da83c5092a26544ce89a11362064423f8d9a90db113c0638e8a8fc31bcc3f085ae8a1b06c420983c510da110c22482cb058a0a3414485f9077a02444ff850d1d1621dc34f889111b3186c74c868e8a1b031c286486d85960b1414582890362104c2fc80cd077a00a400e838b11b210fc43689530a6626644d289fb0a7226824ccc3bd003a00a41c5828b137a26644ed89fb142e1a7c52549fb89da148a4edc53914761a7c50949bd947e148c276853914592666145899102f2285a4c8c58d0a49254e4c88179138121b64348e8b10ee21b434f88831122186c346858d0a6621fa46cc01d002e0b2c04482c511b2254a3acc8010eb1254e0478e9c922b0a34144809102b52366063850d132921d6313868e8a1b0a34144809102da056c46c42a58de61d8c14241b18bf2245430682cb057e06c421f843313b621d44a941b18bf2245430682cb058a06c421b850c836317e448a860d03620b1414480cd054a10b44cc89fb137a1a9434f8a0b140a283c30d868d0b1a14cc50042a58bf2183415f82cb054a3a364ab89df1cb3031c43b42a58bf218341658453057e0b14146828901220a944a388630d3e033c4b7816511990a962fc860d05960b1415289ff932a031c43442a58bf21834146828901221a7c15280cf018e23640b289f6854b0b2c152853310d926e64b586a5128d245606685dd0bc224544a9895b086e14e44a549158bba177c0668915086e10ec4bec97d13c614e44dc487b818e21ea4bec0c710f614e4436497791221a5c4454921804e0074346868f0b2216342118e92922b17742ed85b10bf203344ff8a0b122a27ec352869713322814507833b0a5a1a342c68a00922b177c4ed844d10eb031c43a41b1858a0b2c0d8842d087e14364cc887502f227ea0d8c50d05960b140d8887113b62654219817913bd143615f82cb058a218c4a38953086605e44ab41b1836217d428645d98ae214120d8c0cd0362143606382a585960b1414485f910d221fc43a843310ee3a2c34f88831122186c2c6868c836306c428682a50bb20a24143809112fa0b7c3138621141e1a6450545d985120a1c0488437086614cc4e089770d3e0b7c31389d68a1b0b144cc84370a662642152c5d904c60b2c30482c5054a0c8c17182850ec61bcc3ab8275018e063c0c8887510f610cc74585770a19033649085f91d5a244406689011d1a176c30682cb02f22172066cead122224742fc8091004e0074162860d0b6216dc2e285dd0bb6177c2f08915124a242447d869704c624a419d868f0d1a0b7c25085910b1a23fc48c81c10c2a17d427482a3019a108c48683f91cb238e2756c01d002e3ab2757c1bd0b1e1492756c44d0892207c0448ea29d57176c3064ea98676186c753cea10d1d3a9618a81409d47023c0584ea1878a0ef40488029004e007400b84c11cf6056a74fc0b110993a7605888129d370244047813c9d33056c2604e97816220c274ac0e105453a4e0e082a282cb12f40b24e91943e0f141de89ad1cfa1a942fd8e909c6709a47194e9194b6186c345868d068e1302747c2690bf6189c2e1427b84ce09ea13fc26704fd3a3649289010d4a2442745c87711161a944344e899b8218dc6de4e338c4e38ca743c08f01693a162a48564844f201c3d04225844a0a5c1134e8388e2041213cc26704f119be33785b10cd52f7e134862105b9141e2f2866c86e7141c2d9850c86df0dcc144836e97bb2ecc5ee869917bd3a062f485049cff1b0419d868e86cf0b1c0ef436186ce0d8415147c988420e2a375c6eb0f911d2e14b836a843f087c142874b0fea1d9a1c6c377071939f652f8a1f0d3e26b20f0c1b90a4907760ee828b03c139ee06b80d509820f140184e798a5e14ec48c49c7920a14c44e34e77807639d604b82311ce71c043fd874e9cc30e647304e718ff21cfa737c2b906d939b638287b38fb21eca735c037039201923a3c6eb0e8d1cde3df87369cd311cc2e147418ff61d02733c219014d39960538e459c8a1d02731c4770791390601d8e41012d398602480649cbf152c10b81e69cbb0b0c1b84e5b883239662d787a31caf20043f1477f8ff21dfa72ac5490ac5394e0e980869ca31cfc3fc86fe9c9f013c05346b3868e186c3594e4d814e0e940f34e4b8dfe1c2e3fc870a9c931fe438d4e478e3a39163fd870c9c871f443df87069c83065c71fc7030e6b1fb439a4e3d89fa158a71dc47f0ba2191a71cc3f908311ace2fd84bb0d661a3a71bc3ed0b3938d62fe81b9054538ce1a082de9c630d0431382da9c5f06f42934e2d97b614b45ca4e2b8a562f32714c42701b6115a713c09d02893896126809d0419388e15382e306b9) (q (ReplayFast.packedGroup 6 0x10a6215830b0622050c066842906160c4419d82530cd60dc448a8763119a059c44d47638186031c29d88ab087a229a335c8fb01862262215c33b0856220c4e782b305720daa215c33b1cde10aa22ac0d1019e2372215c42b0567023c12982b3041110ae048808f028210a64b180c311710ace0478027002e094c2b881ad0405050e066808f004e005c22a814310ee10ac33582b313de0cec12984290412080c1b58571057206b2214c2b306160c444c884288cd710ac43b861b143615cc3358319063a26444ab442b9412289c4ce8a331435050e22a80cd0d421a6c21586f302861d8c502831312ed1bce4928a331239050e06686a108aa050c4458091011e05d409e88c0828710ac22a8091011e009c00b861b146e0c4c379866f0cd2050c4c385770bce22e40d68a2d12c60ba40c889de946f10ac22a8a338626283e2b9866e88570334353869b08aa0acc4d489b50ae6186c335831d085526964da86a7144d1de63bc87f38fea1fca4d0c9010bf614c429b89a51342282e2c684ed0a420a5c3464a09940a289c34a8a22940b1a8434d8a62848f091c4ed49ff804e00742c68591038127be50d86a114a5278e298895e93bf02440478d951aba047c67348878bc619a23b1c69b04a6295a22ac0cd0c02221c22a83b5078a125424b8091011e04ec3b18315133a3a343538869136a05940b788d28503099c1404887819a103c443499d8d361a744ce49db8b220892379c09104d21bca4e0c61b0ccd26b629b89a092ef023c4bb8a56836327040d849778ae60822443c3c5076a024404788870276126c4bb89ad13820dbc4e7817504a622e24e7c253110526b6048808f027626b24bbc091011e04ec133827d057225dc4e0c69b0d4e26d44d4861b0ae6199a4bbc87712ee22c24d6c95710ee264606188b0910f0584249888710ee22c4189897782e62672443c6a7062610ae4348175114505860b089110d422492214c9570d4225aa159c1b114461a8c4ce41b18d421a9c4d841618a6214dc0b086a11426286c2158a1682c3294c51b842b148d0336048808f03620acc2148161019a264450f8887092604ec52d86a5062226b2443ca1f110e0f141da8091011e125409d831512ed26464438967091e031c4f740cd82c2024404780cd027514361fc840a819b058418881b11322296c06689ad0d4a287c527844b139e14342b88373137b07bc2d64991836210a40b080910922287c4c88315135a39f40b888ed1373035c4ccc34702b526460b0887b8122023c09d4161836222f421482b312ce02440b0887b143e05d40b58177110e23b44d680d712fb0ce40ad487b8882030c4434161917a0f141da8091011e125c26f815d11da05a443d415d82ba0a640b045d984aa16b2215c4ed0bb110a60d882b312ce02440478429027a22f406188870882287c048808f09b610aa49ec5fb1d5110a60d882b30122023c09e89ef12ce032445e43ff82f61c043fd872882cb0d1c0b242b3836202440478429117a04f40d88429117a0ffc4e782b30122023c09d876306360c3422584df14b626b4443869914be24f4048834702c125de0bc89ac928f179c334493d82da23b23bdc6f10ef510a608681b107fe273c15983c5076a023c21484970896221c0b9887b909a293c4d6873b84ba02d2214c1b107fe273c15989ef0122023c214842b8246043c67044298902287c22580c5110d0ffe0d880cd003a005c1c98429110e0af41ff80870e76287c29c8a4f146617ac2158a5b0d4a1a5c4d68a5f04ba0cec1b84763878a0ed4048808f027a04ec18d84948e7706c40668429110e0ffc1c98017003a021c01483bd086a0e2c74385330a72293c5218a330bfa13b42f5887b0a090ffe0d883fe885714cc5278a430ada13b42824429802e0e4c00e80e301120ffe0478e9e856706c406683bd005200741ff843d0852273c1c58533148610ac15946f3866a0b5a215c5fd0a7228cc4fd8297128d0ace0d880cd07fe10a4504843d139e0ef400e802907161104443805f0a66290c2fe85f701a217b44d6842b14be1a641938a4f14b63abc246893d035e08b415986650ada143629c8a32856717f415985bb0c42148c4c4828b04ca0a143b186f30e7607340c7827e885706c40668429087a273c1de801d00520e2c2998a430bfa10ac286858d0d1a16ec28f450d8362293a215c5fd052e264452743ff8bda099c0d880cd143e143450485ff08560ffc4e78977135a39f43528a5b0c36170c2998539148613b4519497783621434504842f110e287c4ad8a5b0d2e297c19d816502de23b20b2c09101be05924adc2b90bda099c4bb450d8362293c0d88a1f0bda099c066850d0572256c52f869714b625de187827c92b70cec4a3c2b906160db246cc26704f9143620989ad1cfa3a442c68a430a1a221c2228533139d14360bc8a1e836303341de8029003a17e40d884130a1a21b446c84430bbe10fc1c5894b0c1a255c14582c50a66251c4af869f0a4a258c2c6896e91b321b428681b1082617e406683c5077a02444bb895712b617743068289051a0b144a389b90d3e23644b7495b90da255c2098029004a0f1420185f9078e009c4ad897d0c1a0a1c14482c5128e26e434f896312de186c2e1868d0b1a13ca4bec5f90b62176c4dc896b0d2e258c4b7833b0d1a1634296895e92ef21b420983bd0052) (ReplayFast.packedGroup 6 0x3da43fc0bd01ed218e04780b505a30244047887f102e04f4431881b05a20244445c4df02b921c6048887090c702444314829816a206a168c0911d0e0b44418877786720dc4146815a85a33a1c43f8d3f102e02440ae84a1189a35bc1e283bd002e215425f832701be056c19f8343105a208c16882cf043a19d46db8805062e201c41487771c45220e07b8e490dfd21fe0488d6f011e045c67d48718686088414e815a90d31e043f6870e90c735bc0a58d3e90bb1ee43fc878e897b392c0524017812200a40138017003a0ef442c815d097a0d1c0ad8e7b107a05e44094859903605c441e47a1903605b4409475b8fea1d6a3b6c8070ed91bc6511817911150ca60db82210512076a187c13d0371058637881608373205c194881a82cb06e42914161815e058418789a90122059426f849102ba1e8445c41658122023c09e81648f4305a4474430f90b20c3c3d0836e861f27ac22a88b9061e03244b14859891a11540b2c1431171058605786f102c219ac0b247a184ae21223b0c5f91d551bce21084c08de302bc2b986ef849e16b2345c40d0b8510c62f1856d0cc9058618980af02c2099c15d843082c302bc0b0866b8bf20b247554247868a16620b2ca1b149e1a9c4d4416182c202bc50d8a4f0d4e059412389a888570a5c14481de82c302bc215825902c20f141da887b092e050c45888a30d4e22f212cc2c1067609641b5442b815e10ac12c836e885719ac73e41618122023c0b084930281059650d869b14ad05862f2809117be02bc0b081650c36199c2158573149d10ae2fd842a82cb02bc0b28e7d0c1b17e4215c2c90c19059605782c102ca0ace2fc860c82cb0b041e283bd0122287c4c48967117a297c1748a4f04b20dac19c88ed098a12a40798d7482c317940b286690cde186c0b04165815e17940b2808f0566186c327868b0856286a345c08f0d36295c215c25904110ace2f281650cce0acc0b0c1610d3615cc52b42b3815e091e160833b0363092c1b541658cd6186c33381b102c315cc50d40cd81c21e82057c0cd05661a9c34d8161048e02bc345842b02ca24a42988537149628ec27685e30ddb15b4282416585860cec0b2831506d910ae48e8a5710b210e449e416585860f141da85fb127a0cec30d842f02ca1a341b8842b092e168c332468b8d1619aa159c161048e1bb450d86ef06260aca377c16109721bb6066824712220584335861b143617ec2988537142e282c50946918bce09fa345c9a90c362682335c99d134905860b080cd048e19ac0a188b10d422302335c1611d3510ae2fd83c5077a16c42db868f124213020b0c0cd048e0f141da8495081e0582123c0af019a112c123801d002e021c743825510b22472214c341085110163788760848f3a8c123881e865305a441842478a7620d20a1c091011e106a057c0cd028602bc123840506521a7434a89b1124a10ac33588c1018a27ca335c091011e04f4335848f12d6031c4f94329880a24a453186a3136a0ca44fb80c7018a25bc462866b8122023c186813a885710f429d89d2880b222c34a8890848f091c2028883011e1cec409441b8246043c0938ce0880b091c0a1842b08aa12e420280c7083510ae1238143085619ac22ac49108a919ae45584b90186253a25cc267061e0ae4218c5e704f910ae21580cd048e050c246843108ab02440478ea4886310f4218853b114d10c621e895b018614ec4a5442b848e050c048808f12121234215895b028219aa195c5fd13f50ca621e8328848f02bc0a1824701990ca629d89d6848f091c048808f003a005c09e8329114621a40628995087a022474b4329811e024409e869d112205cc46242478122137c248815d048e1a74448816d11e5091e048815d114621a40b388d2815f050c06685fb015e186c123832909be12443b18e7f11d20cac451816710d110ae42e8315061e19aa194c0cd028602bc12383288837253c062889a865705b444143298c36247419485e30aee1992194c5371459098612a8206848f091c3b1861b0bf60ca426f84910d161634130841b065605b40b388a284c3098442e4329865210ac34484e6885715cc2d34329848e1d8c30d85fb08521a34347858d0b22128425c8431056e1154130832904ca25cc0b688d084c324040b688c8848f1d8c30d862d0bf639fc26f86f30bf639fc25c8247067610a4250868d0b1a10c422a82b706520984131842b0572278a194c5f10a6224dc4c18a01035e0ca414287690dde1e9471c853b13ce10f44e340e1900e1fba057c5fb02860334431833b015e10a426f87631cfe1a442de860f119a091c2c689ff10e2171c070843190ba106e298887e81c30384464832b8a622392070c0e111fe14c44c140e1819e0adc2f882650656038447b8919036a0a143b287690dda1bbc3f187a51cf2241421e8431121224341fc85af0a26106a070c025003a14ec29889c7087a10c44f380e10546031c15c895e919b023c42482510169218e066886314a61a8c4d44863819a218c43bc8510d4620c239ec7df0e79218e06682550b5a16ac2b8858d10c621c64928531148d218e35189ad1201216629d89ca8ec7024425d815c885717ec012801d0d1a1a3c49089ff09763a52214c09104d2189c16f40af8286023c00e801708560c2c188842910c621644e780c910e210f404480af1025))) (q (q (ReplayFast.packedGroup 6 0x16be3f585ae8f531fa42d7478b8fca16ba3c4c7e70b5d11a63d584688f0f1ea423443ab8f120eaa3c2c78707551da63c583aa8ecf1e141d542858ed20a123b2c76705091b963b2828480271b9400946e98dd2004a373c6e700251b8e371801293630f8472741658bfa059212cc6bf04b126b60488e8283c317f40f041078122041a081c09102050426048810882170244085439186ee0e421c4c37707110b7e13482de85bb09a416e468d8bf61a32082c0910209100e1bc8402818309b406045238bfa148a422c5fd1c5d149e2fe85268a3f17f428f45218bfa1482292c5fd0a490e3e1bb838e87170ddc1c544f386f613ca0c6c26b0319028e04780a2884f17fc21345b98b7221124d4c6c30cd502be34980ae8f771f643dd4883822e02f4441809a934b0fac1e4446d88de11b2379c3e90de51f6e3df87da93431524263499d8ce616224cac05300aa0a8a37ec7750df926463c88701012902361ca83f28117022c00a808c931319042444987850a16bc72b876488db11b42e14925825224923bec7470e451dae142877d0ed51c763fd871c9307260c66d81151a01260e088812b1ae525f637b87018ff61c024bbc1a503b925ce1ad8adc92df0de41e4496b9bbe18dc6f3496784d238c24b1c99f136e1a6c4d746258c4a0ef24afc6410ac9256e01981cb012e39cc11b49578252044c0968ce0929f18ec570494b89b6122216dc26905b524f61a882328eab1dd43aa47e38fc616ba49bc0fb001a07aa494c113025a361a492c11319bd1d4e31c87531161242648483e107aa352a3e6c7af0f211c5e3e687fb0f2101a63fd871680cf01a400080668e331fb438c4921817a03ea48ec1b704450b6613482d88e371c6c3fc872692330b2c15148d38d06234a48ac4e5093524460c087990e5f1dd439748dd87362372486c35102f924266a483db1bd1241601683c892031a2426248ff8c420b6247dc37b0b8523de10a823291e711dc26247718ff61dc2478c2c306d123b673887ca8e131dd438448e1874621fa395c7d90e551cfe39f87f90e991ebe3fd87ae91bb072c03248d389c61312468c46b0d06138426248c587360fda460c20f11730d6c11948b182520262455c033012d21d61fb8871846e218e347879690ab17fc2fd84c890a317fc2fd84be908b0a4c2e08520905b1374710482984de06b2409c03300c920161ea83db1a911c863ec87208caf108425f464d8c9a195c2e147d18442167a3d0c1c71ced1e36136826b00611d8e04a87539c86159237cc34b0db51bc61eb86cd87b6353a347c7bf0ea519ee01c81230129172626c83f6898f00e404d8e430ac5130e3df87d088ab131c1dc84c2878f17ec1a08874877b17ec34743218592077a13ec267057a09f2169c26905a50c563c683aa85af1c243ba879885a70cfc16b42d186760daa0dcc7ed0df1005e00b8e8710a20b440dc8315077a0dba168c2d31d0e06e41688321077b0ef40dc86b5102622e2168c3bd002e0f141da82d111810ef6743801710a20b4c74381b90d9a0c863b1881a85a73a1c458832105a605ac45584df10790c864588e870372005c190881310a20c5435a836e86433a1c0dc801708aa2142169ce87102d06e600b83c501220ef416981b902ba1e8425f83211362288c3788a630d3e20a44314321837202441e2815d05a60ef43d084bf01be056c19f8321052e17fc43884a1078e058443184211d0e2314422857f0b36167c36189fb10822154416884d0b9217cc30c867b05621814070c0e11009211604881b902ba0f1416983bd0f4212fc21080df02b60a5c2ff8525108923167438830908b3a1c0dc82d310e2215441188450b06370a42cc7fb0f99058634981608f43023c05a80910372057400b885109c6058443141b985a6005c0dc8863118a21644318017078a0ef446888b10992023c05a84350f4123460b088f0918b06e443182d3078a0ef426288b111c2234c34f88f283730b4c1e283bd0372131445c41b98122023c05a88b90372138409e46f18de226c2169c2d3002e024446286b10d7a26c451181710de226e447848c590c6005c743816110a121660b089b0905310ec36d4813878a02441de84c5097e108c4be430f86761afc1b84017861e023c05a883d002e2164462881302de20a448a88cd867223261888368918b22e442c8017061e023c31683c5076a0244462842f092a04f2462c3c5077a3a8419d84be917302440ae88b890b3023c05a830f0c5a0f141da881705a3126c4554017861e023c05a883d0c5a0f1404883bd10621a9400b885902f20b4436d815d102610ec25f430f811e0c3c46288d11162232446684df011e02d474d8816919b023c0b380b51025232646483c511a222c41de88cd11ba0dc419d88e5886a132246ec8cd10c60b0405748d1919220a2466c30f011e233446248ab8122023c4558cd90256359a466c6d505a7023c05a884884cb099416948c981220574271830f011e1d8c462c0b510611dde146828902b51d8e0488776861f023c46288630d320c3c3b180b510a90c3e1878828918b0c3c048882909c60572455c111022a33da403c80710090c3e455834b0122023c0a380b5061d22ae26f88ab117322c4414c08f105122c604888b11ad2052c69d48b18122053c0aa8d2691570244047876302ba138405a88630d322152448c46302b2) (ReplayFast.packedGroup 6 0x16527a0c04700c93cfe1cd80471e213cf611989091dbf1a3c76f4e479ade224672388909e773cec5ca853917b13cee29d853517193ce64ca80889e6f2e0c5e0853717993cd62a183d90ecd12f602384bc9e67051c2604f31900203da736ce6d090d3cb62718f2c9e5f116c1eb8784893f013c1c2449989320ec424f4f2d8842290a74cc10f1d313c96380870b1e4a02521c1c04f070528fe2308a3e9e570b5c1fa4f298e0e1c4c793c0971e4b00040524f238a9207aa024c04907051f0e00f8471026a04244d6849b067e0c1c3e14f21873e022421d838a9e3f163c0de85209e3b06dc0ed461f88ee041a30ec61d0c3e0f2278dc3310ced3c6610b81e89e2f18641324bc98ba212143234bc38c2219da5dfc057071610d40424b85863609f25c0cbbf170a2e042948b7e977f2f0c29b8531177d2f0e5e4852d17853c561eb83ef10ba12ba789c79307e53c461ed83f31de6029a787c46b07da0f22786c03b012d3c2e00080949e130f641f94f0789fa3902782cef3136138de3418e369dcb13947724f0388e2125a780c4e11485361e01a8d869dff3bf416b8eea9dfb00cc77dc12b01293be637e83f09def0b3477ac4710211290e1f68a42946f28dc37a4a57830a295a779c7150f313bc63b3878e9ddf1e3c38589ca944f02f45134eed82960292775c4d907e13ba62a484fd0ac63b1c39cc7390fa538a601b8e29011a1bf637e87989dcf1a0c22a4cdb8066336a772c65909293b8e3c087929dc31c5c0464edf8f2e0fca76ec2d7012d3b6e23087849b2b00d4024808d1b2a1e4a76cc0351b293b5e1f98db79b6e1e4276ac23101523b4e385874c9da30f940aa80a89d9f002475b4ecd8e163b0a765c47702c53b262a8859a9d7f17ac75f4ec7830a065a74ec70b1d390b6e31082da9403152450085629d8b1dac3fb4ec3809e0f840524ec1884a0e2a2a6c54d0fc53afe0d5827a9d7b12c4209838a9d7708640544eb9842a3ade2a481e69c57042471581049d6b015c1bb839f0f91399e1f38e669d670f3409a80a29d63155c26f8e9e9d5f08644d8870f0f02274a756c63709b6122a755c21d13613aa614e82229d4f13bc1c84ea5884214841c84ea39c9203da750c18500253a7e24d84970bca18742e1459388d6108426f83910b2612fa73dc0bd1cf53a760a389ca9cc705542678e629d37161c3ed87129d3300d40238d870dee1bd438e870b11c12cfe2d48b3e944f0dd4027814b0026289a74bc1bb09e20632749c4df09293a4622f82649d1b03b407582a29d1700ac05d81ad04de032a743c9070a6e2742741c0091cbd291e2678a469cff1bdc38089ce9cfb07240334e7b829e118c07b4e7989ca125266dc12319b6361a480c2cd12011c6e38d817a946711840a58a3301ed008601081ac9cef39140544d7386ee35ca737c15502f5398e7258e6182f6396639587109caf1c2c7254e4f8082021404481d30169393602d82a29c970f9472548e1829623840524e4b82aa029220ec41d0805390e02783e10296044471cca4f014938c62a185629c5f154450bc091142d38ae19f87c294cf039c5334e2983923982711c04700c538863868db78e0219ea6cac1b91b0f039c0314d75842a06147264d738aa226923f5c1590fd535be1f28159015115562aa85530b85359e1c2820f0a1e16624f9c54b030a27ca6aec54b11561c2418a4d3f8a6a2cd266cc3e519b121a61f08515043a0e1443489b099f722ac4be881299ef1c34380809699cf0024720496f8cbe193c236896f0b85338619e87c299b725f404a4cd982b20292626ce4b13612f7e32c857c8fff1c1c37f87470e161ffa531c009014d297e01d81850136394472f4a5b8ff61c34380809894af1b8c529c6ff0135293e725809a93730f9c4dc49d387be274a4fbc3e713ed292e39083aa948f116c2434a438d0612fa51fc0bd1477046c07b4a378e160292519c7210e220292513c70d0149288e0558e4503cd287e31b8568943706140f34a1787da398a509c0570061282e31b8564941310841c44011842a004438680a680231d042a482150f0a00440f34a058a921e12500c7670f9527ee4fd81e693ff265404149fb8e920c524fbc0471ccd27ce10e81e693df04c44f5c0390135279e2b289e3875212224efc7651015275e230892093a714541c249cf806602524e5c0470149271e1f5838a9373011c10e80a6936b011c05349018a9207a247fc09711a300040534883842a02a21a0c62706820b62408c2191361203e0ac88911003001c05241d78a8608642c441d183a2075c15147ff814e00240f347fb842a26c23fcc0470feb085405347ed8bfe38a23f5c039110502361ea808c8fd30fb448047c987d21f2220cc5f708311f9e2fb8e388c0b17c430246798be619e233ac5f30ce919de2f98676870f0dd41c3438186ea0e021c2c37507091f962948e2a84eb098c13a438386ea0e0a3efc3231c451f0e13488fe8f170fb446847758fea1e2a3b2c7f50ec91dce3ba87728e931dd43a447398eea1ce2392c7750e491c563ba87148f0b1fec3c240138ff6004a399c7fb0e6511a63e184688f4b1f0c3d2479d8f861e723c1c7df0f051f8e40087e28f0f20043c347d990021ffa3dfc7bf10211f563ec880e8dcf1fb437347c78fda1f1a3c0c7ed0f011d9e3fc87668dc71fe437147b98ff21f523d5c7f90f71)) (q (ReplayFast.packedGroup 6 0x244047895792ae260a7ecc4a71f193f4e2f6827c945b0adc7b24841945a023c05a8840945b210412a8a2c9f8b0cf411045cd8b9a09d213dc5e704f53e2e2e68f8a9f5b1a644e7c6110cf112f610a882283d30f6c25e89ce81f739c472481e903ca0ea400680fa9cef0f9c73b89f29f570f9c7d54e3f9c7e06627d3c65d09353e8630c86789cff00cc0238e7f00c91d9615d85eb034e09fa025c04b009a1d927c1c33906d93dfe15f88d89e4f0afc2f0827a8ed30f843b4483d907e20f401842d1858a1aec1684e73846e39cc04c4eb18bba1832638cfa709611386188836e819737e40658d0b1aa23e0c2708e0509a6055475844e19f5a3f146fc80cb1a1635447c18fd91efe32dc1f6846b0f1613840a38c711bde3e84758c3f50f221e3c380870b1e4d31c61ca8883811a0e0c3c740cb9aa237e47c18fd91f5a31bc63883cd1fca11c409a80cb028e05544d68e05005a02fc7588a16819737e47c18fd91aa2032c6e088830e261c2c347878f042a08cc7ee8fd307e93f966fc8f831aa2032c6e08d7f02963f946f181fb1b3e3f9e10a81c71da93f966fc8f831aa235fc0a580cb1b823f8e1a882151fc302a47efced304653f7623583cd06b60d447068de30cba138409c849a9fb7134c6dbcdb707e93f667ec8e009e0b08547824fd99bf2032c6e08fbf0f1e1c2c7ec88831aa13f666fc8fbf1efe32dc6a881551c0a1e3c38580cb1b823ad43fd8dee9faf132c2624f059e0a02327eac231055a08ca7e9c4d31c093f460c28e5e90270f6c02381cb10253f3e33085c29f9b109428e82a29eff032c6e08d51008e3dfa7e3c9f704323f1a7bfcdf907b61fd47bf8d511f9a37e27afcf5f0fe93f361ed8f5f8e163d7a7b5c3e51ed53f2e10a8fc98fea3f1e76982309f8b032c2d64fc38e161e3c7e0c39b07e53efe26c83f49f7b0f042cf4f198a963c6237ec6fd07ed3ee615e82789f671e4c0dc80e700cd3eb62d480cb819637e47d68fb294130fa45044fab9f56029a7dac4211ef93ece1cd8cb69f5b37e46a883db1f5a37e41fa8df909a6381475a808d1bdd3eb67d680cb072637e412780ad007e021c02b83951bdd08f62098390819737e47c183f3019632dc7d88d50819708f47da8d0b1f7a378c7dc8fb31bf23efc700813503e235fc6cf82cf007a09cc034870d0f220fdc26e8e0d0b4a0e7c7058def1d563542034c0bd00d21c743b880cb01ea05b417a4fbf9bf23ed46858fbd0b921e443a080ad04a607c46cf8fbf0b4a382c4f98d509f7f11f46f18e0d0cde0d544a7423d9f6a342c0568fbd1bc63ee4129823d14e229bc1aa8d511c1a08742d28e0a8f9b1f342444fbd9f6a07d46854fb99f6a3ee46854fbb893a10f424d4fb983ea3dea7dacdf90cf63b5c38083d90f22382c1fb85a509ba3832778cef107dd3ece6fc8fb31f7235441ed83f31aa21e4c0dc8fb49f7337e46a883db1f713ede025815101493ece7d98df9049e2b9426e8e0d0b4a382c1ec8fb71f733b5c6854fb7953e07c40fa8d9f06e6378c0e48ae704e632dc29b8ac501162bb451bc5e104f9018e51b80629f6b02b47d78cb69f6737e47d98d0b099636dc1fb4fb3899637e41fb878f0efe3ecc65b824f007e02b4043808b153e011402b8d511bde0f6c1c28531089a2bb27d9c4cb1bf235441fb8fb18f2606e47d7c0471b0d3eb66db8d0a9f571c4c3ed85889f53015c1c644ed89da147a7d3c7c10e2a02927d2c39b1f470f6c02383f30dfa0192409c39b07e61bf44094ed99db21e4a7d0c4d31d6a38124dcc70b13711c8e3918f9f8e8e07aa7cec3cd026a00827cdc12d12193e6628185010b853e5e79589ee9f2b1334482c3d707e911ee1ec83f485ab024423d82d512090e0e1f083829acf202c33c4769809e1c2c3bf8d67014d0eae2a482cf07561da4390874701f600347914f9386a208da51dc4611475262609684cf08b626227c8c54907ea3cce38b85629d7b116c3d5870b099e392c0aa80451d790e0e3bf870b009e0e0c05284131e653e3e1d285628f930ddc3e44e6d9cda0262772c3cb1dc93e3606987e68ceb184433a4f8b85561812726c0591c993e2601c809505ae3d12781c1351e053e1e14e81de9f0b01ec16380ee9f070f6c6a84f8189ba0fda789c04707b6018c0dc8f129eff0e6c6fc4f7d88d60fa425f4ef9823a203a5d2c04707b63be40314b458fda114258bc07d01712c5604e820896232d1458880c501862e92588cb15162126961bb89a4962b2c540648b169ef704946f14f79824a0602161c2c306d93dde0d6820494f729ec53a853714d924164828108804300fc0514015802a00827bace7103c93dce128836e9ee3052c07a402b805606b27b7c3e107052d165888b41018e2d127b6c3db07e13dae0ac89ca9ed304bc04d4ae98a522ba27b3c6630cc214127b2c5cb0c093d8e24685e50cc93d8669984fd1aa13d6e0238a3700c92d9e0ac82cf16cd036605e80391eb603ea06ac0d901aa00c27a5c3db014d3d267a48f4b19613d7e3c783f2901f392438583e5101d3d7639087949eb71c84382809a9eb317f42fd859e9eaf18445e186471eab1f644044f53894a1f9a7a8c70b1e9f0f6c0544b7f89fa2dfa7a6c04f07c202aa7a5c3991bd13d261ca839b195d3cee1ed83f29e6f3cec79b4f4787860ec42d0857c900710144014f4587aa0fca7a1c5fd0bf6) (ReplayFast.packedGroup 6 0xd962d2836521831a0c27186dc942709ac1368377142542e609a90b8a17f00d40738ba587362e9285ec147169311dc0854b4396920bac5a14077826e42e2036c06d00ee1e32323c5d30c8d42ee05e8a32a17311c480c50b7813a02d279ac00b1e6942d60888d70a1671c9c0bd503b825a40ea4d0c0610a722682858c4ef0a4142be2f585c2a00705ec80187ab0e4d41b61cd906c8933049c683441f886a126205fc41f017d2cf62718b3ca15b18ec1aa86aa880718b448a40bf817e100a3eac7d50f9d419e15e906688d3173c2344a57817a295a3b9c12504e618e43b9508b88c204544a54773a1161dcc2b44a4b949628fa81dc6410915277e2f38280869f0d3c4ef4f33a07639ea1f7c54909fa3ccc1f750ab823a00ec04d49919322241281dd03b0e4a1f02806c4dd07e93d16806867a93a73d1477189d2a1533a3404250a7872a3e22263c4fd0246131a391c46302320b3c0c2854b0e4624820ccc2730331429601c803d19d138fe39987288f8f04bc1398e3f01351c5e38b8e308a7b14f43e387928efb1df407a4bf997f22fdc15150a3875212ca850c6dd08921b620afc33901ae057a7e7c1231f11131e2a184c68ca319447e7482d89b220b270ac4db1c29427e80a8ddca13b3cac04b4c41825631025e6cbcd178e14c45c140f981ea03e40068cc7875207aa201c40d080529de23586f2947729b42968a769003052c4008a3a998b052c0544cc3998e330c2688cc4a1370f940315099829628ea84bc1551d85425619d859aa12704a46ee42f78c5a0bda80fc267203d42462718a4292fb025c38087910dfe1c2c1ed897d139605bc7b6508f900e19e2846c2cf1e46003407a508b8c720d5417b508987ca1d9a843c86d035942162f5827ca10718dc2b04063808e018a711c74103cd25f6455897d1c4542062fc85fb0dbd41fe1ed8edc9f9b0fac37086dd0c161a14726838b1f9a0e3283ece4d0f91162e338858a8fff1ffc04b4a63812e1c1c37f87470e16298c75b507b859e047407d8a528b17143c2c5468b881e1a2a4a5c637129517ce2f985f50b09264608889909fe7133c7f95079836e0c824c3c323130d1d8e09886370ec541de1ad81809dcf138c7735075837a1492839c42708a141c6238810aa0df178c285506b87b241aa836c3d91dad407e15c82a287c70f8c80f4f19859e3c62835c5430b0d41a610b854b030a27ea090c641024212227fbcff707e5419e7e988d90bce1262414c7170ad10dae19b836a8307060c414501b82264124394871d2035419636a836e8f531cac3a8446988d21ea22e4c7910b91418e28e8390a0c3044c80dc2cf2035417e0c584f2a0af0ddc82b505d8a8615924f3c641025a279a82dc6870c5541661a882170465415e2c98f0ea0ab0fe44c350538fc21fba828c31703593aa614c8ea887bb15241ee504f89b23752826c1a305760c5c13c4b038a6e2c121a6cb050a622c0a0bfc5152061055e1a6815702fa03140bf421383aa073c15142118422084c37241ed859a07b2825c0d7054541260a79044a08f152450d4223867a088a818c54b20614116089890c90ff043c43f50438e72159a820c4c9086a13122c4c2170b111dce3b987d2a07f137c1e6846b0272125a7ebc5430f221f5c23d85890ce23f5a81ec13508e2127281dc14f08c612c281cc8590e9d0eae08983aaa06f0d4408982cf046603ec3a6503586a20b3c5cd503389ca40a2818c2170b0d40be19c8368a05b3ccc4825007879a401a330d029092e1984236502ba0521954236502989361264207846ca04f04a40be502586aa05f27ddc3b9075a3eea08fc461023e1222811c377074220da663c4cd09ae331a76ecedd07e540862fe8390a03f118c3b3501d88c2116c6c4501b88c6053c07c501984da09a4084482d89a620b280bc4d107e1405626e8de6a0270754041490589a62412808c3930f91403e3c88f94a01b134c1eb8f2aa017179c46c50099e5602527d6c5b10b7614227d0c5ff01be0a8a790c2b91f0526761f1899c90bb0e9442e4a578076295a513c3e1144d238608788e09467045451948ff87b623fa73bc21d1ced1f0e1e687c28fd7015c790411788c61faa06cc11701b12efe1cf8bbe9d4b0fa4752459387d2164a78bc34302c5173615585cc970b0c9c7d6449f87c2127a196c32d1f41275e1968f16883b11cc20e411b8236275a587c5e717092c365868ae30d462c3a803c4711349401610e81551ced400e22d84b090bb116c26685811f2a217425950018dce1c3a7ffc5eb0a09091e12385949d2711ac7494eaf809e3aba729c0411ca53ff674680889ff73efc16b89ee9ebb3fbc7ae8e7a9d073a0c7334ff987d20f22767c78f0e161e443a082151d9e1fd23a1c3db0f223efa39ac7350e853fde50287909feb011c7254ff388b6122247dc37911f539ee0878e7a9fe3002c6c34ee9806e3ba2243c7af10b2121c1d485629caf395c37f43dd86ea116c1ee87669dd307247744fef89a60fda7f6ce570f1d3fae1f28ebc9f4707241cd80371f453bbe1ed8eef1dd53c0e1e68f0280cb071402380371aea01927f4c21507b60fcc788879100121d0475b4c7182aa0f94267845b18e13f961ed8eea9aeb1bd438586f70e8235d27eec39513a533860e38ec68b3b085476a4597860e33821ddc59d0776165a211c4230981191e30a86469307)))) (q (q (ReplayFast.packedGroup 6 0x1b41158291050e09a4133837107a6198c03b831f021a026437f870b00be30dc61583db042a331202fc10101321c043c887050e561c1c347807300da08ac26e835b07ee0fd411b818107260f6c0e180e300be02d40458be287a701b41158291050e0dc42db84bd0e0e1c0434787910f1a0f6c1e982b3185613741ad83f7046e14ec29c857117610f4e25e87010f221e341ed83d30aa20fc4036859b0ce230ac38087910e0e1efc34784dd06b61ab41fb853b046d1e361fa8fbf09ba320a2e0c11114b512f6080820301323c340fe8c4087e30a4c036822b05220882117c2151851080e036820306a201cc1158291050e0da405a83f10ae62b72101c07300da08ac1018bfb045e12f46298c1b14b604340888ecb185d12f6020822b05260a4450980b5044212f460d422f80e62fec0368be911561bfc3858c1b07b61fe2080cbfd00e7040403981ff18750406036822b020201cc07b8291050e30ec0fd8369045e0f546278c1f06a208548638fe0845f08ac1498291044209a463f8c2318a60f6c10a8ecf206a3efc61990b918f501ce03681010b8203dc11582930522316460f8221042a26c4389868f040208ac148828704ce0da46278351045e2e640c880728b83040407b806d18de31642a483d5183e061410a90c7009e288a080cbeb11d630ec08082011dd231ba080cc4f00da0d4403688eb0f1a04041158291050e0da414981d9153a071461d410184560a441438369052607642e085b704ce2f9c5f4835102020fc456c85770a15289e0878c3091d701b411580b700da08ac148828703f60da42de85b704d207fc627835115960fc433690b9059e30c2474cb1d013a2a0a458ce45208d225610a8f3e911b031c534478d80da08ac05b43f184d2099c136cac315960bac570426b9da624f2080ca9d03222b0a039c26904ce2abc5cd8b9d173202742bb82e9168501b6622806d00e503de047889480e701cc60f40b180660e6c76e40758f223c943c7407385220a5408080f102b602c4088814b07b6026437f87010e1639244078791014a3b0c00380f708b201cc1f884cb18b21bcc6354073816204040888099111a0f6c0a586ff0e1602940228ec30e021e444078291052a03c40ad826b00e601d41278a9080e717042db826b0082142c1c9826700e62a145478a8103221e32039c26b00e609541288b1304da0fd23c6cc3d0f92310a136c17916d109ae135826d0f1a095447488eb00611e3640e881b0f192236080814b0162044437f8e4907b61c2c052800701ee11640228ec30e021e4440781e917da2fc480883db18ee0fc2080c101009e02c41ed888d0dfe1c2c513488d916202640868eca820302c4446810112fa2f92080c88d01620f6c2e0829305220a54765867b0dfe1c04385879112fa2fb45338045163e058c080889317de10843e48ea509be290c1c98f8117e52c7e58f8fbf17dd299e134826d217925f6019839b12f922c67868c2d03de22c4617488d911a31645338c31163f09a4136907094cf0a4414a8eb502c5289e86380a4911b02c41ed8ffb18d102c60588bfd011e299c446803f1426289c0278c58944f023c01f8a130e160f6c134826d014a392c0a38a2718662d2463e4a2787b61c2c05281471c960dd4618826904da042c22c84770ece1524642488d94ce1c2c51380b107b622345f78047218a272a446c0b117fa289c58f8a6707b616f42db8287052a2fdc09980ef0cda22340238bea911b1c2c134826d014a392c0a3810b08b211dc5f88c55190a152432080e7111a1d9a5fbc0b117ca0e6c5f280471db23f9258fcecb1861299e51386f50f1e299c58f4b2187363f9258fc89317de2a1e023839b1b0d299e5138bfd016216f42db80ad18623b2c08681330cda31a463784d90f5a1c9c13390c7189e05ec320903b018e2b220ccc185007a0662513cbfd016242e46184397872e365244ac03f1425224e1ed8fbe81630a4414a80f102b62ff40fa808f029609a405880ad007e2a1c0f88a13059e30e46298185007a289a058c3db01620b3c62740b1829609a454380b117d2272c386871d1126043c5904893821a02f407a40b182260274590406d988a0a4414a90c900da03c40ad80b117ea052c0fb80f104d22fec167811302762c82058cc1f02220f6c0a580b103ee026437f870b1c92203c76180a5000e03d41678c551d6a314a058c111029607a4148829501e2056c13480b1150e0b3c0fb8be880db43246228bf900da224c44a8c35181e13641ed8f96912b19ec3808791028e09a4136810b08ee22546128f95184d22561ed81551ff63202449c14704d209b45fa8bf702aa042c23b8c0a80db01b45fb8ecd1d9501b6148829504d2099c091867b0dfe1c14385872b1d9a3b2c0ad8c35181e299c4498a6b112a2c7c590889709b20f6c0548ec3014a01b40f1817d186601143b382e30f9207dc22d8c549d970a4414a826904da040c76590189d9b07dc0a24bf9a19230c45fc8c1f17fa31d41ed8039043a152c3ff4bf984da09a4238810b028e02448618c1f17fa3164766867a94cf0a441498295050e2fe409180b101de299c5f24ecd9d9a1bfa864c1f91889431672581472189431e134826d028e052c0aa8c31169231aa85ece4b014a42f45f850c584d209b461a8b49190131de2e082930996137463b842114863a92861c3cb1ae5) (q (ReplayFast.packedGroup 6 0x23642f085b51fa61c6405183af0762068408380c1170601c402b8b448e333f4c38c82bd11b2178436b85b30b6a04348338b4d0206041c00f83b9041216842908bfd151637840948d1e95e700e41f28a628e3304345798718952b0eb41d884c495172bdc57c8a95094a2a2a57cc4a709522be25c6c2bd025e0da25c5c12f057a0cdc1b44b83857a00c47dc804101dd030615e80c096a3016c1f59062969b0434833895695fb12b47c64af795fa2bdc2568a8c8c7718ec4b58de28c7718ec31c8e00825f0af40978aa78bc22362097c2bd154e04bc12e88d901de17ac03e8f3696632d445e6852f0a762e42595cb2b0a5e14ec5984b2b965614c45a64b818bf60cec80f412f84a63ee409781ab15fd2d861bb852296a32f345ed853317292cd65a88b350a662d82097c12f154f2a9c7dc47e58fca2e345e34aa783a621ee15e80ee825f2a9c09782bd058701f4077412f84a604bc0d4cb8314a104be15e88d90b6613d41298b49154e03bc1cf8523052e0b0c28f844b09721b5c341816300e23ee40d481a103e20e4c43d80e300622e2c5c084f5025d2e2e225839f0726419c0868b811716353c6fb8b8f807241fa5c5cb8b1a96429c6a44b8b82aa2a425c0cd091a0a333c5418b9c954f13d479b825d170214e429a8aa697032bb429b8a9e93072cac29b8b5091332e2c5c040c191b216d4060487b9fa60ed41e2887b113212e424e8982913322f429b889897172e2c29585390a6a2e4a5c5cb8b0a5e14cc5c74b8b971614ec5eb4bd997822f542978bd8971b14d45ed4b838a6e247a5a4cbe91c5a2f6257dc48509062782579c48509062bca57acaf515f62e442958b8295f714b429c8bc695eb2e345e0853317a929f627186d685b30af419a88d90b620b6238cca7d15ea120457d412f807219ec3818719169204c40978dde97fb10e41c68426845306dc11446198c32201c10b8f1a97f70e540468ee31edd2fe60a5880f21652c7e1ed87290e4e3cbc3858b1e966f0f9459b4bf782aa426a5dac04f072a2ed47ee4bf582aa2b2a5f9c3d91f7d266673887cb1c791f2626f846b08421f243798f7d00b301644cc419b806e01820cac19b000a06525f8c71d0e8242325f7cf4d1c8a07925f6cd93059e357a2b3c7af10b2159a5f4cbe9171a14a45c84be98a6e14c45ea4be7852e0a240ec4be582b23d6a3a4c7490f6d2f8e1ed88011fc92f8626c88c497bb0f940958b36976f013c5ce4bb59dc63cea38bc71708f50aee15d81a30d21103e2078e929763022c04380551d192a160db8a84957f0ce40b14aad957e2f745568bb6973b3fb47f74b9b9c963bcc4824b998396071c650471b829e1c6a55fc671157d191e175864688f3024480341d787ce075a0c5c501031502fe23c80be96d3035c78b4069824a01a25a4c0191d152d0e1e18e9e8c47188c1e44b379d7a31c437f8f0a963f2174054476787ca1c2c3b3800b1c951c6e73d84d3021e039c38d4b1d88ba396a589c171046520063c888010f1d062e0c584f38a3613ca2e4c7010b9126e678489b90f1d2c261238220959f0d6c6f34acb87ce3aea1a2c591068a1a32563c019003e021a55fcbdd155a2afa114c34304512ab634e8aac957f1a545da4aad8d462f82542c3431f410dae11f82c106d52a0e681804f199d090e1218f1c9503049c7314a6f82460ffe1ff867a922b196448a4a6788da3b92531c21514c5284e23b809106ee3fe2400c71d0e1620024f3c54312bd278e26c8fbf0f221ebc42c89e6917308545059039117124de59b809d155113c60dd84f10a4523fe0a58ec28acf278c2b348eb8d2a2b82279c55309e5234e1f688d28803136c83b40dd8802037406047fd89ca3e9a3a4c7250e9224da3d0c05f18c11e3601d907e8eb708543d046ad83923d022dcc0051cbd12f61ed89b487e307cc28443d3808e3d7a155c55107963c3a14ac1c704610a46023822f873639aa101c2310d1e1e5c7e040779cbe085c036c73f0461017e60f806d042a017a039c7910f1e1c0438588fe80bf01cc036822b00be02d414982910442081c0c7820905c2099c5558ab900ee080c349822f15661b3c3648abb157a171c15585cd0eb21fc4302422f85c201b41158073016a09a4556826715560a1c26c84d3045e2abc189830f157a2afc3238f55065908be3a6870b0e9e1c04039817702e202647a78bf4840701dc3a7870100da08ac1498291044201cc05a828706e22abc101807300da0d6c0bb8099181901de036822b00e602d4149829104422ae403b806d0456017c2d6420380da0d6c02f806d190e30ac080c3db1d9e0fd203bc06d0456017c03980b505260a441108267155608241708207031e2ae411985a90afe09a455683230d2601dc55986bd0d9e1b2455f8abb157a184433b85cd0eb6202a03bc6930afe01b41158073016a09a4556823306460b841338aab05220a540bb84d9020229bc0b1831d0d062af455f85d31ead017e039806d04560fc402f80770e0e1a3c05a820304622ae42b885b9156a14b455b4203842e08ba080c23302e22a0a03bc1010406026478684bd022201dc0fe8c2c80bf01b4039855d04060b841f8805f0d26196c2d083d30afe0404115826904ce02d45678ac715722c1c0fe86150ba6304c3228f0d0ffa1c0440387911e3624145848683184d0f4e11580b5042a2ae202fc1010406) (ReplayFast.packedGroup 6 0x34e2ef8bb90bc22e9c28e8b6d0c0e11345de843b1776034c0648b531fb21e942fb8263047e2e8419782a9050a06bc18442a985520c261848b868a3b181c30485e1174e177c5dc8bc5175a0ce4064851d16a52f162ef8bb9179e035c2ed8bd10bc22e9c2ee8bc5054e23cc0c88b871f0a2bc25e7c43b17760fe42ed8bd1089a2ef423f85c517971d7c3ce840a81a7033c0698b1908762eea11fc337058a286c2d985dd17962e1c11f837097972f142968bcf1e3e2f2a283c4930a0d0b6e07f833f05b52f3618284e083630b040d84bc78582092c1b44b9385720c2c1b44b8d88d6126a5b1c6d51ee5219672683908e770324062886484bb097435f8b630e7608042d64b8b8246043c66e438b8bea06d41c54b838fe63e2a5c0c53714552d8e35f8f7296bf1ddc81741bd8b2a06f42cd4b5d80763da25acc4f10a460dec018480187b620041fa4b5593ee08641f38e9a94c70d440948e7283cf08545318549000a00040f38e450fe92d3610a81551da924460db8910969700ec59ac3db21392cb61cf851b1f5119867958f0c881b40a4330840d0ca10e262ff85fd07112cae146828902c5191e350847f0c8d2c9e15c82c103592c96324865311f52c8e29b89ae962f0e6c73e4b0181b62ff257ec3db014a3bcc7f24ad189b242fa564c4cd08b63bc2563c47702092a9e07380351e25229e2a183db043a1ffc0028001114e3ada54ace310f961f4c38587091cce000404b4a7f8966083c338859a93a70e544e94a6b838a3f1a3dccec31de6023228ec31106d90e360e58fa483af072c7e3405b80b614741c6406d80da3f42025c2190f961f4c261804b0f721d543cb81d704661a7c23d4a3b80ae0e7c729495f8a92257a26bc4d707ed16e62dc8096819b172c57e80cd0c09286e16282b292230d0c82548f38ba60bc413a430d861a3c82472c3171c4d2036256833315fa273c3d2880c91b317847bf44e181fe0b4a15fc5e1057e09fa184c24b09c10b6e18482da917b0e6c78443f187e215f218ac54307ce0c5245cc21d00761ffa07bcc0101ee31e232bc4e30cad185e0278fdc8be708641f38fc88957011c7e4404b87b2150c3e587b90be61f4c3aa870b0432075c73380a904663f541938f350956012c30b8d66916b0d4c11948b180be31e2453ce451e9521ee02f8c009087085472a90390461210602f8c468d1b1d0450d45b59dc239522adc8430a52213a293c52f146912e656482e315a1126610a88b10ff50e2e19780cf05490d9e2cc868c85b30de41d7849b0821069e31588fa833f048c24c41438a9222e2060c0c11c0104be36a85ac818313f46cd409f878a0efc018401f8616007a03cc8e509cd01be64581c919c9007e15e812f003e0a5c1b4406b89520ccc4e7401f857a2a9c0a1801f018201ac09d812f013e0af40ed836700f201bc04081a7033e02840d08535117e22f401841a1916a210401840a1914e22a4018409f803e01ac09d8143025e42140508527162e29ea038c3b71f7901ae00f80c1025e3f4c047809f079a01ac587827d10f60dbc2da85e11f7213947498e79077e01c40d08b8280e3015c038907280d7027c00f80c1079a01aa104c5391665040e5958b348143028429c8d3e81432d7429d8b2e813f0af400f813f01823ee446c80ef0b6617842f5806b075e028402181a3013e021c02b838a8143010c0478071034200c2035c2bd01de23642f585e10b663ee4021808f0346028c0d0807d00d62e0c1bb838a803f050c5c68339170204bc16c8fd3003e0ecc1e1810702162c3c13e887b06de16c42d985e10bd63ee473c81450346389c0ff8ac70ab6112c21c87e90dae2a2c51d8de0803f2e3419c812f05b23f4c00f83b1020e0dbc05081451dca082200fc143171a0ce45c0812f1fa60d2c071801f161e09f443d836f0b6617842f58fb909721b5c0818145034629ac0ff8de30b5224444798b4c9223157448885a91bc223ce1f688f29223377426689111f2929ae081804114d6015c1cf8e27010d29ce0808d4c94d70e2c03e843903fe11545458a3b947637fc32080ca94772c045858537126d12e60978fb904fa17ac2f0836f0daa2a521c5c5231131040e2388494803f04bc00f906502060af45c6833911b217ac2f08143170212e451d8f8514d60e2c2548b23164e14d45924a6b96c62d4c29a8b5e947729cc53584a914fd260e2698df489730b645c68339020e0af446c85eb0bc23ee4238861f0286068c25c40e181c20cb2293c983169512e61c58dff09b237da081c2d9171a0ce408382bd11b217ac2d98fb90972050c097810303460dbc0778f4700fa0e7c2938a3b14e90e2e5ac8b550a6e2cb2081c2d9171a0ce415e812f01de040c00c807d0146082200fcb8b05b22e3419c81070772040c00f82bd11b217ac2f085b309722e04097859b06de1b5c22584350716149c3f2c7e517b1050e0a18fb897230f3c2be4143857a3afc097814306de1b543698a958346112c79b47198e3204b40898d7a8e33377c08a8d70828704bc1b78b8d06722e0416c84b9057a3ee40778041021a419c0a1871900d62a5405a8fb903fe049c0928b4d9b6a37846a28de31bba2be6269810095ef13340804a95821a3ee430f80c1034200c41db83bf09891c667dc82bd01de010408690670e32187c54a80a312ad1c667dc82bd01de010408690670286))) (q (q (ReplayFast.packedGroup 6 0xddc5158165122d09761bd837702ca163449189270d2a24aa069c1db047201e41bd837704ba147c0b285231e3e16344a9828b052e1d8415980d306e226cc48189a3136e14e434b89930892267a069c86d003600bc0d6807909fe034c51c8941045a36340c8896c81a701e43528699145228f4224853901a513fe493869912550d9e1bb8db51bb6364c6ee81c7072a30bc483425d83b615cc436807112c201e4524825d149a1a5c1b3425d80e229240ed84ff134e097442344ff90da258403c86a506cf2864226843f1102031c4f441db80e208e41bd837714820594291828b052e16dc0d484ff06e226aa038c0710ab6221c3e280710ab6221c1f8850f047228c452889ab058215dc03c83c1076e29540d286951f5a076c52c8297036e0d9a1f8c3f114a1221e2db82c51355156e0388079110e156c4798a31123e15dc2998a55139a1a942248a1c91e714b448f488780e213fc3e2c52914a113fe27f8a508ab70b242db44ff869601e43008c0d0aee28c2274c5fb0c3623ea12cc9af0a52268a038c55b186e15c4287823900f215cc0fe82590a5228e435185ab00e2268a12ccc370ae20964293824b109d096612c8c370ab6068c0fe85730ae201e41bb84e91472257435282f1142a376c6ee8449072a2712274cc370c1a171412c855b034615cc0c785710aba01e4017801b004600b429584e909fe1f1420288870496112442986a51079221e443894d05a30a9c47942598a1e30dc2ad81fd047216ac03881a30ae226bc4d1852b05a101c61b5825900e10b4611c83c1076e18342ef8c3b05a20dac2cf4c3b9292264c4cb80c7089e21aa443ca390a5627522adc239186e07742b88c3b0a4e01fc2ad4527910e149c4e248878a56221a61dc239186e15c416481db052e090c30685df0b6226a4436850f00f20ebc2d58071077a3a4c61d8c3d188230e42268c1314293106295894d018e21bc2268c13138530f64dd852b13c930ee30685df10da077403f8081102a20ac06388389873257443ec87d13c930de2b88c370a5a14c42998a35138a21b4221895d13ca113c43ec0c710f930de48b852b0a52241c491844310da30d647e8c2f9216113c6174c33818e2222617c0c710bd30b6298853313a130ae23f88b284970ddc03f83a08473092c2b882389853309c4934bdb97b620823c6c5dd0a1108e6125837706f608e428f80790f1a28ac129824f0ae6269c48d8a83149214e435289c9089228623c6c24b047207e40f98255049e30a43c68533122d30a600d802306ee14ac294852d120e248c1d08c25889e020a443c52913a1092e1e083af049615f44438a310a5214b45288b6d8cd6247a443c23906f60ddc28f8a40849701e411c837706f6147c5b685770bba3034125886994a229041f8c531123d08e611c83b70782168c7a183af06f60ddc14385b70516182429188fb0b2a186c1f845b787820ebc3b082b30bba15f2143c2870b6e0aca11cc3b70b4621a428783c10b3229442988239123d21a60fb87a1076e0f042d18f4300f20dec1bb8a4102ca148c0d4828b052e06f4518886906da3032434c3c1075e0dec01483b712de186c443478d86ee21a461285151b2e37a43c68d48984b37ec6a9878d1b412a0e6128a4890d30ddc6678d031a1a2a0c4344c2792061a8c4914c25948a1a8c4d34c23949214cc4934c1f8a62272260dc3a11e92264c4e886a313a9304e26d84dd1be9303e1678c9a981b295452886a3135525664ac869f12e1302e0aa8e3880f30ddc03c8df297d30f840f3491197e21c3203cc0791a1e37f41ca8dfd12223e225edc531109d2f661df83b72081244603c81231a1d13860b28902861b2524175897480f32f6c6e281f917b637140f8807884f7052c3dc407997b637140fa807917b6371412a809d17b222ea03ccbdb1b8a0ebc00d80a303ea379c03c84e104f620bc419830d122220ac75982eb0cde214a03ccbdb1b8a07d46f3881d00f220bc6058be91065302e0b682e3181501e640e8bdb1b8a0ebc00d81f51bce028c1a08be9106605b403c8c0b902a3ee44154be984a6212a03cc81d077e00bc00d8023076e00b40b8816d05e220f440a8853092201e213dc3af0036028c270882f05ce0b8c429882b0cde09ec09a877697b708ac5ed820117d12f6e11585ad17b51f462fe829b053e17ec3e84c01875e006c18880a297d30dbc6f38351106602745ec88a497b72fa41008bda97d32f6c7068be91aa92ff626c880097d30ddc6f981fb0932368a5edc22b1bce0dbc1a889aa97b304946f34bd786ee3d248114bd18bc614125e7c78f0e162f2610e8f4e978b024423890c2977b39644864a79854a051453c4bbb87ae405a152c12505492ee628a8e02975b11d47cc441d8d1610725d3cdc3042a354a228c5f908a12e860918bfe970f072c55244ef8a461494277868907da166a5b6c50903e61412290c2970d0a14825a9c057037e148a008c3e508b6004258cc5f30432000473a4a1b9cae19ea488c7771f051e962b986c30cdd0b1e16389108a3b186c2ed86af0ccd0a0e2528807044e273c1418f52865f1a543088bc8864b0cdc12288f08613177428242df92821a8c49f42a58246049c68040cf819e0c9415242a98b8e1a8430242858d8e286a11fc0ff05bd034e2f08ba701a62c642ef80c71771034e2268bbd0a3a2db406981711759) (ReplayFast.packedGroup 6 0x1134442440584de173c10580790d4a047c23e81a100e2032c31788a511fa244c131848f0866242c48785f707f2102c3cd879f0fc2101427c82d084df082c08f81a100e201e413785cd0a1628e44ae86a5142a123c226887c8b9b0dcc51c86a3146909be1bd849104de41bc218ca150d4e28d2137c37b06f217e42858a150d3e31dc51e420b80e209bc1b9825306f60ddc4d184310b9a26cc105890302ca26a412c89a68417094c4d185cd1366068418e8253164609bc12985cd1366068408f8491133e17ac4a4819100e2176c333862112ea006c1058bed013a3aca2f5c25300e201e42f38f270cce26bc30d869b136d173621882530b9a26bc2f5826f023e0684038824f0c6a04e4103463584de068412980711c4a20ca2e6c25300e210c406580790c7209bc08f81a10b9a229448145cd86ee18d460d85cd1b2d18d66c98f27032225222e6c1370272306c85283fb9abe33a47218d3284df10c41378071137909be129826f134617344d783fb034617ae29b890287f7268c1bd802f00360ddc0d6816507f517362e6826f023e0efc1d7802f003617ac24a85df1efe18340d645eb84a6047c0d0848f132e21b42268949018e21aa2e6c26f023e06841298491133e26ac12989a3005e006c2e689af0cd6421a2e6c25300f21a6c4db830f07f714a44d3426f823e01c41bd826f17a2094c038807906f60fec1848c0c87f7094c0c7807100f226cc06586350c7211f41df83af06f6141474085eb0bba265c24a8949135e132c34a85cd136e1d7c187879d09be269c2058de11bba14bc1fd83f91e2909be03881ef0b5a10c208fc1a104a601c408f875704de26ca3abc25300e201e43ab83731346030431b80cb1355306e0c8831712911d5e3ab807900e218b41298c0d135e1a544db830f134e14c46148c1b0b591d5e038837b061201e403884310c7600bc00d86ef20a110c612989aa823f06840388079023e18ec18b8757086207bc600c35b1d111d5e03c80710d4618b41298c0d0eae3a2412a884e8eaf0d6c03c443180f201c460087570d4a0dec1bb850b0862287451889650866281c0c8891f089227340b2898c9803367c31b8d9a931b0dfc520475786ee37bc31b8dea886301c428580790d4a032c31b8d9b114a030450a891700e2006c01185d9089a07240418cb2823f0684038826f08620684129807100f230dc6068a5d019631ec63f8c01031e00bc00d83550b6e0c5c18281fb20a225b44c684f50b9a0c8c2b487570f9e1db43d9835b1b7a33cc244811f1d2131fe52e837b06ee06940b28c7d947214a45414c1b86ee074c60d4c7b80f2094c606807110a6098604e826098e3303418b835b06aa36d4600c25510a510c60d084311152300418b8f26980322a44b68c710c1a01c42858a390bbe30041bd8377089e05944ea8c798a562922638c96d00e2142c51c89270322366c6388079089a136c5124c7186f23004623c5df0821300644780c713e9142e1bd850a915301c41bd8309005e006c43681ad14aa22961278c468a171774285489786f61412218c071034209be18e866e8343094c0388079114a30040d088bf04de1a9434f88c3118e176c30d866484df068445f826f10da2272137c8b3034222fc60083790862216c13788c30bb6104444b426f84de068445f8c0104a62294038807906f60de431686990c76231c18f8e8f0bbe225e06388ac8863068422688be8343300412988a500f200bc00d8023005a1a8c353869d118622cc46388bb0d66186c2188897034205b442d844b0a6a22a2600c253114a01e41df837b06f200b46008c71117e1a9c34e88b3118e17ec359861b0f42041444b865111f6259c2f388a1113a0b8c6b8814b1a8131c612988a5180201c403c837b06f217e463888b30d3e231c63bc7a10ca21472638c253114a30042fc837b06f2123422688ad10b61e8432888d9018e2272600c079077e0ebc24d88c3093a1a8c21f88be86270cdc84a425384a60c44189825318020efc01682fb02122e2c40c4c6f89760f1a129cc6f04a60dba187c37b06ee0c3a5edcbdb108d31be42583139ee60c441894c6b924e275429c8a38835306a45184c5392a624ea623c0710b590c4e03883130bb222ea189c07104a20c4c1858c470bb229544b28c5318ab030c4424c5380f2113472e8a5106761a5452c4c47805a0efc17d81090626094403883af093631161bb8b8b024e07ec6cd8dbd1a9a37ac24c8e00988717942084845925a218406389328b1f0dec1bb858f108931060798d70987b30ec532869f144930ee3528699145130de35286a714b9076e0ed8a5d0d4e2892617c3c1075e0dec2be81fd0f192e9e530869914b9254e5d38887843a085c69c474b9b7a08546a645b786aa0d6c6da44e18d42267a0edc6a30d4a2882038c1db0ae601c21b8c9c902ca241a187c58d0a3d0976145874a84730dec1bb8a4d02ca24aa069c37b06ee13844d3407181a6076c038823900f20dec1bb825d061e147c291858d0b6e0dc429b8a390d2a28f21b8c297051601e452e8a610d320dc44d747c58a7214ec51a45b78ae2076a2adc78f0efe127c69c430f80f229145418a490a761a5435089c9149a286419d844b087a22044f48371018e0ae44b0425d81a6076c038823900f209745228a831492246c34a82c1061e293212ec37b06ee097428f44ff86f6)) (q (ReplayFast.packedGroup 6 0x68606285db023e043403883c1075e0edc337866505aa106c0fa8c44832303144368253034206444a489b3018a047c086807100f20dec1bc81b50c760c7c74785df04f9068606285db050e13a20c8c0c5023e043403883bf075e0644223849d041606840658e01090a27b2105c11f03b703cc0628191088e25b406489f48323064408f810d018a03cc0da80710342032c62a8964836b0efc1d7849b087e12720d0c079023e0bcc038896b033e07d46004191823e05cc44740f390da031608f825300f206d40628c0d060e00b408683bf0605031613f811f036a082c4c581db005a04341df810900f2068435988ef01e630c427480c50bce0642105c27f03b60c2410582670bce13a2184c079005a047c08683bf036a04241298c0d060e2e2a13fc1db005a047c08683bf036a0424129807100f20dec4d7827f181a26cc065830f0c6e1a84541899f080a23541a384bb077a16c4282825884ff094c4d781db023e0af427485e3134614dc29480d283b700b408f810d077e06d4084825303b626ac183841b04a6076c1848949135e01e44db869504fe26ca184c07904a6076c4d58307135e26dc34a831713650c1e08f810d00e20ebc00d85d90145076e03c8253060e00b408f810d077e06d4084831b03b61a744c78a590f420c2418c826f111623d218cc37b06f219447b385fd147a14a45264309841601e4016811f021a0efc0da81090612106a0edc0790636094c183811f03b6031418c819186f2310c0c840c5818a047a0edc11f00e219bc062c0c5091a06420dac11f04a601c403c81db060e0d1418d8621036a3d8c1058190868b01e412981db060e047c03889af136e1a544d98621036a3d8c13e8948860f14744b141db84a601e41bd83791d1e0d1418381db135e13844d94307823e043403883bf075e179424b83070cdd0d1608f810d068a38ca202c975021a0efc1d780f31af612740b3844110d50d161df802d021231bc082431b974e1a8c34e8a64861304341d7801b01460c641844317805a047c08683bf00e206d4181c10917150b7e2fd861b0f4223ea13fc07904a6047c15e827f136e1a6c4cf848d04f90af608683bf2032289a13fc61b0bf623ec2f2827d8192265a105c07906f60de434e820b0bca1044246851d0bf6186c3d0868a8417047c0868071077e00b4105866f033e07d418381091889082e08f810d077e0ebc24b820b021a0efc01681cd0d6604144b3826104de2514064897a84df0b946204261919e032446d420b86f60de40e685fb0f4219420e6c9f9019225c2062c079023e094c4d781a1091a27c40e680c5111107362f3826706f60de415e827d04fe19440fd8ba0836b179c31083030ccd068628e85fb0c361e8447d85e50bce06464f880c912d1047e13782610322063c105825300e201e41bd811f0a0a16c42f18c0d034225a452e8ba7054e0b4418783450eba2a0c16f873d036a069461441b5836a0ddc11681cd185a01741d041a180e201e41308253023e0dec28285e3181a082c35185d910a5047e13782610322082c08f81a104a601e41bd802f00360ddc0d68165062e1a8c63e86a706f60ddc0b284910bd610c218bc26f032200bc00d81ad04c2082c08f81a100f20c5c248831d14421d5c31743178322006c137802f035a0984129807100f21bbc606426f84c2082c08f81a104a601c403c826f181a0c6c61483170d462e9c1878a8307f614b451a43fb86f63ffa18bc07904c2094c03881a1023e0c5c105431b83460642184c2550b6d09860c88071005e006c1309087057f0dec184426190da01e415f820b03862db47588191031e047c23e81a111521a9413042bf857e082c3ab8078857f0afc0d0819100e20dec017801b0612414215fc19103de01c42d68eb1041601e40d085bd032221b445486a5031e047c23e826192ca287451885d705a2123c219875f13da281c3ce850c8323064415f81910416047c0d0825300e201e413086a3062f31c4137c07909220c6c13742618322082c08f81a100e201e418b8261092209be2f389c10a39098603c807104a630340d08261109d0646105811f0342094c038807904de101427c8c0d01961e7c52e89690c720fec6c981910eae30a21fdc377026e04e48528635184e06441fd8d968f3f101427c81a100f2082c3518c7a8c6b093c10344f9880a082c08f81a100f2124427c8a1d0c5f1a9c52844f980f2082c20281a1023e124428e85fb04de0dec1bc87a10ca218bc35389690c6a064427c8757849e16da31ac3551b2518be510862f0a6e244a317c37b06ee05942f5c5291431147628e8a290d3a288228ec6a70d3e298227cc9130d4e248a202c20b023e06840388079080a12442ed84f90b7a147430689130d3e24aa2e6ca590d3e28722dec5f9023e0dec1bc850b850e194227cc4050bb6068408f849104de082c038807909f216f418e866689f3176c2fc837b06f2194447d851d0c4225640c88d9305c6260434f898e880b09bc27a840509f231ac27c89d506f60ddc0b28c7889f3047c1df83af0886112424a440584de082c08f81a100f20efc1d7840509f2142c61d84950a5a14e418784431391142e03881a10892142c13088368a1714e413744f98b9e1a9423e8965143a10cc0c8848f140e0b444f683f91795101610580790d4a047c0d0840512ca287424789ed018e) (ReplayFast.packedGroup 6 0x1c434989bf094a089c40587f31f16149c3b2894c844f184403886930102121411386751262235c2bf822882db05b44e64227866612b44e7416d82da241c14189d1056a01c434986d50d921af44c989d513b20c9c2e386050fee1dec74389c504b2089a0b6c16d13a20a0e367807082db01c40e180f301021a4c36a86c90d7a264c4ea89d90562171c30883270c0a1fbc4038b850cee12142bf89310452235c25689bf086a05b4437425980e21b544c9822d1262163c60f422786ba0bc44a6857107f502060408070819f26bc12c89a30a6e034a066c37b0dd9020606680810d92212a066c283106600bc00d8023005a20f4066808105be1a9c16340cd819e0204197849310720dec1bc80790caa192c113882b054e0a3c171882f04d20b6c74785c3103a215c2ff85f910760334427428f8102033c32586550cba0a3a197c0cf01020efc1d78819092e179427c80790cba192c113882b05de0a3e3d08444844f0204067864b0caa19741bd837904ce170c147900a81c3129450340cf8102006c1d784a701460c7414183bf005e0de401183b7005a0ddc419883d109615cc3d2851d109e1a4c35885f1065e20ac07082631f16188416d85970fde141c40e84c5104e089c41c8fd9019e20ec40a84390fd90cbe253884b01020ebc00d80a30a3a1ac442b828310660c743d2884f0d2615cc017802d004620f42f38b0f065e19b440a88390c1e160c516415f86723e2c30285cb12a10386017801b004600b441e884f10ae20bc0af882b01c23e2a2c1c3270fde201c0af86788a3b0c7450744f985be20fa253c4a701020c740a244a7850600bc00d8023005a20cc40c817710790b7e141883301021a7c16f8856888b00bc016801b004620f404083bf06f60de41db84e90b86215c428815f1bc10e2e4cd84a5136d0dc6147829b06d10ce62f2832f86f2124c20842fd86f60ddc218851e858f176c427428380e20204365884a82bf13e425340ed94b2160c52040c9853e0a4c592408181022084425808117ae006c0118083010e112c227807101921b6c1878bda8193020400d802317ae020c043843901d603b4227844b10a601c4349884b07161afc00f82c7088a0dc41df83b7097e0ad430287ef0fe21db43ec815f01922554141897082bf0efc1db84bf13fa28a440688e30672057c1b480f105c2275c197898101fe22ca064c0c90c8e14744bf88af066a0bf4478451d844e3f6414188f5131e231c07f815e888b020400d802317ae020c043844510710c2651a8531145509d6481892712460dfc15885290c0a245c3f8837307f61d640c788fd061209d2286c9410b1e2922285c9230a52245a27cc4a1094a037c41d44e187820ebc75f857c86e30dc442743098612249a25dca3912ba0bc44d144a789522072218c3c1003600a401183b7005a0ddc0de8b590b290dc6040837086330dec1bc8267215d0c3618c830c880b17e42fd86d884a72214129896487672944520852914610ec61bd8b608103212c0408852851b0a347c340df86f20ddc06f842686ff0dec2e285c70b9e141451a42b7856e1812163c5d30b8e25a2040c2c7010210c41d9843110660b1c0408815087a20e40b98819018e413441542c787620dec1bb81650f4219c41e0801b00460edc1bb8847106e2f5c042840506fe0b1c2cf88270b0612366f883951bf50dfe423867106f2008c1db8377103a2f64580883b06fe12b46f644058bf21012218c07106f60ddc0b286d1091a10c2247c52709fe272429a8a44891b01c436a86d105820ec4308869306f60ddc0b287a1071600bc00d8023005a0204423884f107a205415b82a90fde201c0358485103a209c19c8a85107612941968175105e0da417e8818890b160c78d43b180e20ec4038837b06ee059442b86b70d7a0ecc218808186ee02021d9c02f0036008c01683b2810302041d04431908e20dc202c52f109d0ece419883d02f220521d8c6bf10ad0c1e0d2830687170e2c127884a87170e2c427837197ae006c0118370871701c4425860106f60ddc2d2851f17b50dc66128086868b035c55f431b894e284218cc2f105ce251218bc32305ce0d72184c8fd05e2240a183c37b0f190c0e01e87c683430cec0d042838d2e0a0a124c24913b501ae34b806a85f30fac59642bf89be29da114c24104510a162ed828480b70fac02d42bda1023f32143c4cf200509fe1d8902a84fb00e43b1426f87662d0a130c37b06ee0592129c0c713d9082e297891a83b70de462341cd8ae206d60d28372834f22fc061888883430f041df829b066a069a0c8c9270a6e28e208fc2670bf20f041df85e111f618ac17c88d8821315c415f40cf855e0dec1bb80cf071606bc4238165104103ce1bd837706e1031639d8951018621ca038c07904a6047c062819101e601c408481a1087e07320d0c07900e2068408f869903b5068608f80c501e6094c4a480c3019221ac2238996821330f44db89b30d2e267a038c0f3032203142fc811f021a094c0388079077e0ebc1bd802f00360de401685db034206d415e88fb0ca21884084820b014609844d482bf04aa3dda130c5cd135506d60d080c50bf20dec1bc850b03421234062844d0bb603cc08f810d04a601c41df802d0cce1884084888b0369082e0918cfd023233720dac10d005a0efc0828b1104c209bc4a280c310cd))))) (q (q (q (ReplayFast.packedGroup 6 0x23f4495892711f23e2c30887ef100e3c6a050c0810a7622fc49f8457014103ce00f8103061e163c0db807b0aba06846dd890713a224c429b822d138a264c197812f01e5040e03d855d06f606dc0e088991d020cbc0d0807101020efc1d78e791bea049c85b8102838306dc0d0801f00f636ec1bb8de900e20efc1d7801b00460edc36186d104921b3c1138f490112111c21d8e79097e352c6fa831b1bed06de0d0801f00f615742d48dbb18ca1e8403883c1077e0dec1db8377038605940e6848f0d8609242cf820f0c0e08c447d874f0c561d04480407b86ee37a400f807101020dec06585a10ae237ec28f8515139228ac7a4816d0a721b44367891b134e286403d832c8343096400f413d82721ff2085c9531361035e491893f014308b44d7404b8a86012c2b1401f939a07041ae801f139a01c404083c1077e006c011802d06ee17e4303860b089a10cc35c86c511f63d2417e84310c56022412b80ed036e08a419e8e9480f300cc0958c0a803f0284038830706ba0b7c00f860711f601e434081a10db901e61bd837701420c1c1ae8071003e181c47d81db0a3e27347a4801b0046035c03c808918a609340404079810200bc011807b00f1035e1bd837701420c1c1ae82df00e2007c30388fb03b6147c4e68f490102042c36e813d01ae0c9209ec081048a006c011891d0111042e050830706ba01c400f860711f6076c1bb89cd1e92020400d802302163a3404482411239042e1d7835d01420c1c038801f0c0e23ec33f837b06f23a3c35d837705be076c28f89cd1e920efc73c801b004600b40db808918462da4085813d11b2035e617850501ad04f6040830d027a0c7c21c8dde827b027409e435d939a0ddc62c839518c10c1e2ff845085bf273418388fb05be178c0b6430786f201c41bd8b25076e27340508081077e006c01183770b62186c7a4850508620bf406b84530112095c076822904820d72076c0ed1275095e1bb848c81af0ddc7a4808100f61212050c9cd01ae0ddc0508c59095a0dec00d8023087e11040b68f49011217a4740825711f5035e1bb80a101ae316425680711bd229442ef842d11f60a9c6f684d314390286040837b06ee02842238f4900f60c1c0ed851f16610c1e25680a10f42111c27c88fa81430ddc7a483950141095e03883c1075e0dec324857d034a14220edc4c500e1028627f801b004602242568c61090201c404081db060e17a405086e103420b0412b88c883b7318424083c1075e15f40ed448180e20de42f284110c9623ea0edcc6100e20ebc1bd81db1bea40cc24086e1085a098425441db80e2020423e812703b61b8422b88ba89ff01c41bc843f09ca104427cc5e902d9131633e8430895b0ddc62e89cd072a3192254c98d140d129e120907889273b8c1c24485946223cc5204481810209441888b1488af0c447134445836e166221cc43913ea230c2408a2488732bec61588ac876701f41d0435d898a3aa4213433986f60ddc1d9816503510cbe1bd8bd0865b05e444040e1877e0edc25f8de1143a038452c431d84d2188416f4309861214dc2968a448637013c008424b8496020218bc53714790bce1bb83a0818b0314456889d018e216a177c5e306f615dc28242df8bf2176c47d42db929223f4116892c85a3020418e8b14858f0b1c44e82e512890b1e17782e311410aa602f8c3e854f0efc1db867f097d0a3e2e982d110061912141c9291bb9096612a8080847f242c4cb822d1265007e00f81c181ae2942066c5e3019905b61bd83770f8a149c24784ff02ca14d449140df81be28a418d88f481bf037c47184a511bd037e25484ad13f9035e1bd83770a7614bc48f8165148102861df85e905b101e60e08e8c803f05b44e1801f1326273406b80df13a21a9c03c815f0d6227544c989d105621a9c017801b004600b40bb81710142235c1a382a90fee1dec18b89790c4e08fa0afc9931386037c4e886a700f20ac4017801b004600b436d817702e205e405088d710de2c3c16d894d02be25e43bc87de81bf264c12480df13b1092635b807081af05b400f89cd044e264c4e18259010205c446b80d71f0a241c116824884b3270c12c89928493092449842279326270c4ec869f00f2037c4e886db044e09660bc886e844f270c4ec802f0036008c016822713760ce40bb80a0844f0ac434f802f0036008c0168f6502ee1fbc050880702e2235c16d89790c320cb449884a116d1037e34f8079005e006c011802d0d86275406f82e105e60bc417380a1129a25e451b886f02de2f3446b40df8d3e01e436189d501be20243ec86111c7626ec0bc844710dd037e5c2806b0942129446b80df137d007e0b6801f01b6089c19d86b51cba1e8427485e50bb6115a113c01f02da270c4ec89cd0d9601e434d828513a1036e1288080803f01c400f86bf1399007e038816d003e241c07980db139103ce0798071044e27644e189bf094a275430880710d26274436b82b50b1e0aa449887ef0662423a079c9d513b218440388693138603cc4e4822713a21b5c15a858f055224c43f78331100e19e403584a101be235a113c6d105f903ce03880db985a1b444e6401f93aa276430880710d2605b44e181c3058227343d086d101e627442e38227003e1fbc403848500d624c454288d6803f3e2c15b894d10de036c00f422793a2) (q (ReplayFast.packedGroup 6 0x13944f48173116e031c47289608053008c02880a100f600a44d3802d04ce09a44b082e3130900b60508029005a286402880710ca60efc1db8b2509d217fc4288a4d14061294636402d814200a403886c9148100a6028807101920ec2011c05100e20ddc01186cb019200a4130832b035100a603880230d960284520402380a2007c038808107820ebc06d806b0d7e15f4011816d10d1008e035805100e21afc06686c10bf6007c040837b003600a4011802d06ee147c5ac867d053a0a4c14588fb02be03ac16180c480d7007c040837707660144038837b06ee01ac28f85a105f901ae03580510aba02840388693010229145248a4d110225842e38611056e030c3f888b70fb2191432182e108fa389a035c37700a2036c2ae80a100e21a4c1bd82b9019a168436a851f148a292452688811432171c30882b70fde1fc440387d900d6191447382e1205d033615c830b09c1014600f807101020dec1bb80f3074201f406780cd07f63a0402886d501d60312028c0f3003e0144067837b1d020fec06680a10102092c1bb83a100e2147c2d280ff00fa15fc187858f0d26035c16d823f1f161fbc0638807111e034c43040cf81e6007c040837700a20e84038837b0a3e169403e85fd0f42033c06f82d10902031206fc3790f4201442fe807106f6033c3268377003600b4011802916b20a2c80540cf814203cc00f824b06ee0144038837b0a3e169407f8103019e037c28640cf81ae0284079801f04960ddc028807106f6147c2d280ff0afe0c3c2c7869306fe05bc40587f30c0a0ac4067416f80e21a4c0698943125e0c9c5e140d380e21a4c06986111e35035e05080f3003e092c1bb805100e20dec28f85a501fe163c06b4103803e02041bb80f300a20e8403e801b005a008c0148b59052e0a2c038837b0a3e169436a8191111228840b788ef119a2e4c0814191803e092c0c8801f01020ddc1d0807d00e2092c34985c70342181415b82b510bd068607980710daa01442c7801b005a008c00f802906ee2d64050808107420dec28f85a500fa0a2c14e857f061e068418b823883431fbc40380710d260de41bb8611178619d478d8333094224d443088cb084e12940ba88cd167503fe00f839306ee03fa028c0f3003e0204050839306ee095402880ff9b7236ec1ea855b07e501460508a4501fe29242e380f3003e092c48d82b50be20e4c0388693077e0ebc1bb81a106961b5435f8a19149a069c45b849b090637ac6fa8c6707aa0fcc3cb878f0d1e1dfc11983850c0a06bc19880511d89069e03886bf149a1b5450c8a490b8e020412a801f0496246c15a869306f600bc00d809d0622083430287ef100e01ac47388cd01d63a0459341a1814203fc04080f304aa007c125891b134e08b449c81a10b2216a20d0c0a1134e007c03886db089622040b9808104aa42dc45b40ff81e60284522801f0496246c0668b8081e70ddc00f83a101e6007c040807d00fe0dec0d48e8104a503ce1fd83388143068407f80cb01e602820d0c0a10ae2028400f808107e209340b6c07f12ed057e1e083af0bca17a42be4103834e25a207fc50f01fe028400f80cd00e209642ae837b1d020fec0408377074201f4081824b0d2609d42988969186627c2081c071077e0ebc1bb80811cf215742d483c1076e0d2c36a86bf0b3e083c22b84391b7a37ac6fa823310c6023207fc0a10aba03ce0da83f081d702041df83af092a115a06fc927045a26ca069c92b045a26da050c50f003e0c24125850a80f701c432d8c4f18a22c9200fc01f00e201ec05080f30da21b3c07540a1803e0dec1bb80a102ca070c069807080f7007c1bd8377014205940e1807100f6034e35b80de80f7007c04080a104b60ddc03d83951b7231741bd816503861e8403883c1077e0ebc1db80f30d861b4436782c90c0e23ec31582cd01fe040c2d4859f041e090c0af80d31bb608c418282d503f61d343fe841b01f635da0afc0710c0e0efc1d7837711b20c0416c87fd087237aa081c0ff00e2007c07986c307820efc3d0837700f60e5462e860711f618ac3688f490142168412b8103025f0bfc46c4103875e0f04038801f0b42020412d83771b720dec0b281c3077e0edc0818d9701a6376c100830505aa340c3fe841b14bd034e25d852b1492258417880d282070ddc6dc81cf03fa088c6ed84bb042e14ac49c40ff803e073405040f38142007c0e1837b06ee059406fc1cd091d028603d801f01be03cc0b6839505de03fc18780a081ff03cc07f853b185a291207fc20b124502861bb8071003e03cc0b682591b721a4c1df83af06f6163c276857f0b420fec7408e79014237aa079c01f00e21a4c1bb890713a230b429b89c9138a163c18784ed126227642bf85a106620cbc1fd89d5129a2f0c5c1880a81bf007c03886d104921b3c06f80eb844e057a06fc071003e1b3c12486c30bf201ec3d083c1077e0ebc00d8023076e0ddc7a483950112181c0758447087623ec73c84bf0c5637ac6f6843901be03fc19f815a80f7007c3d0807101020f041df83af0036008c1bb8c65034236ec0db8103061e01ec36186d10d9e089c7a480890c0e111c47d8e790c5637d421c83051c4d01ee00f8103061e163c0db81a100f615742d4857f1b7601c434983bf075e0dec079816d065e0fec7408e791bea028609380a11246) (ReplayFast.packedGroup 6 0x305c1f9821f859e152408787910f1e1d045f880fb03d605340a481b3000a087c1388068855b155c345428f855a0adc0fa8de3051e354215bc1f9055b060c6e0818304d208046da8113011e02f469c88ff01c21c3c6df8781025e185c6e141e383963e4a0c1c1e307aa0adc1f9878f0e160ab41ea81fb07e61e5c34787910ee21d0442c810f04f6350402183511f26070c72a82cf09ea3c8c0c182f483c70adc2ae81e307aa0fcc3c8873304f634cc01e84fd19c10ade15b8d7f04d2023c694804f1d5e2e746be812f1b010ade13d82b71aa209a40fd808f1eba08ac6a08d4f206e04bc4a942b79aa208046998d41038e00f47c98273059e01a43a742b1809e0a9c135c6e907523e7a134c11b1af602343c7870b11fe353208dc26902360ac46bf83d509b209ac1f78d7103de357a158cbe308c20f54775879106ea0ac215ac03d054d09a60fc811b8236358c134811b82360ad46bf8fe91a510ad608d808d0f220dd41ea84611e0a0ac65028d50823707fc08d42af89fa1e4442c8e548237046c6b1811b04d32f8c69c411b84d2046c0f1cd7f01af035c6af411b86ea0f54230811b1fee367a08dc08d0f221c7408d837507aa3b6c3cb868f038e078a134c08d0f1e1c2c13482ad8ff634a2134c08d17c6080413441e383c608c2155c03d1d410a9e08c80bd030a0b3c373871f12410a861d08a9e81c3013c07042938ff60614800428f8226052c47f82cf044e1c3213fcd550192353a13cc68f09a61e5c1fb40f982960b3c08980f881e70f540794275992a38a4699426b87aa030a134cd330f2e1a3c0e38f931a81099e7f48dbc84c3071c7c9425b9e0a370212cc37316fd095e7828dd684930fb412442538b4a38da125c4772121092623a855901fd091626c8d3908f61e5c3479059048707ec6a042418d1e416211fc3cf1c0108e6150829b02b62152114c4df098106be0d787fa844f1c743a080f8844715445ef4021815a0082105cd4f0e3634a209ec3cd02790796269901a83b706446e283551b69073632f840e83830f343318139171906fe1d4894a837719040968566836f0ae413c41b589b204020d7c2150d1a1c320d4c5f50bee0e020d3c811043209aa0d0c54f0f0906461a88ace82e70fb47a18e6901fd042e0858d5282df41646c9416d8a9238f206ac0bb0dc5006e00d80d482bf006c717412f80360aaa08fc01b0c39042600d8f0e8207006c50b40ff80360f22018c01b006103f62a48999208d03ce0278fca81db1c043a085b8819b152406640eb93e623b482e40e191223362006c2150019030e1ca80c281bf023427e882881b740cc13f864b0d16125a006c2cf08c605646b7870d0e3a1d0400680fc81af13f42da40d38f221e3c3a0870b1d05003600681e481a318a416e40cf8e823f42066d043033103262358f00818f135c1a98870818b087479f40c387e61e4442c895e80db085c0e2806c81431e445f040818d321a74585407d809e0f8451980031c8501ee7798bf480e3048c269900880d7006c0dd81bf0061014600d86250c460ef2017c4fd0a7a0232016c3d509260232014cb0315fd008e2968539093d007e178828e803701c400f802300521b0c2218109003600b451c85d513e900b600d85d10b9e2792014c01b0b8a008c2fc801f00e21e8447d80291462225c324844314aa17444f640298036008c00f85d5088627b200dc02300e2006c01486c70d8626aa014c023003e01c404083bf075e00a401686d30d76110c24a811f08ae0312016c01b136600b401185f9003e01c41df83af06f60de41bb84430892181c21b8495132e267c36e899b07f211fc74785f7081637ac6348c6712ea1e6c47d86150fc2076c289851f134d00b6011801f00e20efc1d783b708921b4435b899f1366110c21b8495132e0e2c25f847f1bfd00a6011844f003d006e00f801b055a0abc1258023003e113c42f401b8046007c038808100361abc36182ef05fa10c4016802918e900b600d807100461b1418e86c30d5e17e400f808106f60de4592864d086e00b415d824d01c22c54163402d804601c435786c305fa0bbc2424029890a03b403f84a68037008c038801b00521adc1df83c104ce008c2fc85e111f604bc31540298036099c01185f90bc223ec307834b003e01c41bd8379089210dc36e82a703b63a3c00f80230886112421b80290bee0dec1bb851f077e0ebc24a802d1c0637c46398e07082a105c2678a19130214642898986805b007c0118443089210dc01485f706f60ddc28f83bf075e12542278a410a2a144428b8c571bda37ac267898110f2278419180d120a900a61bd83770a3e0efc1d78495141a27744fe8a0308fe2ee46f5401b8046007c04080290496110c0168255003630d2016c01f0046020403882f300fa110c06283c1077e1adc3d085f90c0e23ec182862a8037007c011808108860bcc03e837b0036143c78f8845045a03fa00dc01f0046110c04082f300fa092c017801b021206b461c852d1492258417883668053008c00f8443089e094a011c01f00d600a4011807100f61b641bb802d075e0f04028857d087a17f4276867d08960c64129407b805a0144038837b06ee168428f406b805a00a401180710dc20c3c36d402d8046028400f808106ee269c0168a19074201f4196402d8142008c4d3801f00e202042258881087a))) (q (q (ReplayFast.packedGroup 6 0x51401c89ef143601f471c86ff1bee35e40a3870b07da187c4d8820f06823b22134c0d7000a07e468240d781ae099e0028dba84c705547cd40d7800a37d40df826301ae087a131c1ff037e013c1f080051b32071c7e5425b809e0f840028dfd06b6039212bc0b915d5094e0fe836e849b0dbc4a740e9800a36bc1a980e8848f14a456d424599da088e0e3804f07c23f2a072c0e50fe9087e0028d0484232c242cc41bf800a352a0dacb991b6906a65c98369058a06860d684f1169105a6086809d02d224da079c0f31956071c6534169953204161758a9a81e7072c0e48d8e80df072c03740f1852e0cac12340d78256296a046cc4d0cf500161ca8fcf000900b620e85c2800b00145da80f2800b001468680f3009e0e54002802d173a3422016c0f3072a0fb4016846b09be220a016c0f3009e274c08280f3009e0e5400283d506ea06fc5ce8169180a301c6908d1f011a1ee4788802d17f61e443cb814702a2054c0a5820f0a1e146420987bf01e219c43418d2309ba28141fe84190f461e9c3c3876b0c26035a0b4c39501e60f54775878f0efe127c28981a91ede1e4442c804f15fa054400281bf173a0dd40b48d251812041c2a481a1140905a60da839501e60f54775878f0efe127c2878f6f08261c2c4d8820f009e2bf40a381bf04a603c4338839501e6013c57e83d51dd61e3c3bf8169093d06860d08b1c82d30e541ea8eeb0f2e1efc3c888590f5e13640028d0b02d2343a0dac005036906fe0df80051a0d06fe00281bf036b06d467941bf872a0f54775878f01e6013c5ce8551000a168c3b483ed1a1106d678280f2836715442d08594834318f427d8560832b0f2c2d0822282431184090402b803200aa0c8c55320bd060e2a5858882d318dc35486ab0a5205a40df8560829b2eec7798f6a80d701ac5ac41499bc203ee0c280fa82371684552410788be0682082c0051a1903ce0028cce81e30fb426483c30b3d035e30186a8818700ec76e40a39e5e403a017c4d902564022002c0c303e200bc061800501460df41ca83cd00420e840fa81f901963dec5a74005805e04d41ca8004814715741b980a3018600bc1e6802104e9028e046878f0efe00bc1ca800508e2030c1e6802106fa0e843dc849f028e143c0828019014609541268af481870e5406b80c31a71035e061802f000a04d423883cd01e2035c1008225122a16ac0c8836f168e2e7c09282171a8d035e0178005026a0df407880c308e20f341ea80d703f603cc272819112a63cf2079c49b0c5a041c6a840f1818603c40ff8d51018603c40178005026a07fc1e681fb08e202343c88d4110b20d440928e85080603ca083c3f30f22216474240f1818600bc002813508e20f3406b815f0402353c48a819109a60fdc3cb868f046e071c69940d79ec216d46a840c3809e3c1406189d31b85030e782802f000a030c1e6815f176e36fa061c0d71b820df406181fb01ae378c1a880f081e70dbc2d68b4681e3085479e40d7805e001409a80c303f6013c23880f108fa0f541ba8b9d0f7202340a3879117f600b408384130a260d047f480d70bee21646258549140a15942b1861307fa11a206bc4df08a9030e0618dc11b3e071c07940c3811a1e4442c8fe902da3632017c02f03e2030c6a680c3009e035c78289d31bb1035e1ca826901ae0f3c02780c302be3c145ce8dd481af0e5406b80c304ad03a63fd80e5842a3f7a06bc02f03e2030c6a68267018700bc0f883950236030c01783d51dd61e3c38580d71a720f54775878f0e16035c1ea8eeb0f321cbc3cb868f0f221ebc26c83751aa2308460e83cf0402049c1228d411aa60d440af81810466353c07280e91fe6291c56482110ba218cc203854c81af0f5484b804f04b6029c1e780d712a5030e01780c307aa278c12140c3872a0f547f480c303f636d2017c395005d01a622d84cd0f9a3e52017c069005e3532085cfef1bfd00be03483d5005e1364775879103f207d47b08d5103763502017c0691a660f5477587970d1e34e40e3802f1f26354406fc2011a8100be27e84d9011a1e5c375868f0f221ccc42c81c7143e049c06f8e3d005e08dc0ca853f090e18f431885450bea0d5c131840720a61812034c069021638040a481f91b7a3abc701414980d2042c0278005047e38040af8b9d1bfd042e02789d3021605240fc8e0a8293042c1ea8eeb0f1e1dfc24f850f0e1626c410787970f7e013c5ce81f909b2032c70283bb03ea19c43418de3215a3832085c3d51dd61e3c385804f13a6042c1ea8eeb0f1e1c2c0278b9d000a096c1e780d782be1fec6df4069811a1e4442c806902da366a034c08d0f22216406b816d00d1035e26c83d507de06d46c6406987aa07d40618d92800b01a40f880050306358a034c069000a035a07dc273032501a60028d7f03f209a40c18005011e35ac693804f176e35a409789d31ad900161cb8269079a09ec00280690272008464a4069800a060c147827b03e202343c888590e82152471e8d9318223054167821f057607aa002c27b051e060c00281fb011a1e4442c816d1a6100160c18db5051e09ec1ea8375056e15241d5846708ca0b3c0878c19182e34f478487910f1e21643a08bf101f6417471881eb029a05240d9863f09d600142d7806904e21daa15dc00913a50ade0c18db5051e09ec1ea857f1832) (ReplayFast.packedGroup 6 0x37c08e85510216023c1e781f9134a36ec6cc8d4b1bea11640e382371af209141008ddc848b098408a814b07ca133c1229048846f07e46dd83cf0402057c6ee8df7025a0d440aa84cf02fa1cb434782368217037c6cc811d07d6037c6828df51a9600ec77d810b04c33ad46fb410b82161bfa122c7290e4e1c743858f3084470e7c4e3410b873e3faa06fc11d04ce023c0fc810b01be2f14100812f1a5235046a78d331a72134c0a781c71f261ea482240df83f234cc6a68d39038e088c69480df09b23e4c3a8872b20923ad46a7422383f234e41e7820102be35046a78f9310c63e52085c11d04ce023c0858bc5025e05742a883cf011e26940978201178a0f6c22c81f900ae088c1c989c708260914130814b04d23f8c6f0426982960a3c3e0871504f109866be8261051e1eac3a6424587b636fc13a8d628447023c0978201178a0914134814b044609aa13cc2151e9d09ae7c083f709a638241cf85a116d509a66be827904c109162a883cf011e2694237812f04022f140fc8dbf1b6a09a46b1410b84ce080408e82670aa20f3c04789a508b207e402b82450e323ad408542619abe09846b8410b82160e4c4e3841304d635f45fe8dfe8217042c1498d7d17c637fa149c7990e5e1e3c0aa84d3101e05f46b883511ac5091608e826707b615441e7808f134a11640fc805702be09141c989c7082609ac6f08dff1b3a36fc0e38f9310c63efa135c3db051e1ef43dd868f0f2a09ac7df8ddf04c2366a135cf951b79091613383cf02be07e408587990e5e09ac6cd8d9d1b2609146c6426b84ce07e408e83cf02be042c3c787ab0f2e1a3c2a8808f134a116402b839f138e104c135828f87b6055426984b082173f94085426b9bc209846df4267823a3ad4147826b023a099c5e28d331a52353c01d8990851f09ac667427b89ca0af2135c11d1d6a04741338bc502ba09ac1ed83cb00ae15441478393138e104c13d81f7016a0a4c6ce82751abd0a4e1ed803b0526052c088881b1c7202544d280070dfe11647514293807635f42698b3484f704741f5826704d62f1414783931f52146c149827b1abe044404c429387d60e241ed8bc50796017c37f87050e021cac3c8900d052604444078e090cb204ec8194293978a017c6b88d7d1b06055426985a10cb21394813834b05790a3e1ed8bc501860f6c6ce8d5f02aa3fbc088807484f700ec5ae90b5012909ae08e8eb5023a015c1358393138e104c13383db178a3374684827589a63cca135c11d04ce2f1466e8f5d1a1109a616e839f16cd099e08e8eb504ce333c6998d4d1a9e04ac01d84d907ae4022133c11d1d6a099c6ff8d071b36067c01d84d307b64022133c3db07d6015c26c839f138e104c133812b166e367401d900884cf0fac6848feb0f1e2412131c1251681091626c82628453055453741bf83b629c208ec0031bd203a607480031a92365c0df811d1a0506fe04783cf045204bc0df42299bd606fc0af84d9100235da0dfc3db1b7206fc6f640e9800637a40018d4903ee000c6cb80e9000608a401d80970e0e1bfc3a38e491aee03e46ed423b8076025c380874281d302441ed8003045200ec04b87010f223fec48280e91bd508a60fc80031a05088e10a8f510f1d087e10a81551fc106fe0e38b4c823f1c1c37f87471c9203e208ec75b1b7103a60978dec81c30cac1dd40d98cf61c1c3a38d2f030a01f206bc57b023e251a04dce5100fb0b3c66380d8802700f40c282cf054e02f41354003802607e400981f3002607dc03e800500063412011c4d52049000e00180910aa20f2c08480051bba424c0df80230dfe27aa011c04f000a1c2c3bf803901361c1c39b8e4b0045000e03e80051bba000c66f8d610076004c2d18551124a026c37f8d2d0efe1c2c1f0804f01ae3b0c4d883ed08d6051c10785990a1e0e1c20982288007000c03e40bb813600ec6cc40038aa20f2c001810908d60fb40028ddd0026168c070811d0276205c05d889b0476094476488a308520b8c44f40e186ea33b4669803d017a0b3c0c282b0800700146ee821f000a37741ba804f01d2013c0028ddd06ea04740018a571b51000e070880f0006294a10fccd31ab2118c13440e999da346423182b48027004c0ff8267043d004e009807c81770f2c14085ed0cbe1272009c1bf0796099c00283750aa2013c0098cf51b1e023c08480e908e203fc05d813508e20f2c48a82011bba02dc0ed836f024a29c205dc13508e2373c6248841079600fc1008e4b1bba1c3401e82ab04e6061439980bb032626b477a8e2b03862cac19f849b093a3eec2208f3881d3001400985510796099c67a808f0212373c0278d6519b21c3438e820120c23772009c267044611c41e58005043e04d410089151bba03a401e804f06ea0914761870d030a08540098bef01763bda122c04f06ea051c4d680bb0525088e1e58267000a15441118109011e0912111c267000a088c6c48d1901ae08043868ddd0e3a1d0407c422384ce088c10080050489088e0028ddd000a088c0068d6084cf099c03e80051a9609d46fb804f143509d66a583cb0aa2040c2e08d7884e33d241504269859e03620b9c24902e501f603e80051be9008e0118da881af013c0028e4b11fe362203ec26901ae01f40df402384e606140cc8023032501f604985a3009e0f8400281f72126)) (q (ReplayFast.packedGroup 6 0x4fe0578877027d066e5778ae50d4a2b4a0c9c12319c505a6269904e82b3393476082a28217042c0a6c1ff001905264168dfc828b01041b488f1202504fe758884c823f0d04061411b88560b04032411986422d4421b805a82232c1c58286a315b9042e00b80e902160442082ca99020a2aa2088c36f054a05140df410b8b4203a453c40fb8dba1b843428918806f00dc6ee40dd87ee3772018c0dd006103a600b80b481032c3404088eb15bd036623a905a818f17fc810402980522a92061c1bd0442166a04dc26d09720b9c1788ac080cb0a3403281de80df0d1c1a1859a80cb38d42224037873632b2013c4210991005e0f9800d801a000c6f480270402003400b8027006e07e42a88479011e0f3c6b980d11bba019408c8d7880cb377407981dd016e03ec5368a9b0cb201bc0b481b7153900de00680171962009c100800d1b32003403287a10136377400b80f303ba04fc01b8283018e036204dc00d004e023c1e78d7300ca377423b800d002e03cc01bc0371bee36ec6fa812d099e0d440c2827301ce060471f8192801b03a4013809b0aa211e4047812f002e0034651839b1b3a3d746af400d804e08040888027011e154404d8479002e07e4061812f0216325465a800d193504460138017018607e465440c3804e08041cd8027011e0f3c6b98551013611e4068801703f2077409780c30392044408d811f06de35f470485b7059e2dd208dcde7202a16dc08d41119b6a37146b18dbf09a20b3c5bb811115362d8c2db8b748187009c04783cf1ae6154404d847901a2005c0fc81dd025e16840e481111bc213942698b888137005c061809b1945047e1a884d310e9030e013809b03f2363444a8d328137009c100809b002e000c0618cae823b011c7e5411b873621d204dc09b002e01940618027079e057c0ee808f1ae603446548cad016e071c6078a9a818f16840634111954a2de404e8b3305d20b941768b7316fa2e5c15c86908217324c6f08db5193206d41ed81590b39026e00b80650186042c00b806503ba030c05b811b19860dbc273809a8217071c65440c380ca042c2d081c90185042e032801703ba072405b8aa481f702dc1b781db153903661b781db1651031e013808f079e0fac2a886830366146c0b986531722177453e40c3818635346de874b07b612aa061c39b1f46355469c80c71a81026e0ed8b7a80cb07e4013c065004e3662037c2e305ce2a644ef8aa880cb009c6828027002e32c401381c91a96011c45587030372039c0cd40278006009c0328017194a0e6c675803320fe34d2032c10b178a009c0328cd7002e32241cd809b19ca07740378ccb01662e1c40f85a1025e33c40a68cee8137005c01380651912332c1ed8fc3002e009c0328c8900be042c66580470b462f1466b8cd91e9633bc107811080cb009c00b8ca3004e042c5e2801700ca0774059809b047604bc40f81cb1b19026e1cd83d707e61e3c38582451ab63dac698406591561bfc385805f0b462f146998d5f097a3dac10781111b39009e00b8027000601946478f49007641fc64b4065804e005c0328c8c80fb11b442490c280cb005c0328027018501960858bc5004e005c0fb8065007601f2032c1f70b4600ec5e2805f002e019464f8de12156061404d40c399521d6c64a407d812e1bfc64a8c9b1df232b2032cbc50222083c08e8c9a804f009c03e80370216005c001839b039233447a081b90f2601940ee80b3103e2a9409785a11a262eec68a406580fa009c001839b19a2072401b8f410dee1ccc0fb80fb19fd009e1cd8027021601f41eb8bc5006e07246678be519b9009e1cd807d0216005c01381dd016601bc40f812f19f2019466a4027806e017c2d181f70392009c1ed8047006e3d0437b86f50e661c2c053820f02220522013cbc519aa333466480270222061416784f5041e08dc0cb407d873601f41eb80c280fb03640858017000601f40ee80b30392207c0978d571026372a03ec0d9006e042c1e580030aa207dc45587070e061d1c0dc811f020607241178f410012350c03e8d2a823f00dc3568d5681b3047c1cd810b01b2005c05981dd0392207c09786cd006e3b7206cc11f00be168c06c812f003a009c27a90110392339c67d4111825e00941f585511e860f2c76485990d0e146c0e6802c804f04bc013802507d615447a183cb0afa197c32784f3005903660fb8de107362d7438181b9178a00dc0e48f4101b1042e00b810b1946042c6cd810b022233a2130c04707362e7203cc04700f109164098d32847736444098d368223042c1cd8d3307b63bfa085c0170222042c659411f87360f5c76b410b821600ec08f83db008e0e6c0e4822f1cfe3d6c0dc879302d63db208fcd4d0223042c11d8110823b41ec65641118222005c64a411182160e6c01d85c91df5042e0858fa3199d027e04f87928217005c64640df87b61c2c3d58a7f1e9d030e1cd80c281770b5c462409f8372039c58b4017823a042c5e28017011e430c01f83eb00ae0e7c7d489c701ba3a5c04f4017802e04740858bc501be35e40888d04802f037c05d80171b3102ee06f8d4a802f042c122812f017607dc05a8017038e207c10a8329104502ee08e810b178a037c6ee8d791a0a047c05d424581be366408e810b178a037c6a58d791a0a37dc01d880f14a508de7ba87308217) (ReplayFast.packedGroup 6 0x541f68017004a01046f980af03fa154406b802a804b005c001801d1162006c2b98024802b00340ff800d002a07cc001801d1162006c33185731be6376c6dc8353016a2b7200ac003003a22c400d8015003e003401481fd0ae637cc6ed866b004a36e41a98baf17662b7429a807f175500a600e8015001a074c1d0801f0b46000c458801b0cd61f940b285bf0b6610442738b44802b000c00e88b1003615cc006801f03fe005c001801d1162006c01280b5005201044368761002a0b2c04140259e92034200fc003003a22c42bb801b801a154400f83ed003600942d08683062607cc0614025801a07cc129801b803e006c2d090c08037007c0068051005a068c0fe815f004a006c03f8003003a37cc02a860d01020d04029401b8036168c006855103fe02d400f83ed00a21f4401681a303fa000c00e8df302be00940e781d50082015430680810d12265485440558b620b74029c09b1bb500b60068003003a07fc00d85a3003e01440af8df31b7207f401640518aea006a016c0af025e02d46ed814112ae0d4c538401b801a01440f985510afa0ed400f83ed1e8607fc012801d000600b4344801b1be6014c0e7807f0422148c08885b30c19014e001801d001a154402881ff0afa07cc6f9801f07da00941da8041005621b4035401b8082014c0ea819d0426265400d8e4e80a70104029402d801a07cc00e8003005a37ca028c01d00aa009400180510ade01946f980af00fe04fa028c00d034a007c00685010a06007400185510af201440b9406b816a044202ac57100a90196006801f07da0074001855101fe31740d94055801a140c280801f00ca069402a40658aa2023c1e7817280ab007c1f6801d0aa203c47a1800d004a010400b8053816a2ec2028c0af1be5009600e83a1001a00747a4801f07da000c2a881ff004a168c0598ad315de20d42ba8df301fe066c34c84b715e100967a481f304ad007e00e800d0aa201442d081f303fa0094020801f0afa0eb40298313178e06a2015c015005606b403581890421014e001801d001a07f402885a10aa2007c2be8ddb075a009402980550d0a428202ac0510b42154400f857d003a00941d68003001a07fc0f981fd1bb6014c05a8f430082047c04d81a300fa00a2029c00d03e607fc05a85a10aa2014c34286dd0db2166c226833d0116068c04d4053801a07cc0ff80b50b4215447a1804103fa047c04d81a31761007e02885a1003a007c029829706760cdc0704053801a00740f981fd004a06ac0d2800303fe376c00f80510a02014c05a806506e201042d0814500fa01545a9822107760d041a6810480cb022c5778ac511e20bac19a8acc80a7003402085a1003a000c1c98c5d016a021c5d88b5306760cdc1dd401f8006007400681ff03e607f46ed81ab00a216840c7855d00a602d404d83410dba1b64224801e80a701442d08405001a0694012804103e607fc1c980b5010e022c5d8805500a603ec342844d0db1009600681fd03e607fc02885a1003a000c2a8802512ee10ac0d1857d075a046c0328ddb05921b641a080b901350096006801d1e9207cc0ff8003074202cc0128a9e81a30e8412b407d889e182c4ff4051801a07fc00681fd002e000c00e8df306de014400b80e907961544001800d003a01f42be81fd1b72376c1a98ad915c2034456b86a10d2e2b7c571886d078e026a068c35301a22b4c224808115be163412340d186a6034429a8ade81a321b421f844d1586223456a407d8ae237cc6dc80b512e5014600681ff001a07f400b801d000603a46f98ddb1b720d4c1268dea805b15442be8aad075a165406181bd0a460a242d982b2804b32bc0e58db8803f2bbc5628af115a6184434c801e803b1e840128017003a015c1f5800d0aa200b42d0831303fe07f405a8144805b094c0064025802e042c1078025011e00b432c8236805b042c00e802d0b4200de1cf827a805b00941e2808f041e005c08580b5045d00962a8800d07d6062c0858bc5003a005c10783cb00ae031c4b783cb03fe010405a8057018e2efc09d9028803b042c01b83cb039a083c0858037025e00343d0805107d600740638025178a062c2a8802d01b20b4c15f405187d6042c01b812f003a031c012800d0316197c327802c806f1e84006810b03e6062c1f58551006e16840ca8f4300a100de006803703e6094a01bc7a1002e042c006818b006e16840ca8659080a014605b850300f900de00b810b079600340c583eb0aa2083c0df8037047625ba01bc00d0216005c1078245178a06fc0c581ff017208bc236846f0d16077c0ae803711b2068c09d80510c4a0a6407781db151229c40b38a6880a304ec0408a7b1bce044c0c94037801a042c00b820f048a2f140df818b0aa207fc05c822f08da11bc34581df01a211641e283cb0afa0fac2f7809b023237746f08db5213e00dc00a83d701ba1e5c3c7868f0f56014413386710b1a08f425742678136379c460834880a30fac0288159089210dc545422f845e430a122c00d037e062c281846d218608ee0478237816a08be0ed8830841f07f400641df8c1209dc2f741bf85360fac2a8829f1e863d642d182208293052426e84d51c2906de0db8d4f029635f20dbc155029e34a20dac3eb00ae031c1cf805b1ff9042e00681fd021506ce2398bac82b30fac02d838902b1)))) (q (q (q (ReplayFast.packedGroup 6 0x53c0fc8cb6829f08742a584d907b211ec0a78bfd0f221e3c6568c9b0e821c2c0908133014e2f2465a8009028e07b430f414f87b2278a04fc0a10222053c1ec809f1f7d053e0a780c502c335440ff8d32829f07d41ec80c513c63502088c0a1022232e40018cb7192a0f6c0fa89e31959048622d8766822304440a7811580062b446a841118222053c090811482bf0e6c553412195a215240028d4908ee2f843c888591e5a282c6aa411595a234a426c8461022a15240af8d4102420b3c3a4415f822a118426c8be10f221ebc84584891aaa18b41b2414f9aa6053c1cd8fb08223057c08880031aa20984702415f82be15241cd8be10f26028c0dc8ff082bf2b446a741119c0e04446a941599e1a1c043c88707098613f47c78fbe82af0a446a8414f9642354a0a6c0c51a1902860508c8d01ce00d426c8ba5199d02864f787010f2202844498c9481433bf438080a0828b03146674141992a229c65b409d96720274557413f93ce08643e98755127904ee09684cf02aa2ef45fa412f8886181c533411b800a37c208cc0051bd9037e2d680030b5500b64a9802c81bb3ad46dc40d184320f9c2a580ed0ffe1c3406840378022370401b80111b8a037c08c8dbb1b7a134c69c815509ca046c06e412b8826042a08dc3cd09ca04d423887fd1b6a04945ab4119806e00446dd80199a722e6c0058018822305541cd8eee8217015c111404d87ca133c22d8989009a1eb42a18766809b055422d8989025a1eb43db870b0f561d9c3978e4b1f6e02a4259854702fa013478d8331069d037e0088cf3006e3d1406f40ef8736018a06fc0111b75022e2fe838e80930e6402440198a92028a008c037002200647068df907ae022c06f81fb1b3e04646bf814f1fce354206fc037002200647068df91bc6037c0f28d7e81bf37e404584d3026a13947bd8b56811737e47a28d0a803303bc0458011016e0064078408b81be03bc0fd808b006e04440db84d3120a046c080810a82371e6439784d3052624346a041118116001400880ef00be0f3401b813509a60414088811a823f04046a0411b82023552088c4e501b608944a98ba281df022c01b84d301de03ee0808cce81df0f5c6db40df840e00440458037040a03ec0ae81b701be254c1128b6481bf04441dc83c308b2134c1eb83f50f1e037c07740fb88e2044407d811988e204f2088c3cd011e0f5c269800507ea04143c889a510b215042b181011ec1042e6a081131a5103ee6aa802b1c1d03c60ae81b71521022e6a5803701f60f9407881fb1bba0f9404540fb9b3205541f28fe681e3079c682407b81c6134c114402b89a601ea00cceb300863acc09a80191dea26b459580f1053a076410282fb1f8a00aa078c163157e2f9c1a1802a81b7015c27282f907d6031c06d4011806e00446fc8d51000a37bc70084cd07ae116c0aa807b1c160fac1fa878f01e21d9a03dc07b08f503460008e66802300dc0688011130629ca008c0d1002200dc07d8f950f222bdc42c895f048504160808d4881f700dc068845b07ae2bdc07740f18a82037a077c3731ec228bc50040e99e920e845e040d1806e352c0688df481af043c7234079838e210a008c079002200dc06b80d9800a340a06bc3d7000a3fec6f54079802200dc6fa8d051bd2035c4f7401180f200dc06c8d071f2a1e3c0088cce81b301e401b80e907ae260c6db407980f200dc6fa8d05025627bc38287b31fe618c431e89891bba1cac37f8e490e0e130c06c84cf18be318c02e837d1cf6055c203839f1caa13dc3ba87890ede1e0c132839d17520c145a74079806e37d46828cb11a960f9403c40e987ae3fea070c1c709fa065a008c45b0a920044005908881bb05745b740d988b604ac2678e6c81af0f7437f40d187ca116c00880090016152410a89fa806f00dc6df40c387b6079a01bc0371c0902be0e58fb317c100de01b8df7015e02ee0fd8de11a9e02e61ed808a815f0dcc04d8aff015e02745ad816b02ea05dc5b88b1b068a2eba057c1011a9d026e27e8d9c81170d442a4821501ca24f40048e230e9d01f64848edf03c500de7028df7006e342465a88131a9d00de6848df7000a017c7048ded00ae0e7c05a8d4f07b63fec33d8dff0e0e1f6c03e8e07006e37841068a630082070c0434037873e197401b836306be0562041c0bb115502060e38f0680ff0864835407d8a8608641f38a95163214b42c3406b86a2257c3e9875511ed0196209850f071d0156092802280a71e9c1ac876a80a300146dc402d844a2ae2015caa515ba08b455c402987d2195a012c3cb122900761e581cc80370f3411f40178a02064200ac3d91fad003614b84ee8007000c00e88b10036005432c8017001a16840ff865b016a29e200fcb5b04122d3a00ac00d03fe000c00e88b10036007c3318015001a07cc1b7401f80060074458801b001a005400f857303fa0dac0d8833b00560eea00fc01f001a000c00e88b10036005400b80250ae6010414281fd04ba2d240d085230b76251a012c28511623d241d080b315da0094573853704e20b04146842b1c6a2ba2012c3a10ada2baa00ac14d002a000c00e88b10036009409781611be50096001801d1162006c2b98025002e00541f68003003a22c400d800d0aa200a40e781fd042200ae0b285b30b7619a2014c00d00060074458801b003e) (ReplayFast.packedGroup 6 0x333c00a8d0917fe00146818057073e393c07184d3120a05543c8878f0f321c74385872f1cf605ec66e810d024a02fc67e8bc91a1a0be40858651085e107a051c01519d2057c684407f8e66038200ac01700fe005475a80a3000a37ac26c80af800a0412051c0171d6a014203fc0a303e2028c00b8015000a01fc75a84d9100a365c27e83f50f2207d40dd8dda80ff001400b8eb51bd501a66cd81651bbd005600a80690146023c1e681090aae01fc09c800500be005c0578eb518ba0414265840c815f037400b407f802e3ad40028ddb1b7202e46a44069802a028c00b80ad079a023c08485411f3a07d4010810d1d6a00ce0028ddb1a9201a46bb40158066028c00a8017000a012e75a8df0802b005c75a8005002a07ec6dc8d49000a376c1a88c57043201fc025852b1e7900561e680af02720014235801712a6005475a8d97020a352426580eb0c5a2e3200ac0051b1a36e469c83e913e639dc3a08014816704d424d407f87b2086403f87dd0fb61d5438a879704662b2c0b883f4815f150c00b8eb5000a376c6cb8db9038e38f481c8f928147005c75a80d8806700cc05181f101b102960028dda814704b408d800501fa365a04ccffb1b91020e2b1807d87b61f4c26187090f2e3ca404c816b07e901de21281d1036901a61ed80a480cf27cc39a819880b3071c03b404389a62d2a019ceb5002f00cc0a08033002e01a464a83db0086079c646404380663254034801700862be465a40438066010c64a8beb00d2005c7f4839302b61f22021c03319661364019801700d2040464a403380d2010c0198069112a333a021c8ab0e0606e40e5839b12b6020c0bc8066806701a40028017045600cc7a483a10396010c0fd807d1bb5010e2ae8d9703ba0962019c069112a00cc034822b016e028c0218eb3079a02bc0478d2907363d7402c8d4e814701a411580b7002e15740ee81cb06e600d4551838d1ec100ce01980a31a9902be034822b015e0f644a981cb040502be03488951aa5028e1cd80af00d101b67018f951c0d005e0028017195e001400b8def0006001400b8df100d2072c1cd8fb31179005e00b8cb7002e028c0ff806c8147005c0348003192a32340688cb880ef061403b406d800632e4034821719463f44738874d052a01a2019c39b07b60f4c034401780d208ac036801703fe032c6a8821507b61fe4389868f006600440fd88b51bc500ce036801703fe354403483db0ff21c343a0871d008608ac0198e0b016e045470081fb1d66378c07c8d7e806701b400b81ff1aa201a41ed87f90e161e3c38987db2062143c78483931411005e03480171a16204c6a8401780d208ac059806d00be000c1128953104a00cc2a5811d01da333c5ff8d09008e3d2c5aa8fab01461c4c385850f0ce219cc683868f0f1e005c68786590736072c4628ab1046a132c09786f881db0f6407680d11aba1e443eb8d4f07ea128c0c1411d80d2000c019822b016600b44a9822507d205141ec88251046357422c856b0aea03fa019c22b12a6354c68680471e9600cc67b406d80d201b46cf8d51008e35d40ab406d80d208ac001895300da34cc0238f4b0e1e06e401a88dc80db01a403681c50006354c1ed811c829b0dbc13140c98e7e27ca062c6830299029616780a481630f3402c40a58296089c3868eed0012001c3be81ea802b051c00a409f87b60f5c69d405989be11ac379905700b20532034c09f1952027c05280691b7a02c469c83db008e3e8c6c681fb1b6a010c69c80031b8202dc0778eb31ac5029604f8dc3018a34e204fc09f00d232cc06487a1192a05cc0018cb7014a32d4482879110b205b40f88ca2814b001465780a502b6326a052c3cd000632dc0028caf011e04241ed814b014a05b465181fb195a03bc0228592814b0f6c3e584c30e161e5c05283f3008a40420b9c09f192a32e40bb8173196905de04f8069196603240028caf02eb1e84090c15b024105ce0aa84d3179e11ea064c09f019205060028cae8193027c0348cb30282323464a80c9196a059e2698b9b00022cd2064c039166a137421080c91975050665c8c8d192a05040b381f31945059e1ec814e828332340a08cb882cb05b439c819881fb087407e415f855e241204fc09f000601a40af8d511c020f6c1cd803501ce3ebc0318bf70372051c70287930f163e04706415f8162057c77481f11a6503be089814b12223bb204fc09f01de04b60028d4881df00146f88f491371027e05880690f4204b404f8d5307b600d40b180e701dd027e0b2815b03e2057c6a780e709a60e6c04f4165824206dc10583d913961c3c0dc8a8682b704d423880bf079a0fa421084df14261f0c4288ea704dd04861e6808f07d210842358239057e053407f8777068e21940ad829d2161027e04f8d3281630594002812100d2059c019897d1a9a0e6c04b80b10e020f5c3c88d4f1f02108413f416792fa35220b2c0691a0e333c1ed8047000a340c1cd8b9d07e634243c78e9d057d0486034812120da00147018d531be2058c09181e882c7051c0aa82bf1c0d053626f8fb4825b35340628e0282430534667409f8dfa2c5a045c5ff011501a604f8ca9013e2b4469c404d825a01a402640a18e1605540508120829f152c45c41118a8608740c289fb0016288a050c85d1e9d01a631b8068813f0284088809f192a)) (q (ReplayFast.packedGroup 6 0x352a04dc00518c902660028dfa812b001470b408b800a373a044c0051af1021e0028d8a810700146b0407f800a362203ec005193901ee0028d8480f300146b24075800a32f2039c0051b4901c60028d1080db00146e34069800a384a032c005197d017e0028caa809700146cc4043800a36a201dc0051b1d00ce0028dae805f0014653402d800a369a015c00519d9008e0028dac803700146824019800a33d200bc005180500562f98231001201fc3a7401189fa019a002c015000a00440018d52800b00641ec8005002a005c6a48eb51fb6353a00cc019002a00442ae8ccf00b2058200cc015002234e40fc8cce802b006c0498017000a006400a8011000637c402b80648037004400a81ff003200440018d0c803300641ed802f004600b4091801b005500b600c8023012602d401780110006089401680df0cb2139455e8ab309a600540088003002e07f42b88073156a3cec29585390a6a2adc54b8abb03c2068c3688eb515562abc1788de080470064011801103fe0052017c0110006254a015c005002e2fcc48280219bd63ad46ff401b8f221e3c380870b11a2025200cc01103e600561ed801500420064019801b0cc200e4015401b802a008400c801b005d00ce008800309b2134c70f402f8022000c6e18e0309b200440018e031a1a381c03681550f321cbc1008f9b1bc900ae008800300e236ca010c015003200ac008800300423682015c02f002a006c00283db0022000c6868df10402058c015402f802a006c00880031b8500ae6f2835112a63f8200cc015000a0044001804b002d005600d83db002e005400c80331d6a00e40178043007600ac6d8404382d24272019c019002a006c00280330076365a019c00507b6026200cc0150036005c021802300d2086400c8eb5005637fc26c8074803300141ed80111bd63efc3cb82010d1e24f40524015802a006c1ed814f000a005c6cb8d8d1d6a01e200ac01b002201ec00c82190046080400a802b1bc2032449e40158022005c100800507b63ad426f80a506a224f413981251fc21d3c0a58771002a35da011c01701b23ad4019401999e6004402f8003000a36e40908dbf02aa134c00b839f00ae0f6c4828b9b0f1e0064005870b0ce63d3c6e285810cb213941f180231ac501ee00d80050022017c0018ce91b2e363409080798056367203ac3db01a60fd2034c3db1b7a3efc3c880518e8227ca021c01b07b600446748d9b1b1a3efc3cb82010d1e05ba01dcb4b1e1a1c1c37f868f0e1600da019ccf30056342200dc017002207e40028003003634346f88da11d6a00860218e0680370f6c00d814f003600141ed8011002e365c75a8d9d02aa241403a812903ee364a00dc01103f2006c67440198f2e1e3c3ed87ab2146006200dc017002207e406c8eb5200a342200ac2f70045004600a80170022342c0028def1d6a3d147024011802a032c00b801b045600146f78eb51c0a1bc40088d5106b6087a00dc017002a35440028def00ae370405683db007e3ad41cf8e05010a134c0aa80e300362a040938287001605ec2098b1f138e382a00dc017002a3704056803f1aa200146f78057073e02140718eb51c0a134c00d8e0100423e740868bf91afd005601980150076005c75a8d4f0de23f6a01dc12d006700540618032806f08645898aca806700540498037002e00ec01980571d6a0e7c0288dbe809b16941b085210dbd00de01d8033002a0134034803707d6005c0e980410a921fac33d87010f220f6c8068f3b0106241429c85351c1216945ca4069802e015c04980659d6a0e7c703805180f6393a026c8a7002900ee01d8033002a0f6c6c68f0d0e021e448068dc51e1a1c043c884c702b224146e18dbd018a36fa01dc03700661e8400a803b02ce367201dc01700ae0e7c04583db1e1a1c043c8900d0e0e130c01d84c709fa2cd42b48905099618b47048e070216016c2d2842506c20af201bc0171d6a00ce0028db90066005400281671bd900ce019801703a6005400283db114e15246f8807d01063fec7428deb0c5a137c5c78539006e37cc26e8b8904aa2a8201bc5a50d062a9412886dc80670054002807d02da365a011c3cd08e202ca00cc58500ca12d200ac015002e0064011803f0066013405d81fb006e134c08f404d800a37b426980ae806700cc37884d315f23d847c84037920a1e6439787970d1e134c00b839f00ae0d447c981c30112038c7bc40339b3a026c03c8d4e8047006400a8d0909a603ea00cc015014600cc0118019002e02b451d8119000a0132011c03303f607c46df8db500a224143c887990e3a1cbc6df80171a7205541e687a11cf604946b18023026a00dc6e280db0b5100ce0198069003336fc00c8dbc80d3005c0028373013e01341cf80691f2a1e3c0438f6109fa3fac05083eb1b41021e01f8057015a021a034c0c103ea01a2026cd4918ae316c6f5804d03ea376a04fc017015a001401f8ded0136015c043c39f15fe093c0434033802e00140198dbf013e36346dc890509a613f4816878f0e2e0ea469c87ab1b86055409584b080670f3400b8373007e02b40fa80211f3a04340ae81b7151e026c2698a8d09ca1244549855f01e200cc2d383eb177d028e00b87a1002a342466780a30172341c26680051f2a340c3cc8057073e1cbc727819f01c639ba05cc0170146) (ReplayFast.packedGroup 6 0x440044007800e002c1f3800f000f11842a183e702560c54003872521310006068802f0aba002400080f902760014051402f806e000407c802f12be034a01bc00101f200bc069800907ce1f2c38580370282017a01bc0f90f9e1ecc4c4808b0012150c1f38eb500da0dd400f801100f100be01787cb0e1601ac009402f8012279c09d800501b1009e028870c8003002406882190006000409982250402049c59f40018002001400480d1022a2b2c386871d0002001408a80fd10fe0222000c0d102b20004004400f801e28ca008c0050092000c10e802f0e1a1d3c09380271d6a3aac00880f9026607d4112806d028600dc59e8068802304fc03681f1002201ca013c02f08ee1c3410e83e7136a009a017c00510b200bc4af80f8805f0124002821d0e82411c0ac4005800a02ca014c02900f500160268009000a3ad40688039015d00160028009043a0f9c0018225009202dc02f81ff104a00bc7e890690e821164013400580120874001822500ba001402440278a9608741f3870d0fae029c75580a9008a01d40a383e908420e442c58026809b07e40244005816e07fc00281dd152d012600a801a8083000c00a80f1003227dc40880eb1d6a01c201ec01503e627cc015402787d2009a01cc8110e261f6c08f401d803a155201ac21d1da100560018015013100a603e8eb500fd005610e8015011a02ba00ac0150176048c01c8eb50146293c7684015801208741f38e211369004e00180fb13ee086406f8ed11362036475a80da80130264001c0030166004c004803501ce011c0294013802a0024026801b006a011c02e80d101ce004c05281270396018437b86f50df61c74385877f0e5623842008089014211dc341824b0052104c0578f491edd004e058801307c202ba00ac01b009a0fb4004805d01361e8401e83a3074a0f8405784210162029402080a109c6092c5218ee70b4a00541e1877700de0e4c83e4041824e039c01a804712961ed43d884c30372012201ec0470026029485d808908ee049c07380b5017200d41f68549008202bc210824b0142304c31b812f028e054c0a884c90ce2015c37b803d0f5e0e9c4a540578c6e039c01a80471f5e018429c853b023a420a024d0831f5e14e40304041808e42ec0448477024e039c05a80b9006a12841cc8faf00c61bdc37a86fb028e054c0a887af0e161dfc39588d3014e0124050821b008100f609386f70dea1bec3d78785020e1c2c395848b08ba029c0c0840904360d541ac86e501f21f8c099818701aa2b1a009c7a10136023c1f684df079a00f408482490112155c009405399b6048c33d870303722682026c009006a011c05180e71fea1c343878701037201840e481cb0096034404b81f10035010626d8ead0302014c3f34009801202ea01ec0911e06156415640138d1640fc0774009801202bc059801301a200f45f4801a807b004c05780d10166013c1f0849901ca012c1a88156802702bc009801b016600f4052813107a200e402783e11436390c71c80a30112051c23b810311a6150413e80a0807b00e402783e10f42026c05981230cf6286c7218e390dfe028c04481470efe0fb423584df0f16108c26087e9070602840e88413070e053c295853300960dcc3b98b2f026e03e2009c0b3015e0dd40278013014a07d407c81f10c8203340254013815a07c40fa8f9d009603e40098088806302f40878f70803f11840a58a4a801302ec01880410166012c75a80a300120344049808080133ad405180b30096042c20984fd073e0fac1b981170112048c50d8bdd001202941818e4101f2070c09b801f04aa29d2018c04101760df407b83730166006c02584fd007a00c407f80d080630e7c02d808f02160be402b80ad031a00c4085842507d60e7c7d4805b05f23ad402b80c7007e02b403b8bbf010a10ec0fa804d01f2052433780c317a500c601f8f9d0061024e0048a1a8083024c02080bb0166034475a8af30145024e02080bb1d6a006c068815b0145010609480bb1d6a0fac02b80c703a601043d08093073e1fac17c810b036a016c7d48e4f084a10d4071804d01460284091815509aa0ffa094c0bb147602b400d40b1811e04a405840ff838e03fa084c08f079a0422066c15f0199030e31c86410185057e27e804a81ff061476387351d710246048847101fd057612d80ae82b70f940aa8215043e3b541a881c701f205660fd804a82af07ec07c40ef81de03e20a7c5490f1602843a981ef01f1051644380a8822b052c08a4141910e26d2097ce61139504b63a2872120c104ae76d870d1dd904461f38110825342e40ad411f87be05fa082c3e7020904763ea86a882370f3414085e70bda40f208cc2e10296044c4748b5f013904560aa807e802b022474c80ba8003071c00a80010be500560e382190029033e067870c820b087473289f282033c6404140f380961c8c0444005800a03ca07ec005203903de00280f681f7001470e40f9800a3772078c0051a3903b60028d1a81d7001464840e1800a337a06fc005198103760028daa81b7001470840d9800a386a069c0051ba103460028dba819700146e940c9800a3732062c0051a2d030e0028e188183001468c40bb800a32c205cc00518bd02d60028c62816700146fc40af800a37a2052c0051be9028e0028df6814300146fe409f800a))) (q (q (ReplayFast.packedGroup 4 0x3e00a800301e20304096803c8017001405981f90002002c00180950192004c032800f001600040648003019e0252009c0030002002c53580948017004c0fc8003031e080407c800b08e2046c00f80cb004a0d44139814c803f080407c8003044a221c012836f03b6049404e400b83f2080407c80030016021c02c80788017044c0054013827203e409a810d03f2000c005808700f2152c73b8011035e055402e80288023009c1f3821d13e626d43a2807d181e1c8401840058006001400880fb002a03b40fd80f903e2034c00982410e2500460ff8048801f00d43fd8020801702f40a58003044a0b3c07a87210e22002c0658351042a0462005c3e70289001e38887bb0e261f6c1f3867309aa0554851899c800b001400a802b01ba07e41548003002a00ac000802d024201cc02784df038203e4011803b1cce1c343a08007026a0402003c4df038203e401d8351024a11ac1e68b8d004a0dbc2b98b46800b0374000802d0086000c011801500560554002803b17ea1c34388871d0e5639ec041813508e2080401280f900aa00ca002c01503f200aa000c0150036002c0048001000e0012000c0010111002e000811500120f9c10e854b011228fc39087110156002c00f4001800207e40598001001e07c400480a30096116c0aa8110801f) (ReplayFast.packedGroup 3 0x7c40258011000211ac024813d001d00460af8004801f03e40338008801702bc0008049000605d2000c0010149001e00080a50022012400480d10432001c5fa800f01421c4c044868f08e224f400540118092004400480bb007e07c405681f51d6603cc07c4011808e012400481f1020a012a007c0bd01ad002e09e80f8800f2fd410c8006800b001400a8003001603c4076800f00320044067804080230054060800301e2003c00c80cf17e9003e00a800f00e2013c001810501e1003e0008015018a005c43d800f002203040aa80031cee03c2008c0bf07960074509400f83ee03e400a800301e203840078eb50021)) (q (ReplayFast.packedGroup 2 0x1c004800508d60f3400180f9027207ec3fe804b14d602ec75a815c800f001c0048005000602ec75a81a7015d001e00181d70011000e0018005800e028a001c0d1001e002c1be804900120014001855d0a2a169c009801106e62f5407490750a4a0784056800d0516097c0fa836c802707c4024400f8092) (ReplayFast.packedGroup 0 0x27c00080150036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26319 : (runProg 6 (evenMask 217) (s26319,get4 s26319 0) p26319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h38 h52 h56 h71 h74 h80 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1141 86),Z4630,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u121 Z2106 121),(R Z6070 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3052,(R (R Z7756 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,⟨(R Z1358 u74 74),(R Z4768 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2342,Z6654,Z2342,Z2342⟩,Z3241⟩,⟨⟨Z648,Z4270,Z648,Z648⟩,⟨Z1532,(R Z4892 u8 8),Z1532,Z1532⟩,⟨Z2574,Z6986,Z2574,Z2574⟩,Z3373⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4488,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1786,Z5377,Z1786,Z1786⟩,⟨Z2821,(R (R Z7360 u34 34) u98 98),Z2821,Z2821⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3988 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4664,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2201 108),(R (R (R Z6131 u34 34) u71 71) u98 98),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3138 121),Z7836,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u86 Z293 86),Z4144,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u91 Z1392 91),(R Z4792 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z6795,Z2382,Z2382⟩,Z3276⟩,⟨⟨Z681,Z4302,Z681,Z681⟩,⟨Z1553,Z5061,Z1553,Z1553⟩,⟨(R Z2642 u116 116),Z7024,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3446⟩,⟨⟨(R u86 Z914 86),Z4530,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5550,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2887,(R (R Z7529 u34 34) u98 98),Z2887,Z2887⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4026 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1233,(R Z4696 u56 56),Z1233,Z1233⟩,⟨(R u108 Z2262 108),Z6378,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3178⟩,⟨⟨(R Z455 u74 74),Z4182,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1425 91),(R Z4826 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,(R Z6860 u104 104),Z2430,Z2430⟩,Z3300⟩,⟨⟨(R Z721 u80 80),Z4416,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1592 91),Z5116,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2700,(R (R (R Z7118 u34 34) u71 71) u98 98),Z2700,Z2700⟩,Z3519⟩,⟨⟨Z985,Z4562,Z985,Z985⟩,⟨(R u101 Z1899 101),(R Z5775 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3757⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4068,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1254,Z4728,Z1254,Z1254⟩,⟨(R u37 Z2285 37),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3203⟩,⟨⟨Z560,Z4226,Z560,Z560⟩,⟨Z1500,(R Z4857 u8 8),Z1500,Z1500⟩,⟨Z2464,Z6926,Z2464,Z2464⟩,Z3316⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4452,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1641,Z5184,Z1641,Z1641⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7312 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3570⟩,⟨⟨(R Z1041 u116 116),Z4596,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1971 37),(R Z5871 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2976 121),(R (R Z7692 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 (R Z1145 u85 85) 86),Z4638,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u10 Z2136 10),Z6081,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u108 Z3094 108),(R (R Z7762 u34 34) u98 98),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z191,Z4112,Z191,Z191⟩,⟨(R u91 Z1379 91),(R Z4773 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),Z6717,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3257⟩,⟨⟨Z669,Z4278,Z669,Z669⟩,⟨Z1536,(R (R Z4900 u8 8) u56 56),Z1536,Z1536⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z6996 u34 34) u98 98),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3380⟩,⟨⟨(R u65 Z859 65),Z4502,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1812,(R Z5399 u56 56),Z1812,Z1812⟩,⟨(R Z2830 u56 56),(R Z7372 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3998 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1199 u71 71),Z4672,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2250 108),(R Z6162 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4152,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),(R Z4797 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,(R (R Z6819 u34 34) u98 98),Z2392,Z2392⟩,(R Z3285 u56 56)⟩,⟨⟨(R u16 Z685 16),Z4310,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1564 27),Z5077,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2649 52),(R (R (R Z7058 u34 34) u71 71) u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3470⟩,⟨⟨(R u86 Z926 86),(R Z4538 u56 56),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u37 Z1885 37),(R Z5668 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7541 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4034 u8 8) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1237,Z4704,Z1237,Z1237⟩,⟨(R u108 Z2266 108),(R Z6464 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3186⟩,⟨⟨(R u10 Z478 10),Z4190,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1429 91),(R Z4836 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,(R Z6885 u71 71),Z2434,Z2434⟩,Z3304⟩,⟨⟨(R u16 Z725 16),Z4428,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1603,Z5146,Z1603,Z1603⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z7128 u34 34) u71 71) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3525⟩,⟨⟨(R u52 Z1005 52),Z4572,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1904 101),Z5780,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2948 57),Z7654,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3799⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4078,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4740 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2299,(R (R Z6546 u34 34) u98 98),Z2299,Z2299⟩,Z3207⟩,⟨⟨(R u16 (R u10 Z577 10) 16),(R Z4238 u56 56),(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1506,(R Z4863 u8 8),Z1506,Z1506⟩,⟨(R u57 Z2490 57),(R (R Z6949 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3325⟩,⟨⟨(R u16 Z780 16),Z4460,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1653 u80 80),(R Z5264 u56 56),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7338,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3578⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4604,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1995 101),Z5986,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2980 121),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3891,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1149 21),Z4648,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z6113 u71 71),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z3106 57),(R Z7773 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4118,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1383 91),(R (R Z4780 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,(R Z6723 u104 104),Z2371,Z2371⟩,Z3262⟩,⟨⟨(R u16 Z673 16),Z4286,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u86 Z1540 86),Z4910,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u52 Z2595 52),(R Z7001 u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3386⟩,⟨⟨Z898,Z4514,Z898,Z898⟩,⟨Z1817,(R Z5408 u56 56),Z1817,Z1817⟩,⟨Z2841,Z7507,Z2841,Z2841⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4006 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z4680 u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2254 108),(R (R Z6254 u34 34) u98 98),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3166⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4162,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1401 27),(R Z4816 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2404,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2404,Z2404⟩,Z3292⟩,⟨⟨(R u10 Z689 10),Z4384,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1571 27),Z5083,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2656 52),(R Z7083 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3488⟩,⟨⟨(R u27 Z945 27),Z4546,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),Z5740,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2931 121),Z7552,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4042 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1241 86),(R Z4712 u56 56),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u108 Z2270 108),(R (R Z6496 u34 34) u98 98),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3194⟩,⟨⟨(R u27 Z522 27),Z4206,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1467 21),(R Z4847 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2443,(R Z6892 u71 71),Z2443,Z2443⟩,Z3308⟩,⟨⟨(R u16 Z729 16),Z4436,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1620 16),Z5154,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u101 Z2729 101),(R (R (R Z7134 u34 34) u71 71) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3548⟩,⟨⟨Z1021,Z4580,Z1021,Z1021⟩,⟨(R (R Z1957 u98 98) u104 104),Z5788,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u57 Z2952 57),(R Z7664 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3816⟩⟩,⟨⟨⟨Z176,Z4086,Z176,Z176⟩,⟨(R u10 Z1319 10),(R Z4757 u8 8),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u101 Z2311 101),(R (R Z6560 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3211⟩,⟨⟨Z618,Z4246,Z618,Z618⟩,⟨Z1513,(R Z4867 u8 8),Z1513,Z1513⟩,⟨(R u121 Z2529 121),Z6958,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3339⟩,⟨⟨(R u16 Z787 16),Z4468,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1657 u80 80),(R Z5299 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u86 Z2792 86),(R (R Z7343 u34 34) u98 98),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3599⟩,⟨⟨(R u86 Z1133 86),Z4612,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6010,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7739 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3980 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,Z4656,Z1158,Z1158⟩,⟨(R Z2193 u44 44),(R Z6123 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3118 57),(R Z7807 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4126,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1388 91),(R Z4786 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,Z6768,Z2378,Z2378⟩,Z3268⟩,⟨⟨(R u10 Z677 10),Z4294,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u86 Z1544 86),Z5020,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u52 Z2604 52),(R Z7011 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3415⟩,⟨⟨(R Z908 u22 22),Z4522,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u52 Z1828 52),Z5510,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2855,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2855,Z2855⟩,Z3696⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4016 u8 8),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u86 Z1228 86),Z4688,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u108 Z2258 108),Z6358,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3173⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4174 u56 56),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1421 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,(R (R Z6846 u34 34) u98 98),Z2414,Z2414⟩,Z3296⟩,⟨⟨Z717,Z4404,Z717,Z717⟩,⟨(R u91 Z1585 91),Z5104,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2663 52),(R (R (R Z7108 u34 34) u71 71) u98 98),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3496⟩,⟨⟨(R u91 Z971 91),Z4554,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1895 101),Z5760,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2938 121),(R (R Z7643 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1245,(R Z4720 u56 56),Z1245,Z1245⟩,⟨Z2276,(R (R Z6534 u34 34) u98 98),Z2276,Z2276⟩,Z3198⟩,⟨⟨(R u91 Z546 91),Z4218,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1495 u85 85),(R Z4853 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u16 Z2450 16),Z6920,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3312⟩,⟨⟨Z739,Z4444,Z739,Z739⟩,⟨(R u16 Z1625 16),Z5175,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u101 Z2740 101),(R (R Z7147 u71 71) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3564⟩,⟨⟨Z1036,Z4588,Z1036,Z1036⟩,⟨(R u37 Z1961 37),(R Z5857 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2956 57),Z7676,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3823⟩⟩,⟨⟨⟨Z181,Z4096,Z181,Z181⟩,⟨(R Z1354 u74 74),(R (R Z4764 u8 8) u56 56),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2320 101),(R Z6570 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3234⟩,⟨⟨(R Z642 u5 5),Z4260,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1527,(R Z4882 u8 8),Z1527,Z1527⟩,⟨Z2548,Z6977,Z2548,Z2548⟩,Z3353⟩,⟨⟨(R u16 Z796 16),Z4476,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5359 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u86 Z2798 86),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3616⟩,⟨⟨(R u86 Z1137 86),Z4620,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u57 Z2067 57),Z6040,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 (R Z1142 u85 85) 86),Z4632,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,⟨Z2112,(R Z6072 u104 104),Z2112,Z2112⟩,⟨(R u52 Z3070 52),(R (R Z7757 u34 34) u98 98),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z188,(R Z4106 u56 56),Z188,Z188⟩,⟨(R u27 Z1372 27),(R Z4770 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2345,Z6670,Z2345,Z2345⟩,Z3245⟩,⟨⟨Z665,Z4272,Z665,Z665⟩,⟨Z1533,(R (R Z4894 u8 8) u56 56),Z1533,Z1533⟩,⟨Z2585,(R (R Z6992 u34 34) u98 98),Z2585,Z2585⟩,Z3375⟩,⟨⟨Z830,Z4494,Z830,Z830⟩,⟨Z1787,(R Z5378 u56 56),Z1787,Z1787⟩,⟨Z2824,(R (R Z7361 u34 34) u98 98),Z2824,Z2824⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3994 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1196 u85 85),Z4666,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2203 108),(R Z6134 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z295,Z4146,Z295,Z295⟩,⟨(R u91 Z1393 91),(R Z4793 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2385,(R (R Z6796 u34 34) u98 98),Z2385,Z2385⟩,Z3277⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4304,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u27 Z1554 27),Z5063,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2644 u116 116),Z7026,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3447⟩,⟨⟨(R u86 Z920 86),Z4532,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u37 Z1879 37),(R Z5568 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2889,(R (R Z7530 u34 34) u98 98),Z2889,Z2889⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4028 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1234,Z4698,Z1234,Z1234⟩,⟨(R u108 Z2263 108),Z6382,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3179⟩,⟨⟨(R u10 Z471 10),Z4184,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1426 91),(R Z4827 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,Z6869,Z2431,Z2431⟩,Z3301⟩,⟨⟨(R Z722 u74 74),Z4420,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1596 91),Z5127,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2703 37),(R Z7119 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3521⟩,⟨⟨Z989,Z4564,Z989,Z989⟩,⟨(R u101 Z1901 101),Z5776,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),(R (R Z7650 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3763⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4070,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4730,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3204⟩,⟨⟨Z565,Z4228,Z565,Z565⟩,⟨Z1501,(R Z4858 u8 8),Z1501,Z1501⟩,⟨(R u108 Z2467 108),Z6931,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3317⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4454 u56 56),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1645,Z5191,Z1645,Z1645⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z7333 u34 34) u98 98),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3572⟩,⟨⟨(R u21 Z1057 21),Z4598,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1972 37),(R Z5958 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2977 121),(R (R Z7694 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 (R Z1146 u85 85) 86),Z4642,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R (R Z2138 u34 34) u44 44),Z6082,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u108 Z3097 108),(R (R Z7766 u34 34) u98 98),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z192,Z4114,Z192,Z192⟩,⟨(R u91 Z1380 91),(R Z4776 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),Z6719,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3258⟩,⟨⟨Z670,Z4280,Z670,Z670⟩,⟨(R u86 Z1537 86),(R Z4901 u8 8),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R Z2592 u98 98),(R (R Z6998 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3382⟩,⟨⟨(R u65 Z866 65),Z4504,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1813,Z5403,Z1813,Z1813⟩,⟨Z2832,(R Z7375 u104 104),Z2832,Z2832⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4000 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1201,Z4676,Z1201,Z1201⟩,⟨(R u108 Z2251 108),(R Z6166 u71 71),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3155⟩,⟨⟨(R Z326 u5 5),Z4154,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1398 27),(R Z4813 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2398,(R Z6821 u104 104),Z2398,Z2398⟩,(R Z3288 u56 56)⟩,⟨⟨(R u16 Z686 16),Z4312,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1565 27),Z5078,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2650 52),(R Z7059 u71 71),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3472⟩,⟨⟨(R u86 Z927 86),(R Z4540 u56 56),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5713 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7543 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4036 u8 8) u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z1238 86),Z4706,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u108 Z2267 108),Z6473,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3187⟩,⟨⟨(R u10 Z480 10),Z4200,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1430 91),(R Z4838 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,(R Z6887 u71 71),Z2435,Z2435⟩,Z3305⟩,⟨⟨(R u16 Z726 16),Z4430,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1606,Z5151,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R (R Z7129 u34 34) u71 71) u98 98) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3539⟩,⟨⟨(R u52 Z1008 52),(R Z4574 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1939 101),Z5782,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2949 57),Z7655,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3810⟩⟩,⟨⟨⟨Z172,Z4080,Z172,Z172⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4751 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z6550 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3208⟩,⟨⟨(R u108 Z600 108),(R Z4240 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1507,(R (R Z4864 u8 8) u56 56),Z1507,Z1507⟩,⟨(R u57 Z2497 57),Z6950,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3326⟩,⟨⟨(R u16 Z781 16),Z4462,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1654,(R Z5273 u56 56),Z1654,Z1654⟩,⟨(R u86 Z2783 86),Z7340,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3579⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z4606 u56 56),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1996 101),(R (R Z5990 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2981 121),(R (R Z7735 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3974 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1150 21),Z4650,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2170,(R Z6114 u71 71),Z2170,Z2170⟩,⟨(R u57 Z3111 57),(R Z7775 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z247,Z4122,Z247,Z247⟩,⟨(R u91 Z1384 91),(R Z4782 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,(R Z6737 u71 71),Z2374,Z2374⟩,Z3264⟩,⟨⟨(R u16 Z674 16),Z4288,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u86 Z1541 86),(R Z4933 u56 56),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u52 Z2597 52),Z7004,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3388⟩,⟨⟨(R Z904 u22 22),Z4516,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1818,Z5409,Z1818,Z1818⟩,⟨Z2843,(R (R Z7512 u34 34) u98 98),Z2843,Z2843⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4008 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z4682,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2255 108),Z6258,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3168⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4164,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1402 27),(R Z4819 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2406,(R (R Z6842 u34 34) u98 98),Z2406,Z2406⟩,Z3293⟩,⟨⟨Z705,Z4388,Z705,Z705⟩,⟨(R u27 Z1572 27),(R Z5084 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2657 52),(R (R (R Z7085 u34 34) u71 71) u98 98),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3489⟩,⟨⟨(R u27 Z947 27),Z4548,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1892 101),(R Z5747 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2932 121),Z7559,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4044 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1242 86),(R Z4714 u56 56),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u108 Z2271 108),Z6498,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3195⟩,⟨⟨(R u27 Z531 27),Z4210,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1470,(R Z4849 u8 8),Z1470,Z1470⟩,⟨(R u16 Z2444 16),(R (R Z6893 u71 71) u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3309⟩,⟨⟨(R u16 Z732 16),Z4438,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1621,Z5156,Z1621,Z1621⟩,⟨(R u101 Z2732 101),(R (R (R Z7135 u34 34) u71 71) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3550⟩,⟨⟨Z1027,Z4582,Z1027,Z1027⟩,⟨Z1958,Z5841,Z1958,Z1958⟩,⟨(R u57 Z2953 57),(R Z7665 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3817⟩⟩,⟨⟨⟨Z178,Z4088,Z178,Z178⟩,⟨(R u10 Z1324 10),(R Z4761 u8 8),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2313 101),(R (R Z6561 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3219⟩,⟨⟨Z621,Z4250,Z621,Z621⟩,⟨Z1516,(R Z4869 u8 8),Z1516,Z1516⟩,⟨Z2537,(R (R Z6972 u34 34) u98 98),Z2537,Z2537⟩,Z3341⟩,⟨⟨(R u16 Z789 16),Z4470,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1658 u80 80),(R Z5348 u56 56),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u86 Z2794 86),Z7347,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3604⟩,⟨⟨(R u86 Z1134 86),Z4614,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6026,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7740 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1160 21),(R Z4658 u56 56),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2194 u44 44),(R Z6126 u71 71),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3132 121),(R Z7809 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4138,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1389 91),(R Z4787 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2379,(R (R Z6769 u34 34) u98 98),Z2379,Z2379⟩,Z3270⟩,⟨⟨(R u10 Z678 10),Z4296,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1545,(R Z5043 u56 56),Z1545,Z1545⟩,⟨Z2632,(R Z7013 u104 104),Z2632,Z2632⟩,Z3441⟩,⟨⟨(R Z909 u22 22),Z4524,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u52 Z1837 52),Z5521,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2856,(R (R Z7525 u34 34) u98 98),Z2856,Z2856⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4020 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1230 86),Z4690,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u108 Z2259 108),(R (R Z6362 u34 34) u98 98),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3174⟩,⟨⟨Z406,(R Z4176 u56 56),Z406,Z406⟩,⟨(R u91 Z1422 91),(R Z4823 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R (R Z6847 u34 34) u98 98),Z2418,Z2418⟩,Z3297⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4408 u56 56),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u91 Z1586 91),Z5107,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2667 52),(R Z7113 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3508⟩,⟨⟨(R u91 Z977 91),Z4556,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),Z5767,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1246,Z4722,Z1246,Z1246⟩,⟨(R u37 Z2278 37),(R (R Z6535 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3199⟩,⟨⟨(R u91 Z548 91),Z4220,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1496,(R Z4854 u8 8),Z1496,Z1496⟩,⟨(R u16 Z2451 16),Z6921,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3313⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4446,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u16 Z1626 16),(R Z5179 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2748 u85 85),Z7308,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3566⟩,⟨⟨(R Z1037 u116 116),Z4590,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1962 37),(R Z5863 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2973 121),(R (R Z7688 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3824⟩⟩,⟨⟨⟨Z184,Z4098,Z184,Z184⟩,⟨Z1355,(R Z4765 u8 8),Z1355,Z1355⟩,⟨(R u101 Z2322 101),Z6578,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3237⟩,⟨⟨(R Z643 u5 5),Z4262,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u86 Z1528 86),(R Z4887 u8 8),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u52 Z2552 52),Z6981,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3355⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4480,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5366,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u86 Z2799 86),(R (R Z7356 u34 34) u98 98),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3619⟩,⟨⟨(R u86 Z1138 86),Z4622,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u57 Z2070 57),Z6058,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 (R Z1143 u85 85) 86),(R Z4634 u56 56),(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,⟨Z2117,Z6077,Z2117,Z2117⟩,⟨(R Z3075 u44 44),(R (R Z7760 u34 34) u98 98),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z189,(R Z4108 u56 56),Z189,Z189⟩,⟨(R u27 Z1377 27),(R Z4771 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,Z6678,Z2348,Z2348⟩,Z3246⟩,⟨⟨Z666,Z4274,Z666,Z666⟩,⟨(R u86 Z1534 86),(R (R Z4898 u8 8) u56 56),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R (R Z6993 u34 34) u98 98) u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3376⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4496,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1788,Z5379,Z1788,Z1788⟩,⟨(R Z2827 u56 56),(R Z7362 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3995 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4668,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2205 108),(R Z6146 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4148,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1394,(R (R Z4795 u8 8) u56 56),Z1394,Z1394⟩,⟨Z2388,Z6797,Z2388,Z2388⟩,Z3280⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4306,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u27 Z1559 27),Z5067,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2645 u116 116),Z7028,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3449⟩,⟨⟨(R u86 Z922 86),Z4534,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u37 Z1880 37),Z5599,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2894,(R Z7531 u104 104),Z2894,Z2894⟩,Z3722⟩⟩,⟨⟨⟨Z88,(R Z4030 u8 8),Z88,Z88⟩,⟨Z1235,Z4700,Z1235,Z1235⟩,⟨(R u108 Z2264 108),(R (R Z6454 u34 34) u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3180⟩,⟨⟨(R u10 Z472 10),Z4186,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1427 91),(R Z4828 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,Z6873,Z2432,Z2432⟩,Z3302⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4424,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u91 Z1597 91),Z5139,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2706 37),(R Z7122 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3522⟩,⟨⟨Z1001,Z4568,Z1001,Z1001⟩,⟨(R u101 Z1902 101),Z5778,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2946,(R (R Z7651 u34 34) u98 98),Z2946,Z2946⟩,Z3783⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4072,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4732,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2294 37),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3205⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z4234,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨Z1503,(R Z4861 u8 8),Z1503,Z1503⟩,⟨(R u108 Z2473 108),Z6947,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3319⟩,⟨⟨(R Z776 u71 71),(R Z4456 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1647,(R Z5231 u56 56),Z1647,Z1647⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7335 u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3574⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4600,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u37 Z1973 37),Z5966,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2978 121),(R (R Z7695 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1147 86),Z4644,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u108 Z2144 108),Z6098,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z3100 u116 116),(R (R Z7767 u34 34) u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z193,Z4115,Z193,Z193⟩,⟨(R u91 Z1381 91),(R Z4777 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2367,(R (R Z6721 u34 34) u98 98),Z2367,Z2367⟩,Z3259⟩,⟨⟨Z671,Z4282,Z671,Z671⟩,⟨Z1538,(R Z4902 u8 8),Z1538,Z1538⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6999 u34 34) u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3384⟩,⟨⟨(R Z878 u85 85),Z4508,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1814,(R Z5404 u56 56),Z1814,Z1814⟩,⟨Z2837,(R (R Z7502 u34 34) u98 98),Z2837,Z2837⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1206,(R Z4678 u56 56),Z1206,Z1206⟩,⟨(R u108 Z2252 108),Z6238,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3158⟩,⟨⟨Z391,Z4156,Z391,Z391⟩,⟨(R u27 Z1399 27),(R Z4814 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R (R Z6829 u34 34) u98 98),Z2401,Z2401⟩,(R Z3289 u56 56)⟩,⟨⟨(R u16 Z687 16),Z4372,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1566 27),Z5081,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2651 52),(R (R Z7060 u71 71) u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3473⟩,⟨⟨Z933,Z4542,Z933,Z933⟩,⟨(R u101 Z1889 101),Z5716,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7544 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4038 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1239 86),Z4708,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u108 Z2268 108),Z6491,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3188⟩,⟨⟨Z512,Z4202,Z512,Z512⟩,⟨Z1447,(R Z4839 u8 8),Z1447,Z1447⟩,⟨Z2437,(R Z6890 u71 71),Z2437,Z2437⟩,Z3306⟩,⟨⟨(R u16 Z727 16),Z4432,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u16 Z1614 16),Z5152,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R (R Z7131 u34 34) u71 71) u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3545⟩,⟨⟨Z1010,(R Z4576 u56 56),Z1010,Z1010⟩,⟨(R u101 Z1940 101),(R Z5783 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2950 57),(R Z7661 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3811⟩⟩,⟨⟨⟨Z174,Z4082,Z174,Z174⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4752 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6552 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3209⟩,⟨⟨(R u108 Z611 108),Z4242,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1510,(R Z4865 u8 8),Z1510,Z1510⟩,⟨(R u121 Z2516 121),(R Z6951 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3331⟩,⟨⟨(R u16 Z783 16),Z4464,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1655 u80 80),Z5276,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2790,Z7341,Z2790,Z2790⟩,Z3589⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4608 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z5994,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2982 121),(R (R Z7736 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1151 21),Z4652,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2181,(R Z6115 u71 71),Z2181,Z2181⟩,⟨(R u57 Z3112 57),(R Z7803 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4123,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R Z4783 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,(R (R (R Z6738 u34 34) u71 71) u98 98),Z2376,Z2376⟩,Z3265⟩,⟨⟨(R u16 Z675 16),Z4290,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1542,Z4980,Z1542,Z1542⟩,⟨(R u52 Z2600 52),Z7008,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3390⟩,⟨⟨(R Z905 u22 22),Z4518,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u52 Z1824 52),(R Z5412 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2853,Z7516,Z2853,Z2853⟩,Z3692⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4010 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4684,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),Z6270,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3169⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4168,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1403 27),(R Z4820 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,(R (R Z6843 u34 34) u98 98),Z2407,Z2407⟩,Z3294⟩,⟨⟨Z706,Z4396,Z706,Z706⟩,⟨(R u91 Z1580 91),Z5085,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2661 52),(R Z7086 u71 71),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3491⟩,⟨⟨(R u27 Z954 27),Z4550,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1893 101),(R Z5748 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2933 121),(R (R Z7633 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4046 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1243 86),(R Z4716 u56 56),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨(R u108 Z2272 108),Z6514,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3196⟩,⟨⟨(R u91 Z541 91),Z4212,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1483,(R Z4850 u8 8),Z1483,Z1483⟩,⟨(R u16 Z2445 16),(R Z6896 u71 71),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3310⟩,⟨⟨(R u16 Z733 16),Z4440,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u16 Z1622 16),Z5172,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u101 Z2734 101),(R (R (R Z7136 u34 34) u71 71) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3551⟩,⟨⟨Z1029,Z4584,Z1029,Z1029⟩,⟨(R u37 Z1959 37),(R Z5853 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2954 57),Z7673,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3818⟩⟩,⟨⟨⟨Z179,Z4090,Z179,Z179⟩,⟨Z1329,(R Z4762 u8 8),Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R (R Z6562 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3232⟩,⟨⟨(R Z639 u5 5),Z4252,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1521 u22 22),(R Z4874 u8 8),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2541,(R Z6974 u104 104),Z2541,Z2541⟩,Z3351⟩,⟨⟨(R u16 Z790 16),Z4472,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5352,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u86 Z2795 86),Z7348,(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3613⟩,⟨⟨(R u86 Z1135 86),Z4616,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6030 u71 71),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1164 21),(R Z4660 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2197 108),(R (R (R Z6129 u34 34) u71 71) u98 98),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3136 121),(R Z7815 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u86 Z287 86),Z4140,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u91 Z1390 91),(R Z4788 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,(R Z6771 u104 104),Z2380,Z2380⟩,Z3271⟩,⟨⟨Z679,(R Z4298 u56 56),Z679,Z679⟩,⟨(R u86 Z1546 86),Z5059,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2639,(R Z7014 u104 104),Z2639,Z2639⟩,Z3443⟩,⟨⟨(R u86 Z910 86),Z4526,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R (R Z1840 u34 34) u44 44),Z5536,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨Z2857,(R (R Z7526 u34 34) u98 98),Z2857,Z2857⟩,Z3713⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4022 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u86 Z1231 86),Z4692,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u108 Z2260 108),Z6366,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3175⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4178,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1423 91),(R Z4824 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,(R Z6848 u104 104),Z2427,Z2427⟩,Z3298⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4410,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1590 91),Z5108,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7116 u71 71),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3512⟩,⟨⟨(R u91 Z980 91),Z4558,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1897 101),Z5773,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2941 121),(R (R Z7646 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3755⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,⟨Z1247,Z4724,Z1247,Z1247⟩,⟨(R u37 Z2281 37),(R (R Z6536 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3200⟩,⟨⟨(R u91 Z554 91),Z4222,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1498 u85 85),(R (R Z4855 u8 8) u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u16 Z2455 16),(R (R Z6922 u34 34) u98 98),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3314⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4448,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1628,Z5180,Z1628,Z1628⟩,⟨Z2753,Z7309,Z2753,Z2753⟩,Z3568⟩,⟨⟨(R Z1038 u116 116),Z4592,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1969 37),(R Z5869 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2974 121),(R (R (R Z7689 u34 34) u98 98) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3825⟩⟩,⟨⟨⟨Z185,Z4100,Z185,Z185⟩,⟨(R Z1356 u74 74),(R Z4766 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2329,Z6582,Z2329,Z2329⟩,Z3239⟩,⟨⟨(R Z644 u5 5),Z4264,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1529,(R Z4888 u8 8),Z1529,Z1529⟩,⟨(R u52 Z2554 52),(R (R Z6982 u34 34) u98 98),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3359⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4482,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1765,(R Z5369 u56 56),Z1765,Z1765⟩,⟨Z2800,(R (R Z7357 u34 34) u98 98),Z2800,Z2800⟩,Z3620⟩,⟨⟨(R u86 Z1139 86),Z4624,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u57 Z2076 57),(R (R Z6062 u34 34) u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7747 u34 34) u98 98) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 (R Z1144 u85 85) 86),(R Z4636 u56 56),(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u10 Z2124 10),Z6079,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u108 Z3090 108),(R (R Z7761 u34 34) u98 98),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z190,Z4110,Z190,Z190⟩,⟨(R u91 Z1378 91),(R Z4772 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z6706,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3251⟩,⟨⟨Z668,Z4276,Z668,Z668⟩,⟨(R u86 Z1535 86),(R (R Z4899 u8 8) u56 56),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6995 u34 34) u98 98),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3378⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4498 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1791,Z5381,Z1791,Z1791⟩,⟨(R Z2829 u56 56),(R Z7371 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3996 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4670,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2222,(R Z6150 u71 71),Z2222,Z2222⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4150,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1395 27),(R Z4796 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,(R Z6798 u104 104),Z2389,Z2389⟩,Z3283⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4308,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u27 Z1560 27),Z5070,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2646,(R Z7056 u71 71),Z2646,Z2646⟩,Z3469⟩,⟨⟨Z924,Z4536,Z924,Z924⟩,⟨(R u37 Z1882 37),Z5616,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7540 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4032 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1236,Z4702,Z1236,Z1236⟩,⟨(R u108 Z2265 108),(R Z6462 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3181⟩,⟨⟨(R u10 Z475 10),Z4188,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1428 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,Z6877,Z2433,Z2433⟩,Z3303⟩,⟨⟨Z724,Z4426,Z724,Z724⟩,⟨(R u91 Z1598 91),(R Z5144 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2708 37),(R Z7126 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3524⟩,⟨⟨(R u52 Z1002 52),Z4570,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1903 101),(R Z5779 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2947 57),(R Z7652 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3795⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4076,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4733 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),(R (R Z6545 u34 34) u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3206⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4236,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨Z1504,(R Z4862 u8 8),Z1504,Z1504⟩,⟨(R (R Z2485 u80 80) u104 104),Z6948,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3321⟩,⟨⟨(R u16 Z778 16),Z4458,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1650,Z5248,Z1650,Z1650⟩,⟨(R (R Z2778 u22 22) u38 38),Z7337,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3575⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4602,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u37 Z1974 37),Z5974,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2979 121),(R (R Z7696 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3890,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,Z4646,Z1148,Z1148⟩,⟨(R u108 Z2155 108),(R Z6106 u71 71),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3105,(R (R Z7768 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4116,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1382 91),(R Z4778 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2368,Z6722,Z2368,Z2368⟩,Z3260⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4284,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1539,(R Z4903 u8 8),Z1539,Z1539⟩,⟨Z2594,(R (R Z7000 u34 34) u98 98),Z2594,Z2594⟩,Z3385⟩,⟨⟨Z883,Z4512,Z883,Z883⟩,⟨Z1815,Z5405,Z1815,Z1815⟩,⟨Z2839,(R Z7504 u104 104),Z2839,Z2839⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4004 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4679 u56 56),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 Z2253 108),Z6250,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3160⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4160,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u27 Z1400 27),(R Z4815 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2403,(R (R Z6839 u34 34) u98 98),Z2403,Z2403⟩,Z3291⟩,⟨⟨(R u10 Z688 10),Z4380,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1570 27),Z5082,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2655 52),(R Z7063 u71 71),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3475⟩,⟨⟨(R u27 Z941 27),Z4544,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1890 101),(R Z5739 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2929 57),(R Z7545 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4040 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1240 86),(R Z4710 u56 56),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u108 Z2269 108),(R (R Z6494 u34 34) u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3192⟩,⟨⟨(R u27 Z518 27),Z4204,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1455 21),(R (R Z4845 u8 8) u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u16 Z2439 16),(R (R (R Z6891 u34 34) u71 71) u98 98),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3307⟩,⟨⟨(R u16 Z728 16),Z4434,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1618 16),(R Z5153 u56 56),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z7132 u34 34) u71 71) u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3546⟩,⟨⟨Z1018,Z4578,Z1018,Z1018⟩,⟨(R u101 Z1941 101),(R Z5785 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2951 57),(R Z7662 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3814⟩⟩,⟨⟨⟨Z175,Z4084,Z175,Z175⟩,⟨Z1307,(R Z4754 u8 8),Z1307,Z1307⟩,⟨(R u101 Z2310 101),(R (R Z6558 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3210⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4244,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1512,(R Z4866 u8 8),Z1512,Z1512⟩,⟨(R u121 Z2525 121),Z6954,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3337⟩,⟨⟨(R u16 Z784 16),Z4466,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1656 u80 80),(R Z5294 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2791,Z7342,Z2791,Z2791⟩,Z3593⟩,⟨⟨(R u86 Z1132 86),Z4610,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6006,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2998,(R (R Z7738 u34 34) u98 98),Z2998,Z2998⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3978 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1152 21),Z4654,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2188,(R Z6121 u71 71),Z2188,Z2188⟩,⟨(R u57 Z3117 57),(R Z7806 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4124,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1387 91),(R Z4785 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,(R Z6739 u71 71),Z2377,Z2377⟩,Z3267⟩,⟨⟨(R u10 Z676 10),Z4292,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u86 Z1543 86),Z5003,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u52 Z2601 52),(R Z7010 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3413⟩,⟨⟨(R Z906 u22 22),Z4520,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1825,(R Z5413 u56 56),Z1825,Z1825⟩,⟨Z2854,(R (R Z7522 u34 34) u98 98),Z2854,Z2854⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z4686,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2257 108),Z6290,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3172⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4172,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1404 27),(R Z4821 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2411,(R (R Z6845 u34 34) u98 98),Z2411,Z2411⟩,Z3295⟩,⟨⟨Z707,Z4402,Z707,Z707⟩,⟨(R u91 Z1584 91),Z5086,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2662 52),(R Z7090 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3495⟩,⟨⟨(R u91 Z967 91),Z4552,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),(R Z5749 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2934 121),Z7642,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1244,(R Z4718 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2275 108),(R (R Z6533 u34 34) u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3197⟩,⟨⟨(R u91 Z544 91),Z4216,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1494 u85 85),(R Z4852 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2449,Z6918,Z2449,Z2449⟩,Z3311⟩,⟨⟨(R u16 Z734 16),Z4442,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u16 Z1623 16),(R Z5174 u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u101 Z2738 101),(R Z7140 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3563⟩,⟨⟨Z1032,Z4586,Z1032,Z1032⟩,⟨(R u37 Z1960 37),Z5854,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2955 57),Z7675,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3820⟩⟩,⟨⟨⟨Z180,Z4094,Z180,Z180⟩,⟨Z1348,(R Z4763 u8 8),Z1348,Z1348⟩,⟨(R u101 Z2317 101),(R (R Z6566 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3233⟩,⟨⟨(R Z640 u5 5),Z4258,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1526 u22 22),(R Z4876 u8 8),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u52 Z2542 52),Z6976,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3352⟩,⟨⟨(R u16 Z793 16),Z4474,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5356,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u86 Z2797 86),(R (R Z7353 u34 34) u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3614⟩,⟨⟨(R u86 Z1136 86),Z4618,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6038,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3986 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1173,Z4662,Z1173,Z1173⟩,⟨(R u108 Z2198 108),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3137 121),Z7835,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u86 Z289 86),Z4142,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u91 Z1391 91),(R Z4789 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2381,Z6774,Z2381,Z2381⟩,Z3274⟩,⟨⟨Z680,(R Z4300 u56 56),Z680,Z680⟩,⟨Z1549,Z5060,Z1549,Z1549⟩,⟨(R Z2641 u116 116),Z7022,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3445⟩,⟨⟨Z911,Z4528,Z911,Z911⟩,⟨(R u108 Z1853 108),(R Z5538 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2858,(R (R Z7528 u34 34) u98 98),Z2858,Z2858⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4024 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1232,(R Z4694 u56 56),Z1232,Z1232⟩,⟨(R u108 Z2261 108),(R Z6370 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3176⟩,⟨⟨(R u65 Z450 65),Z4180,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1424 91),(R Z4825 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,(R Z6857 u104 104),Z2429,Z2429⟩,Z3299⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4412,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u91 Z1591 91),(R Z5111 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7117 u71 71),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3517⟩,⟨⟨(R u91 Z982 91),Z4560,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z5774,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),(R (R Z7647 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3756⟩⟩,⟨⟨⟨Z161,Z4060,Z161,Z161⟩,⟨Z1252,Z4726,Z1252,Z1252⟩,⟨(R u37 Z2284 37),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3201⟩,⟨⟨(R u91 Z557 91),Z4224,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1499 u85 85),(R Z4856 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2462 108),(R Z6924 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3315⟩,⟨⟨(R Z773 u80 80),Z4450,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1636,Z5182,Z1636,Z1636⟩,⟨Z2758,(R (R Z7310 u34 34) u98 98),Z2758,Z2758⟩,Z3569⟩,⟨⟨(R Z1040 u116 116),Z4594,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1970 37),(R Z5870 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2975 121),(R (R Z7691 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3830⟩⟩,⟨⟨⟨Z186,Z4102,Z186,Z186⟩,⟨(R Z1357 u74 74),(R Z4767 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2341,Z6590,Z2341,Z2341⟩,Z3240⟩,⟨⟨Z647,Z4266,Z647,Z647⟩,⟨(R u86 Z1531 86),(R (R Z4890 u8 8) u56 56),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2566 u34 34),Z6983,(R Z2566 u34 34),(R Z2566 u34 34)⟩,Z3372⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4484,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1773,Z5376,Z1773,Z1773⟩,⟨Z2806,(R (R Z7359 u34 34) u98 98),Z2806,Z2806⟩,Z3642⟩,⟨⟨(R u86 Z1140 86),Z4626,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u121 Z2093 121),(R (R Z6064 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7754 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26319 ok26319)
